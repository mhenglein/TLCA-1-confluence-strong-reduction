#!/usr/bin/env python3
"""Build both TLCA 1 papers and a standalone source ZIP from clean inputs."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from zipfile import ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
PAPERS = ROOT / "paper"
STEMS = ("strong-reduction", "fresh-variables")
SHARED = ("tlca.sty", "references.tex", "references.bib")
PACKAGE = "tlca-1-sources"
# Publication date, 13 December 2026 at 00:00 UTC.
EPOCH = "1797120000"


def package(base):
    inputs = [*SHARED, "README.md", *(stem + ".tex" for stem in STEMS)]
    paths = [PAPERS / name for name in inputs] + [ROOT / "scripts" / "build_papers.py"]
    archive = base / (PACKAGE + ".zip")
    with ZipFile(archive, "w") as bundle:
        for path in sorted(paths):
            name = PACKAGE + "/" + path.relative_to(ROOT).as_posix()
            entry = ZipInfo(name, date_time=(2026, 12, 13, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            bundle.writestr(entry, path.read_bytes())
    return archive


def compile_paper(stem, base):
    stage = base / stem
    stage.mkdir()
    for name in (*SHARED, stem + ".tex"):
        shutil.copyfile(PAPERS / name, stage / name)
    result = subprocess.run(
        ["tectonic", "--untrusted", "--keep-logs", "--keep-intermediates",
         "-Z", "deterministic-mode", stem + ".tex"],
        cwd=stage, env=dict(os.environ, TMPDIR=str(base), SOURCE_DATE_EPOCH=EPOCH, TZ="UTC"),
        text=True, timeout=120, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if result.returncode:
        raise SystemExit(result.stdout[-3000:])
    diagnostics = []
    for ext in (".log", ".blg"):
        log = (stage / (stem + ext)).read_text(errors="replace")
        diagnostics.extend(line for line in log.splitlines() if re.search(
            r"Missing character:|(?:Over|Under)full \\[hv]box|Warning[: ]|Warning--", line))
    if diagnostics:
        raise SystemExit(stem + "\n" + "\n".join(diagnostics))
    pdf = stage / (stem + ".pdf")
    data = pdf.read_bytes()
    if not data.startswith(b"%PDF-") or not data.rstrip().endswith(b"%%EOF"):
        raise SystemExit(f"Incomplete PDF for {stem}")
    return pdf


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare bytes without replacing files")
    args = parser.parse_args()
    if not shutil.which("tectonic"):
        raise SystemExit("Install Tectonic 0.17.0 and add it to PATH.")
    version = subprocess.check_output(["tectonic", "--version"], text=True, timeout=10).strip()
    if version != "Tectonic 0.17.0":
        raise SystemExit(f"Expected Tectonic 0.17.0, found {version}")
    print(version)
    scratch = ROOT / "tmp"
    scratch.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="papers-", dir=scratch) as temp:
        base = Path(temp)
        outputs = [compile_paper(stem, base) for stem in STEMS]
        outputs.append(package(base))
        for path in outputs:
            data = path.read_bytes()
            if args.check and data != (PAPERS / path.name).read_bytes():
                raise SystemExit(f"Clean build differs from paper/{path.name}")
            print(hashlib.sha256(data).hexdigest(), " paper/" + path.name)
        if not args.check:
            for path in outputs:
                path.replace(PAPERS / path.name)
    print("Both PDFs and the source ZIP match." if args.check else "Built both PDFs and the source ZIP.")


if __name__ == "__main__":
    main()
