#!/usr/bin/env python3
"""Build the two TLCA 1 papers from clean inputs, or check the published PDFs."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PAPERS = ROOT / "paper"
STEMS = ("strong-reduction", "fresh-variables")
SHARED = ("tlca.sty", "references.tex")
# Publication date, 13 December 2026 at 00:00 UTC.
EPOCH = "1797120000"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare bytes without writing PDFs")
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
        env = dict(os.environ, TMPDIR=temp, SOURCE_DATE_EPOCH=EPOCH, TZ="UTC")
        for stem in STEMS:
            stage = base / stem
            stage.mkdir()
            for name in (*SHARED, stem + ".tex"):
                shutil.copyfile(PAPERS / name, stage / name)
            result = subprocess.run(
                ["tectonic", "--untrusted", "--keep-logs", "-Z", "deterministic-mode", stem + ".tex"],
                cwd=stage, env=env, text=True, timeout=120,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            if result.returncode:
                raise SystemExit(result.stdout[-3000:])
            log = (stage / (stem + ".log")).read_text(errors="replace")
            warnings = [line for line in log.splitlines() if re.search(
                r"Missing character:|Overfull \\[hv]box|(?:LaTeX|Package .*?) Warning:", line)]
            if warnings:
                raise SystemExit(stem + "\n" + "\n".join(warnings))
            pdf = stage / (stem + ".pdf")
            data = pdf.read_bytes()
            if not data.startswith(b"%PDF-") or not data.rstrip().endswith(b"%%EOF"):
                raise SystemExit(f"Incomplete PDF for {stem}")
            if args.check and data != (PAPERS / pdf.name).read_bytes():
                raise SystemExit(f"Clean build differs from paper/{pdf.name}")
            print(hashlib.sha256(data).hexdigest(), " paper/" + pdf.name)
        if not args.check:
            for stem in STEMS:
                pdf = base / stem / (stem + ".pdf")
                pdf.replace(PAPERS / pdf.name)
    print("Both PDFs match the clean build." if args.check else "Built both papers.")


if __name__ == "__main__":
    main()
