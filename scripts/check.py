#!/usr/bin/env python3
"""Build a source-only copy, check statements and exact axioms, then replay Strong."""
import difflib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = "4.33.1"
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def sources():
    modules = [Path("Strong.lean"), *sorted(Path("Strong").rglob("*.lean"))]
    graph = {}
    for path in modules:
        name = ".".join(path.with_suffix("").parts)
        src = path.read_text()
        check(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|extern|run_cmd|set_option)\b", src),
              f"Unexpected proof token in {path}")
        graph[name] = re.findall(r"^import (\S+)\s*$", src, re.M)

    def closure(name):
        todo, seen = [name], set()
        while todo:
            m = todo.pop()
            if m in seen:
                continue
            check(m in graph, f"Unexpected import {m}")
            seen.add(m)
            todo.extend(graph[m])
        return seen

    check(closure("Strong") == set(graph), "An unimported Lean file would escape replay")
    shared = closure("Strong.David") & closure("Strong.Minari")
    check(shared == {"Strong.Core", "Strong.Basic"}, f"Unexpected shared modules {shared}")
    print(f"Verified {len(graph)} modules. The two routes share only Strong.Core and Strong.Basic.")
    return modules + [Path(s) for s in ("Check.lean", "scripts/Dependencies.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain")]


def main():
    os.chdir(ROOT)
    check(Path("lean-toolchain").read_text().strip() == f"leanprover/lean4:v{LEAN}", "Wrong toolchain pin")
    check(json.loads(Path("lake-manifest.json").read_text())["packages"] == [], "Unexpected dependency")
    files = sources()
    expected = Path("evidence/axioms.txt").read_text().splitlines()
    names = re.findall(r"^#print axioms (\S+)$", Path("Check.lean").read_text(), re.M)
    check(len(names) == len(set(names)) == len(expected), "Duplicate or missing axiom checks")
    check({line.split("'")[1] for line in expected} == set(names), "Axiom names differ")
    for line in expected:
        check(line.endswith((" does not depend on any axioms", " depends on axioms: [propext]",
                             " depends on axioms: [propext, Quot.sound]")),
              f"Unexpected axiom allowance {line}")
    Path("tmp").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / "tmp", prefix="replay-") as stage:
        dst = Path(stage)
        digest = hashlib.sha256()
        for src in files:
            content = src.read_bytes()
            digest.update(str(src).encode() + b"\0" + hashlib.sha256(content).digest())
            (dst / src).parent.mkdir(parents=True, exist_ok=True)
            (dst / src).write_bytes(content)
        print("Source digest", digest.hexdigest())
        env = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT")}
        env["TMPDIR"] = stage

        def run(*cmd):
            print("$", *cmd, flush=True)
            p = subprocess.run(cmd, cwd=stage, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if p.returncode or "warning:" in p.stdout or "sorryAx" in p.stdout:
                raise SystemExit(p.stdout or f"Failed with exit {p.returncode}")
            return p.stdout.strip()

        version = run("lake", "env", "lean", "--version")
        print(version)
        check(f"version {LEAN}," in version and COMMIT in version, "Lean version or commit mismatch")
        print(run("lake", "build", "Strong").splitlines()[-1])
        result = run("lake", "env", "lean", "Check.lean").splitlines()
        check(result == expected, "\n".join(difflib.unified_diff(expected, result)))
        print(f"Checked the statements and {len(result)} exact axiom sets.")
        print(run("lake", "env", "lean", "scripts/Dependencies.lean"))
        routes = re.findall(r"^  checkRoute (\S+)", Path("scripts/Dependencies.lean").read_text(), re.M)
        check(len(set(routes)) == len(routes) == 34, "Missing or duplicated proof dependency checks")
        print(f"Checked the named proof dependencies of {len(routes)} results.")
        # Strong imports every proof module. Replay its entire transitive environment.
        replay = run("lake", "env", "leanchecker", "--fresh", "Strong")
        if replay:
            print(replay)
        check(all((dst / p).read_bytes() == p.read_bytes() for p in files), "Source changed during replay")
        print("Fresh kernel replay passed.")


if __name__ == "__main__":
    main()
