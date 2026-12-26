"""Check the archived source list and optionally repeat the Lean checks."""
from pathlib import Path
import argparse
import hashlib
import re
import subprocess
import sys

base = Path(__file__).resolve().parent

def require(ok, message):
    if not ok:
        raise SystemExit(message)

def check_report(text, names):
    entries = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", text)
    require(len(entries) == len(names) and {name for name, _ in entries} == names,
            "The axiom report and GeometryAudit.lean disagree.")
    for name, raw in entries:
        axioms = {item.strip() for item in raw.split(",") if item.strip()}
        require(axioms <= {"propext", "Classical.choice", "Quot.sound"},
                f"Unexpected axiom for {name}: {raw}")
    require("sorryAx" not in text, "Found sorryAx in axiom report.")

def check_archive():
    log = (base / "geometry-verification.txt").read_text(encoding="utf-8-sig")
    hashes = dict((name, sha.lower()) for sha, name in
                  re.findall(r"^([0-9A-Fa-f]{64})  (.+)$", log, re.M))
    files = {p.relative_to(base).as_posix() for p in (base / "BoundaryArea").rglob("*.lean")}
    files.add("BoundaryArea.lean")
    require(len(files) == 312 and set(hashes) == files | {"GeometryAudit.lean"},
            "The module list differs from the audited snapshot.")
    for name, sha in hashes.items():
        require(hashlib.sha256((base / name).read_bytes()).hexdigest() == sha,
                f"Source hash mismatch: {name}")
    audit = (base / "GeometryAudit.lean").read_text(encoding="utf-8-sig")
    names = re.findall(r"^#print axioms (\S+)", audit, re.M)
    require(len(names) == len(set(names)) == 1011, "Unexpected declaration list.")
    deps = set()
    def visit(text):
        for module in re.findall(r"^import (BoundaryArea(?:\.\w+)*)\s*$", text, re.M):
            path = module.replace(".", "/") + ".lean"
            require(path in files, "Missing local import: " + path)
            if path not in deps:
                deps.add(path)
                visit((base / path).read_text(encoding="utf-8-sig"))
    visit(audit)
    require(deps == files, "The audit does not import the entire project.")
    check_report(log, set(names))
    print(f"Archived checks passed: {len(hashes)} source hashes and {len(names)} axiom reports.", flush=True)
    return set(names)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", action="store_true", help="Also run Lake, the axiom audit and Lean kernel replay.")
    opt = parser.parse_args()
    names = check_archive()
    if not opt.rebuild:
        print("Archive only. Use --rebuild to run Lean.")
        return
    subprocess.run(["lake", "build", "BoundaryArea"], cwd=base, check=True)
    a = subprocess.run(["lake", "env", "lean", "GeometryAudit.lean"], cwd=base,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    report = a.stdout.decode("utf-8", errors="replace")
    if a.returncode:
        sys.stderr.write(report)
        raise SystemExit(a.returncode)
    check_report(report, names)
    print("Fresh axiom checks passed.", flush=True)
    subprocess.run(["lake", "env", "lean", "--run", "ReplayGeometry.lean"], cwd=base, check=True)

if __name__ == "__main__":
    main()
