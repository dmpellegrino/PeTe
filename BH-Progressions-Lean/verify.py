"""Reproduce the strict Lean 4.19.0 PA build and axiom audit."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "BHProgressions"
TIMEOUT = int(os.environ.get("PA_MODULE_TIMEOUT", "180"))
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
version = subprocess.check_output(["lean", "--version"], text=True)
if "version 4.19.0," not in version:
    raise SystemExit(f"Expected Lean 4.19.0, got {version}")
files = {p.stem: p for p in SRC.glob("*.lean")}
hashes = dict(re.findall(r"(?m)^([^\s]+\.lean): PASS, \d+ reports, sha256=([0-9a-f]{64})$",
                         (ROOT / "audit-lean-4.19.txt").read_text()))
if len(files) != 47 or set(hashes) != {p.name for p in files.values()}:
    raise SystemExit("Unexpected source set")
for p in files.values():
    if hashlib.sha256(p.read_bytes()).hexdigest() != hashes[p.name]:
        raise SystemExit(f"Source hash mismatch: {p.name}")

deps = {n: set(re.findall(r"(?m)^import BHProgressions\.(\S+)", p.read_text()))
        for n, p in files.items()}
order, active = [], set()
def visit(n):
    if n in order:
        return
    if n in active or n not in files:
        raise ValueError(f"Cycle or missing dependency: {n}")
    active.add(n)
    for d in sorted(deps[n]):
        visit(d)
    active.remove(n)
    order.append(n)
for n in sorted(files):
    visit(n)

seen = set()
with tempfile.TemporaryDirectory(prefix="pa-lean-") as tmp:
    stage = Path(tmp)
    mod = stage / "BHProgressions"
    mod.mkdir()
    env = dict(os.environ, LEAN_PATH=str(stage)+os.pathsep+os.environ.get("LEAN_PATH", ""))
    for n in order:
        p = files[n]
        print(f"Checking {p.name}", flush=True)
        r = subprocess.run(["lean", "-j", "1", "-DwarningAsError=true", "--root="+str(ROOT),
                            "-o", str(mod/(n+".olean")), str(p)],
                           text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           env=env, timeout=TIMEOUT)
        print(r.stdout, end="", flush=True)
        r.check_returncode()
        expected = set(re.findall(r"(?m)^#print axioms\s+(\S+)", p.read_text()))
        reports = {k: {a.strip() for a in v.split(",") if a.strip()}
                   for k, v in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", r.stdout)}
        reports.update({k: set() for k in re.findall(r"'([^']+)' does not depend on any axioms", r.stdout)})
        if not expected or set(reports) != expected or seen & expected:
            raise SystemExit(f"Incorrect or duplicate axiom report: {p.name}")
        if "sorryAx" in r.stdout or any(a-ALLOWED for a in reports.values()):
            raise SystemExit(f"Nonstandard axiom: {p.name}")
        seen.update(expected)
        print(f"PASS {p.name} ({len(expected)} declarations)", flush=True)
if len(seen) != 519:
    raise SystemExit(f"Unexpected declaration count: {len(seen)}")
print("PASS: 47 modules, 519 distinct declarations, standard axioms only.")
