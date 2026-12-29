#!/usr/bin/env bash
# Re-run the Qudit BH audit using the pinned mathlib checkout.
# Usage: bash verify.sh /path/to/mathlib [output_dir]
set -euo pipefail
AUDIT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
MATHLIB="$(cd "${1:?Pass the mathlib checkout path}" && pwd)"
OUT="${2:-$AUDIT/.qudit-build}"
mkdir -p "$OUT"
OUT="$(cd "$OUT" && pwd)"
PIN=c44e0c8ee63ca166450922a373c7409c5d26b00b
[[ "$(git -C "$MATHLIB" rev-parse HEAD)" = "$PIN" ]] || {
  echo "Wrong mathlib version. Required commit: $PIN" >&2; exit 1;
}
cd "$MATHLIB"
lake env lean --version | grep -F 'version 4.19.0'
# Resolve dependencies from local import lines, rejecting unknown local imports.
python3 - "$AUDIT" <<'PY' > "$OUT/modules.txt"
import pathlib,re,sys
src=pathlib.Path(sys.argv[1])
paths={f.stem:f for f in src.glob('Qudit_*.lean')}
visited=set()
active=set()
def visit(name):
    if name in visited: return
    if name in active: raise RuntimeError(f'cyclic import: {name}')
    if name not in paths: raise RuntimeError(f'unknown Qudit import: {name}')
    active.add(name)
    for dep in re.findall(r'^import\s+(Qudit_[A-Za-z0-9_]+)\s*$',paths[name].read_text(),re.M):
        visit(dep)
    active.remove(name)
    visited.add(name)
    print(name)
for name in sorted(paths): visit(name)
PY
while IFS= read -r name; do
  printf 'Checking %s...\n' "$name"
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --root="$2" -o "$1/$3.olean" "$2/$3.lean"' sh "$OUT" "$AUDIT" "$name" > "$OUT/$name.log" 2>&1
  if grep -Eq 'error:|sorryAx|declaration uses .sorry.' "$OUT/$name.log"; then
    cat "$OUT/$name.log" >&2
    exit 1
  fi
  # Explicitly printed axiom audits must contain only the standard axioms.
  python3 - "$OUT/$name.log" <<'PY'
import re,sys
log=open(sys.argv[1]).read()
allowed={'propext','Classical.choice','Quot.sound'}
for names in re.findall(r'depends on axioms:\s*\[([^]]*)\]',log):
    extra=set(x.strip() for x in names.split(',') if x.strip())-allowed
    if extra: raise RuntimeError(f'Unexpected axioms: {extra}')
PY
  printf 'Lean process exit code: 0\n' >> "$OUT/$name.log"
done < "$OUT/modules.txt"
echo "All modules checked. Logs: $OUT"
