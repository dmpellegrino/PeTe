#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c revised29/baseline.sha256
: "${MATHLIB_DIR:?Set MATHLIB_DIR to a built Mathlib v4.19.0 checkout}"
LEAN_BIN=${LEAN_BIN:-lean}
"$LEAN_BIN" --version
"$LEAN_BIN" --version | grep -q 'version 4.19.0'
export LEAN_BIN MATHLIB_DIR
bash build.sh
export LEAN_PATH="$PWD:$PWD/revised29/certified:$(printf '%s:' "$MATHLIB_DIR"/.lake/packages/*/.lake/build/lib/lean)$MATHLIB_DIR/.lake/build/lib/lean"
for name in $(cat revised29/certified-modules.txt); do
  "$LEAN_BIN" -j2 -o "revised29/certified/$name.olean" "revised29/certified/$name.lean"
done
echo 'Certified additions have been rebuilt.'
