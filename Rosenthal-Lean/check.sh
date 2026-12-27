set -e
m=${MATHLIB_DIR:-.lake/packages/mathlib}
export LEAN_PATH="$PWD:$(printf '%s:' "$m"/.lake/packages/*/.lake/build/lib/lean)$m/.lake/build/lib/lean"
"${LEAN_BIN:-lean}" -j2 -o "$1.olean" "$1.lean"
