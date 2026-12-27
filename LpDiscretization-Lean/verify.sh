#!/usr/bin/env bash
set -eu
src=$(dirname "$0")
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
mkdir "$build/LPChunks"
export LEAN_PATH="$build:${LEAN_PATH:-}"
while IFS= read -r name; do
  echo "Checking $name"
  flags=()
  if [ "$name" = TheoremA ]; then
    flags=(-t0 -DwarningAsError=true)
  fi
  lean --root="$src" -j2 "${flags[@]}" -o "$build/LPChunks/$name.olean" "$src/LPChunks/$name.lean"
done < "$src/modules.txt"
