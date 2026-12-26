#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp Transfer.lean Minima.lean "$work/"
cd "$work"
printf 'leanprover/lean4:v4.19.0\n' > lean-toolchain
"${LEAN:-lean}" --version | grep -F 'version 4.19.0,' ||
  { echo 'Lean 4.19.0 is required' >&2; exit 1; }
export LEAN_PATH=.
"${LEAN:-lean}" -j1 -o Transfer.olean Transfer.lean
"${LEAN:-lean}" -j1 Minima.lean
