#!/usr/bin/env bash
# Run from a Lean 4.34.1 environment with the proof modules on LEAN_PATH.
set -eu
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to the compiled proof and mathlib libraries. See lean/README.md.}"
build="$(mktemp -d "${TMPDIR:-/tmp}/absolute-hodge.XXXXXXXX")"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
lean --version
lean -j1 -s65536 -DautoImplicit=false -DElab.async=false -o "$build/Submission.olean" Submission.lean
lean -j1 -s65536 --run lean/reproduction/CheckNew.lean Submission
