#!/bin/sh
# Run every check of the project. CI runs this script. Run it before each commit.
set -eu

root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
cd "$root"

step() {
  printf '\n== %s\n' "$1"
}

step "forbidden constructs"
scripts/forbidden.test.sh
scripts/forbidden.sh

step "lake build"
lake build

step "lake test"
lake test

step "lake lint"
lake lint

printf '\nAll checks passed.\n'
