#!/bin/sh
# Run every check of the project. CI runs this script; run it before every commit.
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

step "python environment"
cd "$root/mcp"
uv sync --locked --quiet

step "shellcheck"
uv run --locked shellcheck "$root"/scripts/*.sh

step "ruff"
uv run --locked ruff check . ../eval
uv run --locked ruff format --check . ../eval

step "mypy"
uv run --locked mypy

step "pyright"
uv run --locked pyright

step "pytest"
uv run --locked pytest -q

printf '\nAll checks passed.\n'
