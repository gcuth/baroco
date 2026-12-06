#!/bin/sh
# Set the project version in every file that holds it.
# Usage: scripts/bump.sh <major.minor.patch>
set -eu

if [ $# -ne 1 ]; then
  echo "usage: scripts/bump.sh <major.minor.patch>" >&2
  exit 64
fi
version=$1
if ! printf '%s\n' "$version" | grep -Eq '^(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)$'; then
  echo "bump.sh: '$version' is not a version such as 0.1.0" >&2
  exit 64
fi

root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)

# Replace the first `version = "..."` line of a file.
set_version() {
  file=$1
  updated=$(awk -v v="$version" '
    !done && /^version = "/ { print "version = \"" v "\""; done = 1; next }
    { print }
    END { if (!done) exit 1 }
  ' "$file") || {
    echo "bump.sh: $file has no version line" >&2
    exit 1
  }
  printf '%s\n' "$updated" > "$file"
}

set_version "$root/lakefile.toml"
set_version "$root/mcp/pyproject.toml"
# `uv.lock` records the package version, so regenerate it.
(cd "$root/mcp" && uv lock --quiet)
echo "version $version"
