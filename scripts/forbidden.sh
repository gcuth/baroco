#!/bin/sh
# Search Lean sources for constructs that the project forbids (see "Rules for code" in
# docs/development.md).
#
# In every file:        sorry, native_decide, an axiom declaration.
# On the checking path: partial definitions, unsafe, implemented_by, extern.
# The checking path is every file outside a `Wire` directory, except `Main.lean`.
#
# Usage: scripts/forbidden.sh [path...]
# With no path, the search covers the library and the executable.
set -eu

root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
if [ $# -eq 0 ]; then
  set -- "$root/Baroco" "$root/Baroco.lean" "$root/Main.lean"
fi

before='(^|[^[:alnum:]_.])'
after='([^[:alnum:]_]|$)'
modifiers='(@\[[^]]*\][[:space:]]*)*((private|protected|public|noncomputable|unsafe|partial|nonrec)[[:space:]]+)*'

everywhere="${before}(sorry|native_decide)${after}|^[[:space:]]*${modifiers}axiom[[:space:]]"
checking_path="${before}partial[[:space:]]+(def|instance|abbrev|opaque|theorem)${after}|${before}(unsafe|implemented_by|extern)${after}"

# If `find` fails (on a path that does not exist, for example), the script stops.
files=$(find "$@" -type f -name '*.lean')
files=$(printf '%s\n' "$files" | sort)

found=0
set -f
IFS='
'
for file in $files; do
  case "$file" in
    */Wire/* | */Main.lean | Main.lean) pattern=$everywhere ;;
    *) pattern="$everywhere|$checking_path" ;;
  esac
  status=0
  matches=$(grep -nE "$pattern" "$file") || status=$?
  case $status in
    0)
      printf '%s\n' "$matches" | sed "s|^|$file:|"
      found=1
      ;;
    1) ;;
    *)
      echo "forbidden.sh: cannot search $file" >&2
      exit 2
      ;;
  esac
done

if [ "$found" -ne 0 ]; then
  echo "forbidden.sh: the lines above use a forbidden construct" >&2
  exit 1
fi
