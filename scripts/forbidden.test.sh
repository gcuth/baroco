#!/bin/sh
# Test scripts/forbidden.sh: it must reject every fixture under fixtures/forbidden/reject
# (naming line 2), accept every fixture under fixtures/forbidden/accept, and fail on a path
# that does not exist.
set -eu

root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
search="$root/scripts/forbidden.sh"
failures=0

rejected=$(find "$root/fixtures/forbidden/reject" -type f -name '*.lean')
accepted=$(find "$root/fixtures/forbidden/accept" -type f -name '*.lean')

for file in $rejected; do
  if output=$("$search" "$file" 2>&1); then
    echo "FAIL: the search accepted $file"
    failures=$((failures + 1))
  elif ! printf '%s\n' "$output" | grep -Fq "$file:2:"; then
    echo "FAIL: the search did not name line 2 of $file"
    failures=$((failures + 1))
  fi
done

for file in $accepted; do
  if ! "$search" "$file" >/dev/null 2>&1; then
    echo "FAIL: the search rejected $file"
    failures=$((failures + 1))
  fi
done

if "$search" "$root/fixtures/forbidden/no-such-path" >/dev/null 2>&1; then
  echo "FAIL: the search accepted a path that does not exist"
  failures=$((failures + 1))
fi

if [ "$failures" -ne 0 ]; then
  exit 1
fi
echo "forbidden.sh: all fixtures give the expected result"
