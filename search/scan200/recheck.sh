#!/bin/bash
# Run from the archive. Requires Python 3.8+, Clang or GCC with unsigned 128-bit integers.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
tmp="$(mktemp -d "${TMPDIR:-/tmp}/scan200.XXXXXXXX")"
trap 'rm -f "$tmp"/rows "$tmp"/program "$tmp"/out; rmdir "$tmp"' EXIT
python3 -B rows.py > "$tmp/rows"
python3 -B row_audit.py "$tmp/rows" > "$tmp/out"
cat "$tmp/out"
cmp "$tmp/out" coverage.log
for name in controls lift_audit scan200 crosscheck; do
  "${CXX:-c++}" -O3 -std=c++17 -Wall -Wextra -Werror -pthread "$name.cpp" -o "$tmp/program"
  time "$tmp/program" < "$tmp/rows" > "$tmp/out"
  cat "$tmp/out"
  case "$name" in
    scan200) log=results ;;
    lift_audit) log=lifts ;;
    *) log="$name" ;;
  esac
  cmp "$tmp/out" "$log.log"
  if [[ "$name" = lift_audit && "${1:-}" = --quick ]]; then exit 0; fi
done
