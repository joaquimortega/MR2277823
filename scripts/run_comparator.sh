#!/usr/bin/env bash
# Run comparator with a memory cap, under the lock common to all projects of this machine and the
# build lock of this one: once for each comparator/config*.json, one after the other (all the
# theorems in a single run exceed the cap).  The logs go to comparator/last_run.log.
# A part that does not fit in 12 GB is run again with 18 GB, if at least 22 GB are available.
# Usage: scripts/run_comparator.sh [config numbers, default: all]
set -uo pipefail
cd "$(dirname "$0")/.."
exec 8>/tmp/papers-lean-comparator.lock; flock 8
log=comparator/last_run.log; bad=0
if [ $# -eq 0 ]; then : > "$log"; set -- $(ls comparator/config*.json | sed 's/[^0-9]//g'); fi
run() {  # run <config number> <cap>; the build lock is taken for each run
  echo "=== config$1.json (MemoryMax=$2)" >> "$log"
  ( flock 9
    systemd-run --user --scope -q -p MemoryMax="$2" -p MemorySwapMax=0 nice -n 19 \
      env LEAN_NUM_THREADS=2 COMPARATOR_BWRAP="$PWD/scripts/bwrap-pkgs" \
      lake comparator --config "comparator/config$1.json" >> "$log" 2>&1
  ) 9>/tmp/MR2277823-lean-build.lock
  local r=$?; echo "exit $r" >> "$log"
  echo "config$1 ($2): exit $r: $(tail -2 "$log" | head -1 | cut -c1-100)"; return $r
}
for i in "$@"; do
  run "$i" 12G; r=$?
  if [ $r -eq 143 ] || [ $r -eq 137 ]; then  # out of memory
    if [ "$(free -g | awk '/^Mem/ {print $7}')" -ge 22 ]; then run "$i" 18G; r=$?
    else echo "config$i: not enough free memory for a run with 18 GB"; fi
  fi
  [ $r -eq 0 ] || bad=1
done
exit $bad
