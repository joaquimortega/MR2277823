#!/usr/bin/env bash
# Run comparator with a memory cap, under the lock common to all projects of this machine and the
# build lock of this one.  The log goes to comparator/last_run.log.
set -uo pipefail
cd "$(dirname "$0")/.."
exec 8>/tmp/papers-lean-comparator.lock; flock 8
exec 9>/tmp/MR2277823-lean-build.lock; flock 9
systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 nice -n 19 \
  env LEAN_NUM_THREADS=2 COMPARATOR_BWRAP="$PWD/scripts/bwrap-pkgs" \
  lake comparator --config comparator/config.json > comparator/last_run.log 2>&1
r=$?; echo "exit $r" >> comparator/last_run.log; tail -4 comparator/last_run.log | cut -c1-120; exit $r
