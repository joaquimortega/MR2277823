#!/usr/bin/env bash
# Squash-merge a task branch into main after checks.
# Usage: scripts/merge_impl.sh <task-name> "<commit message>" [branch-prefix]
#   (branch <prefix>/<task-name>, worktree ../wt-MR2277823/<task-name>; default prefix: impl)
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"; cd "$root"
t="$1"; msg="$2"; prefix="${3:-impl}"
echo "== files changed:"; git diff --stat main...$prefix/$t | tail -n +1
if git diff --name-only main...$prefix/$t | grep -qE '^(literature|fixed)'; then
  echo "REFUSED: branch touches literature/ or fixed/"; exit 1; fi
git merge -q --squash $prefix/$t
git commit -q -m "$msg

Co-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>"
[ -f literature/2006MSJapan.pdf ] || { echo "LITERATURE MISSING"; exit 1; }
log=$(mktemp); scripts/lbuild DensitiesHarmonicMeasure >"$log" 2>&1 || true
grep -v "declaration uses .sorry." "$log" | grep -iE "warning|error" | head -5 || true
tail -1 "$log"; rm -f "$log"
if git rev-parse -q --verify scaffold-reviewed >/dev/null; then python3 scripts/check_statements.py scaffold-reviewed . | tail -1; fi
python3 scripts/check_binders.py DensitiesHarmonicMeasure | tail -1
git worktree remove --force ../wt-MR2277823/$t && git branch -D $prefix/$t >/dev/null
echo "remaining sorries: $(grep -rw --include=*.lean -c sorry DensitiesHarmonicMeasure | awk -F: '{s+=$2} END {print s}')"
