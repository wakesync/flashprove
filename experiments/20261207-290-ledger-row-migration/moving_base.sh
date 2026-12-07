#!/usr/bin/env bash
# Moving-base recheck (PREREG "If the base changes during migration, recheck parity against the
# actual merge tree"). Merges the given main commit into this branch's tip in a temporary clone
# (no remote writes) and runs the checks on the merge tree. Expected while the fragment store is
# pinned at 91ea6241: the checks FAIL, because rows added on main after the base are in
# results.yaml but not in results.d/. That is the stale-snapshot guard working, not a pass.
# Usage: bash experiments/20261207-290-ledger-row-migration/moving_base.sh <main-commit>
set -u
REPO=$(git rev-parse --show-toplevel)
TIP=$(git -C "$REPO" rev-parse HEAD)
MAIN=$(git -C "$REPO" rev-parse "$1")
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
git clone --quiet --shared --no-checkout "$REPO" "$T/c"
cd "$T/c"
git checkout --quiet --detach "$TIP"
echo "tip $TIP main $MAIN merge-base $(git merge-base "$TIP" "$MAIN")"
echo "rows added on main since the base:"
git diff "$(git merge-base "$TIP" "$MAIN")" "$MAIN" -- research/results.yaml | grep -E '^\+  - id:' | sed 's/^+/  /'
if git -c user.name=sim -c user.email=sim@invalid merge --no-edit --quiet "$MAIN" 2>&1; then
  echo "git merge: clean"
else
  echo "git merge: conflicts in $(git diff --name-only --diff-filter=U | tr '\n' ' ')"
  git -c user.name=sim -c user.email=sim@invalid commit --quiet -a --no-edit 2>/dev/null || true
fi
for c in "python3 scripts/update-results.py --check" "python3 scripts/check-claims.py" \
         "python3 scripts/check-ledger-diff.py --base $MAIN"; do
  echo "\$ ${c/$MAIN/<main>}"
  out=$($c 2>&1); rc=$?
  printf '%s\n' "$out" | head -8
  echo "exit $rc"
done
