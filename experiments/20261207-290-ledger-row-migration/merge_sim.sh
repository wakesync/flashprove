#!/usr/bin/env bash
# Simulated git merge of two fragment-only PRs onto this branch's tip, in both orders, in a temporary
# clone outside the repository (no remote writes). Each PR adds one p* fragment only (no aggregates,
# as research PRs will after activation). Both merges must be conflict-free, the regenerated
# aggregates byte-identical between orders, and every checker must pass on the merged tree.
# Usage: bash experiments/20261207-290-ledger-row-migration/merge_sim.sh
set -euo pipefail
REPO=$(git rev-parse --show-toplevel)
TIP=$(git -C "$REPO" rev-parse HEAD)
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
FX="$REPO/experiments/20261207-290-ledger-row-migration/fixtures"
git clone --quiet --shared --no-checkout "$REPO" "$T/c"
cd "$T/c"
G=(git -c user.name=sim -c user.email=sim@invalid)
git checkout --quiet --detach "$TIP"
for p in 00901-fixture-alpha 00902-fixture-beta; do
  git checkout --quiet -b "pr-$p" "$TIP"
  cp "$FX/p$p.yaml" research/results.d/
  git add research/results.d/"p$p.yaml"
  "${G[@]}" commit --quiet -m "fixture $p"
done
for order in "00901-fixture-alpha 00902-fixture-beta" "00902-fixture-beta 00901-fixture-alpha"; do
  set -- $order
  git checkout --quiet -B "main-$1" "$TIP"
  "${G[@]}" merge --quiet --no-ff --no-edit "pr-$1"
  "${G[@]}" merge --quiet --no-ff --no-edit "pr-$2"
  python3 scripts/update-results.py > /dev/null
  sha256sum research/results.yaml README.md CLAIMS.md | tee "$T/$1.sha"
  python3 scripts/update-results.py --check
  python3 scripts/check-claims.py
  python3 scripts/check-ledger-diff.py --base "$TIP"
  grep -c '^  - id: fixture-' research/results.yaml
  git checkout --quiet -- research/results.yaml README.md CLAIMS.md
done
if cmp -s "$T/00901-fixture-alpha.sha" "$T/00902-fixture-beta.sha"; then
  echo "merge_sim: PASS (both orders merge cleanly; aggregates byte-identical; checks pass)"
else
  echo "merge_sim: FAIL (aggregates differ between merge orders)"; exit 1
fi
