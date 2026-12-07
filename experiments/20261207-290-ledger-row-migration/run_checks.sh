#!/usr/bin/env bash
# Run every local check on the working tree and log each command with its exit code.
# Usage: bash experiments/20261207-290-ledger-row-migration/run_checks.sh > runs/checks.log 2>&1
set -u
cd "$(git rev-parse --show-toplevel)"
echo "HEAD $(git rev-parse HEAD)"
for c in "bash scripts/check-no-host-paths.sh" \
         "python3 scripts/update-results.py --check" \
         "python3 scripts/check-claims.py" \
         "python3 scripts/check-ledger-diff.py --base 91ea6241fc7275968a2de1f954615e04ec940e94" \
         "python3 research/coverage/check_inventory.py" \
         "python3 research/coverage/selftest_checker.py"; do
  echo "\$ $c"
  out=$($c 2>&1); rc=$?
  if [ "${c#*selftest}" != "$c" ]; then printf '%s\n' "$out" | grep -E '"(ok|M1[5-7]_[a-z_]+|P1_[a-z_]+)"' ; else printf '%s\n' "$out"; fi
  echo "exit $rc"
done
