#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# tests/tick.py with a tape: sh tests/tape.sh DIR [its options]
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../own.py" --test "$0" "$@"
set -e
export PROVE_REPLACES=1
cd "$(dirname "$0")/.."
dir=$(python3 own.py --scratch "${1:?}"); shift; mkdir -p $dir/tape
python3 tests/tick.py $dir --set '{"tape": "11 4 22 68 9", "position_bits": 6, "weight_running": 2048}' "$@" | head -1
python3 -m plan.thin $dir/program $dir $dir/setup
tests/commit.py $dir/setup $dir/setup.proof --test-keys --keep $dir --weights $dir > /dev/null
cpu/prove $dir/program $dir/proof --test-keys --keep $dir --weights $dir $CHECK
verifier/target/release/verifier --toy $dir/program $dir/proof --keep $dir | tail -1
verifier/target/release/verifier $dir/program.thin $dir/proof --toy --keep $dir | tail -1
