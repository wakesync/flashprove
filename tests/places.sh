#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The GPU prover must write the CPU's bytes: sh tests/places.sh plan|commit|prove DIR CARDS
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../own.py" --test "$0" "$@"
set -e
export PROVE_REPLACES=1
cd "$(dirname "$0")/.."
for size in toy chunks; do
    dir=$(python3 own.py --scratch "${2:?}")/$size-$3
    if [ $1 = plan ]; then
        python3 tests/tick.py $dir --size $size --layers 1 --cards $3 --sides 2 > /dev/null
        printf '{"seed": "%064d", "temperature": 0, "prompt": [1], "reply": [2]}\n' 0 > $dir/requests
        tests/commit.py $dir/setup $dir/setup.proof --test-keys --keep $dir > /dev/null
        cpu/prove $dir/program $dir/cpu.proof --test-keys --keep $dir --requests $dir/requests > /dev/null
    elif [ $1 = commit ]; then
        tests/commit.py $dir/setup $dir/setup.proof --test-keys --keep $dir/gpu --prover build/prove > /dev/null
    else
        build/prove $dir/program $dir/gpu.proof --test-keys --keep $dir/gpu --requests $dir/requests --receipts $dir/receipts --check > /dev/null
        cmp $dir/cpu.proof $dir/gpu.proof && echo "$dir: equal"
    fi
done
