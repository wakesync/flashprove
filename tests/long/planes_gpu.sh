#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Proves a toy of tests/long/whole.py on the cards, and compares the proof with the CPU prover's: planes_gpu.sh FOLDER PROVER
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../../own.py" --test "$0" "$@"
set -e
export PROVE_REPLACES=1
d=$(python3 "$(dirname "$0")/../../own.py" --scratch "${1:?}")
options="--test-keys --keep $d/gpu.keep --weights $d/weights"
[ -e $d/gpu.keep ] || "$(dirname "$0")/../commit.py" $d/setup.jsonl $d/gpu.once --prover $2 $options > /dev/null
$2 $d/proof.jsonl $d/gpu.proof $options --requests $d/weights/requests --receipts $d/gpu.receipts --check $MORE | grep -v CPUs
cmp $d/gpu.proof ${3:-$d/proof.proof} && echo the same
