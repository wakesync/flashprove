#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# tests/long/far_thin.sh D [setting=value ...]: a toy of the far function with a tape, proved on the CPU and read by both verifiers.
# If KL names the folder of the kernel's programs, these compile the tape and check schedule, plans and proof.
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../../own.py" --test "$0" "$@"
set -eu
export PROVE_REPLACES=1
cd "$(dirname "$0")/../.."
D=$(python3 own.py --scratch "${1:?}"); shift
[ -z "${KL:-}" ] || { set -- "$@" 'engine={"moves":"plans"}'; export KLT="$KL/klt tape" MOVES=1; }
TAPE=${TAPE:-12 12 48 112 20} python3 tests/long/far.py "$D" layers=2 thin=true "$@" | tail -2
python3 -m plan.thin "$D/program" "$D" "$D/setup"
python3 -m plan.blind "$D/program"
PYTHONPATH=. python3 tests/long/fed_twice.py "$D/program" "$D/tape"
python3 tests/prove.py "$D" "$D/out" "${PROVER:-cpu/prove}" --model functions/far/model.py
verifier/target/release/verifier "$D/program" "$D/out/batch.proof" --keep "$D/out/keep" --tapes "$D" --toy | tail -1
verifier/target/release/verifier "$D/program.thin" "$D/out/batch.proof" --keep "$D/out/keep" --toy | tail -1
[ -n "${KL:-}" ] || exit 0
PYTHONPATH=. python3 tests/told.py "$D/out/receipts" "$D/out/openings" "$D/out/told" verifier/target/release/verifier "$D/program.thin" "$D/out/batch.proof" --keep "$D/out/keep" --toy
cd "$D"; cp out/keep/index.seal program.moves.seal
"$KL/klp" program.moves
"$KL/klt" verify program.moves out/weights.proof out/keep/public/weights.names out/batch.proof out/told gweights=out/safeguard.proof gnames=out/keep/public/safeguard.names \
    tape0=tape/addresses once=weights.once.moves gonce=safeguard.once.moves
