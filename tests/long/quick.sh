#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Long requests on toys and CPUs, as tests/quick.sh: tests/long/quick.sh [DIR]. 30 to 45 minutes on 12 cores. Jobs of parts that the tree lacks pass unrun.
far() {
    [ -d functions/far ] || return 0
    python3 tests/long/far.py $D/w layers=1 'engine={"narrow":3}' "$@"
    python3 -m plan.audit $D/w/program | grep passed
    python3 tests/prove.py $D/w $D/o cpu/prove --model functions/far/model.py
    verdict() { verifier/target/release/verifier --toy $D/w/program $D/o/batch.proof --keep $D/o/keep --receipts $D/o/receipts --openings $D/o/openings --layout $D/o/layout; }
    verdict | says ^YES
    own() { verifier/target/release/verifier --toy $D/w/program $D/o/batch.proof --keep $D/o/keep --layout $D/o/layout "$@"; }
    head -n 1 $D/o/receipts > $D/one; python3 tests/told.py $D/one $D/o/openings $D/told verifier/target/release/verifier --toy $D/w/program $D/o/batch.proof --keep $D/o/keep --layout $D/o/layout
    own --receipts $D/told | grep "^request 0: bits"
    refuses own --receipts $D/one
    python3 tests/flip.py $D/o/batch.proof
    refuses verdict
}
chained() { [ ! -d plan/chain ] || "$@"; }
export -f far chained
needs=memory
. "$(dirname "$0")/../jobs.sh"
# jobs
python3 tests/long/whole.py ranges | grep -a ^YES
python3 tests/long/whole.py --safeguard --own prove | grep -a ^YES; x=out/whole-2x2-2x1x512-2-512-128-prove/proof.jsonl; python3 tests/long/own_file.py $x $x.own
python3 tests/long/whole.py --safeguard --clamps --slots 2 prove | grep -a -c "^YES\|0: bits 87$\|1: bits 2$" | says 3
python3 tests/long/whole.py --safeguard --stated --slots 2 prove | grep -a ^YES; python3 tests/long/whole.py --safeguard spelled | says ok
python3 tests/long/whole.py same --positions 1024 --pairs 40 | says same
python3 tests/long/whole.py same --keys 512 --halves --pairs 1.5 --cards 4 --heads 4 --positions 256 | says same
python3 tests/long/whole.py check; python3 tests/long/whole.py forced; python3 tests/long/whole_text.py $D; python3 tests/long/whole_clamps.py
far total=true strips=1 'turning=[0]' slots=1
far 'turning=[0]' slots=1
far
python3 tests/long/spread_ends.py $D 2
python3 tests/long/long_ends.py $D edges
python3 tests/long/long_ends.py $D judge widths
python3 tests/long/long_ends.py $D classifier
python3 tests/long/long_rooms.py; python3 run/tests/keeps.py $D/keeps
python3 tests/long/long_text.py $D
chained python3 tests/long/far.py $D layers=2; chained python3 tests/long/long_faults.py $D/program
chained python3 tests/long/chain.py --cards 2
chained python3 tests/long/folded.py --cards 1 2 --dir $D --verifier verifier/target/release/verifier
chained python3 tests/long/far_record.py; chained python3 tests/long/far_codes.py; chained python3 tests/long/far_setup.py
chained sh tests/long/far_serve.sh
chained python3 tests/long/far_bound.py fixes
chained python3 tests/strict.py paired 5/10
chained python3 tests/pins.py paired 2/4
chained python3 tests/long/paired.py $D
chained python3 tests/long/ops_long.py --cards 2 --dir $D
