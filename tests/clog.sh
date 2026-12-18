#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The gate for new kernels: the clogged build (tests/clog.py) must write the proofs that a toy has from tests/row.py prove_toy.
#   clog.sh build COPY                      copies this tree into a new folder and builds there
#   clog.sh run COPY OUT PLAN/OWN...        on two cards
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../own.py" --test "$0" "$@"
set -e
export PROVE_REPLACES=1
root=$(realpath "$(dirname "$0")/..")
if [ $1 = build ]; then
    mkdir -p "$2" && touch "$2/.scratch" && cp -r "$root/Makefile" "$root/VERSION" "$root/prover" "$root/functions" "$root/third_party" "$2" && python3 "$root/tests/clog.py" "$2" && exec make -C "$2" -j8 build/prove
fi
copy=${2:?} out=${3:?}
shift 3
mkdir -p $out
for home; do
    for often in 2 16; do
        CLOG=$often $copy/build/prove $home/../proof.jsonl $out/proof.% --weights $home/weights --keep $home/cards --requests $home/batches/0 --layout $out/layout \
            --thin "${THIN:-$root/verifier/target/release/verifier}" --check --test-keys --batches 6 > $out/log
        for proof in $out/proof.*; do cmp $proof $home/batch.cards.proof; done
    done
done
echo passed
