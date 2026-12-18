#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Makes the files of small/ anew, on eight GPUs, behind small.py DIR plan: small_prove.sh DIR [PROVER OPTION...]. DIR/small gets them.
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../../own.py" --test "$0" "$@"
set -euo pipefail
d=$(realpath "${1:?}") by=$(realpath "${2:-build/prove}"); shift $(($# > 1 ? 2 : 1)); more=("$@")
p=$d/plan h=$d/plan/0 w=$d/weights k=$d/keep o=$d/small
cd $d/tree; export PROVE_REPLACES=1 PYTHONPATH=.:tests; mkdir -p $k/{,guard/,apart/}master $o/{keep,seals}; chmod -R go= $k
prove() { $by "$@" "${more[@]}"; }
commit() { prove $1master.jsonl $d/unused --weights $2 --keep $3/master; prove $1setup.jsonl $d/unused --weights $2 --keep $3; }
index() { mkdir $d/$2; prove $1 $d/unused --weights $3 --index $d/$2; for x in $2 ${4:-}; do cp $d/$2/index.seal $o/seals/$x.seal; done; }
told() { python3 tests/told.py $d/receipts $d/openings $1 verifier/target/release/verifier "${@:2}"; }
id() { od -An -v -tx1 $1 | tr -d ' \n'; }
python3 tests/exact.py $w cards=8 layers=1 width=256 heads=4 sources=2 neurons=128 experts=8 'ends={"lines": 2048, "at_once": 1}' positions=256 turns=1024 everywhere=true pass \
    'safeguard={"pools": ["question"], "window": 1, "question": 3, "clear": 9, "patterns": 2}' 'fixes={"rotary": [{"base": 500000}], "strict": ["groups", "routers", "width"]}' 'model={"vocabulary": 1992, "heads": 2, "sources": 1}'
ln -s $h/tape $h/tapes $w; python3 batches.py $p/proof.jsonl $w/requests $d/batches
index $p/index.setup.jsonl proof $h; index $p/ranges.jsonl.index.setup ranges $h link; index $h/guard.jsonl.index.setup guard $h guard-link
commit $h/ $w $k; commit $h/guard. $w $k/guard; commit $h/root. $w $k/apart
prove $p/ranges.jsonl $o/keep/weights.proof --weights $w --keep $k --index $d/ranges
prove $h/guard.jsonl $o/keep/safeguard.proof --weights $w --keep $k/guard --index $d/guard
prove $h/root.jsonl $o/keep/root.proof --weights $w --keep $k/apart
cp $k/public/weights.names $o/keep/twin.names; cp $k/apart/public/safeguard.names $o/keep/root.names
printf '{"prompt": [0], "reply": [0], "seed": "%064d", "temperature": 0}\n' 0 > $d/request
prove $h/twin.jsonl $o/keep/twin.proof --weights $w --keep $k --second $k/apart --requests $d/request --receipts $d/receipts --openings $d/openings
told $o/keep/twin.receipt $h/twin.jsonl.thin $o/keep/twin.proof --head weights=$o/keep/weights.proof --names weights=$o/keep/twin.names --head safeguard=$o/keep/root.proof --names safeguard=$o/keep/root.names
prove $h/link.jsonl $o/keep/weights.link --weights $w --keep $k --index $d/ranges
prove $h/guard-link.jsonl $o/keep/safeguard.link --weights $w --keep $k/guard --index $d/guard
cp $k/public/weights.names $k/guard/public/safeguard.names $o/keep
prove $p/proof.jsonl $o/proof --weights $w --keep $k --second $k/guard --index $d/proof --requests $d/batches/0 --receipts $d/receipts --openings $d/openings --layout $o/layout
told $d/told $p/proof.jsonl.thin $o/proof --seal $o/seals/proof.seal --layout $o/layout $(for x in weights safeguard; do echo --head $x=$o/keep/$x.link --names $x=$o/keep/$x.names; done)
head -n 8 $d/told > $o/receipts; python3 -c "from record import *; print(digest(*(y for x in ('thin', 'bound') for y in sorted(Path('$d/kit').glob('*.' + x)))))" > $o/fits
echo "{\"weights\": \"$(id $k/public/weights.id)\", \"safeguard\": \"$(id $k/guard/public/safeguard.id)\", \"root\": \"$(id $k/apart/public/safeguard.id)\"}" > $o/ids
