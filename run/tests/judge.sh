#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# A spec with a judge and a flag on it, from texts to a client's yes: judge.sh DIR
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../../own.py" --test "$0" "$@"
set -eo pipefail
cd "$(dirname "$0")/../.."
d=$(python3 own.py --scratch "${1:?}") spec="$d/toy.model $d/rules $d/par"
python3 run/toy.py make $d/toy --fastest --unplanned --judges 16
cp examples/toy.model examples/toy.constants $d
own="model = file(\"toy.model\", 0x$(./fp digest $d/toy.model | sed -n 's/^model //p')), start_token = 5, max_input = 120"
sed "s/reveal = ./second = Judge($own, prompt_length = 16, question_length = 20, expect = 0) flag = piece or not second &second, flag, /" examples/toy-served.constraints > $d/rules
mkdir -m 700 $d/guard; cp $d/toy/guard/question $d/guard
! ./fp check $d/toy.model $d/rules examples/toy-served.par || exit 4
sed 's/lengths/&, pairs/; s/  shown/  judge_key = Key(length = 128, slots = 2)\n&/' examples/toy-served.par > $d/par
./fp index $spec $d/keys --toy
commit() { ./fp commit $1 $d/toy/maverick "${@:2}" --mark $d/mark; }
! commit $d/keys $d/site --safeguards $d/guard || exit 4
commit $d/keys/judge $d/judge --safeguards $d/toy/guard
cp -r $d/toy/maverick $d/turned; sed -i 's/|user|/|x|/g; s/|assistant|/|user|/g; s/|x|/|assistant|/g' $d/turned/tokenizer.json
{ ./fp commit $d/keys $d/turned $d/odd --judge $d/judge --safeguards $d/guard --mark $d/mark 2>&1 || :; } | grep "numbers its tokens otherwise"
commit $d/keys $d/site --judge $d/judge --safeguards $d/guard | tail -n 1 > $d/pins
diff -r $d/keys/verifier $d/site/private/kit
./fp index $d/site/public/record/{model,constraints,par} $d/again --toy --from $d/site/public
diff -r $d/keys/verifier $d/again/verifier
./fp verify-commitment $d/keys/verifier $d/pins $d/site/public --toy
run/tests/road.sh $d/site $d/road 2
grep -qE '^line 1: yes.*; bits: (saturated, )?policy$' $d/road/said  # The seed picks the tokens.
echo ok
