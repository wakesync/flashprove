#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# tests/long/far_kit.sh D: a toy of the far function on the CPU, from the record to check.py's verdicts by both programs. It takes 25 minutes and 25 GB.
# If KL names Lean's programs (run/lean.py), both programs get schedules and are kept, and Lean's tool for toys is asked too.
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../../own.py" --test "$0" "$@"
set -eu
export PROVE_REPLACES=1
cd "$(dirname "$0")/../.."
D=$(python3 own.py --scratch "${1:?}"); mkdir -p $D/plan
export XDG_CACHE_HOME=$D/cache XDG_STATE_HOME=$D/state
prove() {  # program, proof, folder of keys, further options
    mkdir -p $3 $D/replay/$1
    cpu/prove $D/plan/$1.jsonl $2 --test-keys --keep $3 --weights $D --model functions/far/model.py --replay $D/replay/$1 "${@:4}" > /dev/null
}
index() { python3 -c "import kit, sys; from plan import common; print(common.indexes(kit.Path(sys.argv[1]))[kit.Path(sys.argv[2]).resolve()])" "$@"; }
python3 tests/long/far.py $D everywhere=true layers=1 > /dev/null
echo '{"function": "far", "for_tests": true, "thin": true, "rooms": [[128, null]], "safeguard": {"question": 3, "clear": 9}}' > $D/model
python3 -c "
import kit, record
lean = '${KL:-}'
kit.settle(lean and kit.Path(lean))
model = record.read_model(kit.Path('$D/model')) | dict.fromkeys(['moves', 'plans'] * bool(lean), True)
small = 'engine=' + kit.json.dumps(dict(weight_cosets=1, weight_rate_bits=1) | (dict(moves='plans', laid=True) if lean else {}))
kit.plan(model, kit.Path('$D/plan'), kit.partial(lambda *words: [*record.planner(*words, True), small, 'toy_layers=1'], model))"
ln -s $D/plan/0/tape* $D
python3 kit.py index $D/plan $D/keys > $D/audit; mv $D/keys/kit/128 $D/kit
[ -z "${KL:-}" ] || python3 run/lean.py keep $D/plan
python3 batches.py $D/plan/128/proof.jsonl $D/requests $D/batches > /dev/null
for x in "" guard.; do prove 0/${x}master $D/unused $D/keep/master; prove 0/${x}setup $D/unused $D/keep; done
prove ranges $D/keep/public/weights.proof $D/keep --index $D/keys/ranges.index; prove 0/guard $D/keep/public/safeguard.proof $D/keep --index $D/keys/guard.index
echo "{\"weights\": \"$(xxd -p -c 32 $D/keep/public/weights.id)\", \"safeguard\": \"$(xxd -p -c 32 $D/keep/public/safeguard.id)\"}" > $D/ids
for program in proof total; do
    mkdir $D/$program; [ $program = proof ] || touch $D/total/total
    prove 128/$program $D/$program/proof $D/keep --index $D/keys/$(index $D/plan $D/plan/128/$program.jsonl) --requests $D/batches/0 --receipts $D/receipts --openings $D/openings
    for x in receipts:$program/receipts openings:every; do python3 tests/told.py $D/${x%:*} $D/openings $D/${x#*:} verifier/target/release/verifier $D/kit/$program.thin $D/$program/proof --toy --keep $D/keep --seal $D/kit/$program.seal; done
    python3 -m functions.ends.revealed $D/every > $D/$program.committed
    cp -r "$D/keep/public" "$D/$program/keep"
    python3 check.py $D/kit $D/ids $D/$program --committed $D/$program.committed --toy | tee $D/$program.read | tail -1 | grep "^CONSISTENT"
    python3 check.py $D/kit $D/ids $D/$program --requests $D/batches/0 --toy | tail -1 | grep "PASSED"  # The replies are random.
done
grep -q "with the total program" $D/total.read
[ -z "${KL:-}" ] || test $(cat $D/proof.read $D/total.read | grep -c "^CONSISTENT.* (.*with Lean") = 2
test "$(grep -h "^request" $D/proof.read; grep -oh '"score": *[^]]*' $D/proof/receipts)" = "$(grep -h "^request" $D/total.read; grep -oh '"score": *[^]]*' $D/total/receipts)"
for stack in weights safeguard; do
    sed -E "s/($stack.: .)[0-9a-f]+/\1$(printf %064d 0)/" $D/ids > $D/other
    python3 check.py $D/kit $D/other $D/total --committed $D/total.committed --toy | tail -1 | grep "^NO: .* other commitments"
done
rm "$D/total/total"; touch $D/proof/total
python3 check.py $D/kit $D/ids $D/proof --committed $D/proof.committed --toy | tail -1 | grep "^NO:"
python3 check.py $D/kit $D/ids $D/total --committed $D/total.committed --toy | tail -1 | grep "^NO:"
echo passed
