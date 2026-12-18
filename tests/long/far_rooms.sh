#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# tests/long/far_rooms.sh D: a toy of the far function in two taped rooms, with their total programs. All is proved on the CPU, in about an hour and 21 GB.
# If KL names Lean's programs (run/lean.py), the plan has schedules and is kept, and check.py must ask Lean's tool for toys.
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../../own.py" --test "$0" "$@"
set -eu
export PROVE_REPLACES=1
cd "$(dirname "$0")/../.."
D=$(python3 own.py --scratch "${1:?}"); P=$D/plan
export XDG_CACHE_HOME=$D/cache XDG_STATE_HOME=$D/state PLANNERS=4
prove() {  # program, proof, folder of keys, further options
    mkdir -p $3 $D/replay/$1
    cpu/prove $P/$1.jsonl $2 --test-keys --keep $3 --weights $D --model functions/far/model.py --replay $D/replay/$1 "${@:4}" > /dev/null
}
expect() { "${@:2}" --toy | tail -1 | grep "$1"; }
index() { python3 -c "import kit, sys; from plan import common; print(common.indexes(kit.Path(sys.argv[1]))[kit.Path(sys.argv[2]).resolve()])" "$@"; }
python3 tests/long/far.py $D everywhere=true layers=1 length=256 > /dev/null; mv "$D/requests" "$D/requests256"
python3 tests/long/far.py $D everywhere=true layers=1 > /dev/null; mv "$D/requests" "$D/requests128"
echo '{"function": "far", "for_tests": true, "thin": true, "rooms": [[128, null], [256, null]], "safeguard": {"question": 3, "clear": 9}}' > $D/model
python3 -c "
import kit, record
lean = '${KL:-}'
kit.Path('$P').mkdir()
kit.settle(lean and kit.Path(lean))
model = record.read_model(kit.Path('$D/model')) | dict.fromkeys(['moves', 'plans'] * bool(lean), True)
small = 'engine=' + kit.json.dumps(dict(weight_cosets=1, weight_rate_bits=1) | (dict(moves='plans', laid=True) if lean else {}))
kit.plan(model, kit.Path('$P'), kit.partial(lambda *words: [*record.planner(*words, True), small, 'toy_layers=1'], model))"
ln -s $P/0/tape* $D
for x in "" guard.; do prove 0/${x}master $D/unused $D/keep/master; prove 0/${x}setup $D/unused $D/keep; done
python3 -c "import kit, sys; kit.indexed(*map(kit.Path, sys.argv[1:]))" $P $D/keys cpu/prove
prove ranges $D/keep/public/weights.proof $D/keep --index $D/keys/ranges.index; prove 0/guard $D/keep/public/safeguard.proof $D/keep --index $D/keys/guard.index
cp $D/keys/*.seal $D/keep/public
python3 kit.py make $P $D/keep/public $D/kit > $D/audit
[ -z "${KL:-}" ] || python3 run/lean.py keep $P > /dev/null
echo "{\"weights\": \"$(xxd -p -c 32 $D/keep/public/weights.id)\", \"safeguard\": \"$(xxd -p -c 32 $D/keep/public/safeguard.id)\"}" > $D/ids
for room in 128 256; do
    python3 batches.py $P/$room/proof.jsonl $D/requests$room $D/batches$room > /dev/null
    for program in proof total; do
        mkdir -p $D/$room/$program; B=$D/$room/$program; cp -r "$D/keep/public" "$B/keep"
        prove $room/$program $B/proof $D/keep --index $D/keys/$(index $P $P/$room/$program.jsonl) --requests $D/batches$room/0 --receipts $D/receipts --openings $D/openings
        for x in receipts:$room/$program/receipts openings:every; do python3 tests/told.py $D/${x%:*} $D/openings $D/${x#*:} verifier/target/release/verifier $D/kit/$room/$program.thin $B/proof --toy --keep $D/keep --seal $D/kit/$room/$program.seal; done
        python3 -m functions.ends.revealed $D/every > $B.committed
        [ $program = proof ] || touch $B/total
        expect "^CONSISTENT" python3 check.py $D/kit/$room $D/ids $B --committed $B.committed ${KL:+--lean needed}
        expect "PASSED" python3 check.py $D/kit/$room $D/ids $B --requests $D/batches$room/0 ${KL:+--lean needed}  # The replies are random.
    done
    for x in "" -total; do
        expect "^YES" verifier/target/release/verifier $P/$room$x/proof.jsonl $D/$room/$([ -z "$x" ] && echo proof || echo total)/proof --keep $D/keep --tapes $P/$room$x/0
    done
done
expect "does not fit its description\|has another length" verifier/target/release/verifier $D/kit/128/proof.thin $D/128/proof/proof --keep $D/keep --seal $D/kit/256/proof.seal > /dev/null
expect "^NO:" verifier/target/release/verifier $D/kit/256/proof.thin $D/128/proof/proof --keep $D/keep
expect "^NO:" verifier/target/release/verifier $D/kit/128/proof.thin $D/256/proof/proof --keep $D/keep
expect "^NO:" verifier/target/release/verifier $D/kit/256/total.thin $D/128/total/proof --keep $D/keep
expect "^NO:" verifier/target/release/verifier $D/kit/128/total.thin $D/128/proof/proof --keep $D/keep
test -z "$(find $D/kit -name '*.jsonl')"
echo passed
