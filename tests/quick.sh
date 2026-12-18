#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Proofs pass, and changed ones fail, on toys and CPUs: tests/quick.sh [DIR]. JOBS of them run at a time. Up to 30 minutes on 12 cores, with the first build.
. "$(dirname "$0")/jobs.sh"
# jobs
python3 tests/safeguard.py $D 2 --packed --tie --clamps; ABREAST=4 python3 tests/masks.py $D/program
python3 tests/tape.py 2
python3 tests/tiled_thin.py; ONLY=bare python3 tests/masks.py out/thin2-1-3-5-0/program
python3 tests/ints.py --cells --set '{"slopes": 4096}' prove | grep YES
python3 tests/ints.py --cells --slots 2 --set '{"slopes": 4096, "turns": 8192}' prove | grep YES
python3 tests/guard_settings.py $D 2 --packed once; ONLY='folds follow|second do' python3 tests/masks.py $D/guard
python3 tests/guard_settings.py $D 2 --packed batch
python3 tests/guard_settings.py $D 2 --packed bare
python3 tests/late.py --quick; judged out/late2/{program,out/batch.proof,out/keep}
python3 tests/tape_class.py; python3 tests/pinned.py | says ok; python3 tests/published.py $D/p | says ok; python3 tests/emitted.py $D/e | says ok
python3 tests/ends.py $D 2 --packed; ONLY='committed late' python3 tests/masks.py $D/program
python3 tests/ends.py $D 2 --exact
python3 tests/safeguard.py $D 2 --packed
python3 tests/tiled.py
python3 tests/reference_constraints.py $D | says ok
tests/reference_road.sh $D policy | says ok
python3 tests/ints.py plan --whole --set '{"sides":2}' | says passed
for x in 1 2; do python3 tests/exact.py $D/$x cards=$x; python3 -m plan.audit $D/$x/program | grep passed; done
python3 tests/link.py 2 | says ok; python3 tests/twin.py $D | says ok
python3 tests/binary.py --dir $D --verifier verifier/target/release/verifier
python3 tests/binary.py --run 8 --dir $D --verifier verifier/target/release/verifier
python3 tests/ops.py clear --cards 2 --dir $D; python3 tests/ops.py bare --dir $D --verifier $PWD/verifier/target/release/verifier; python3 tests/put_off.py $D | says ok; for x in 1 2; do printf '1 sum a b %016d\n1 sum a c %016d\n' $x 3 > $D/$x; done; { python3 cpu/diff.py $D/1 $D/2 || :; } | grep 'a b differs'
tick --cards 1; second
tick --cards 2; python3 tests/form.py $D | says ok
tick --cards 8
tick --cards 2 --sides 2; second
tick --cards 8 --sides 2; second
tick --cards 2 --set '{"block": 1024}'; python3 -m plan.audit $D/tick/program | grep passed
tick --cards 2 --size wide; python3 -m plan.audit $D/tick/program | grep passed
tick --cards 8 --sides 2 --layers 1 --draw 16 3
tick --cards 2 --sides 2 --size chunks --layers 1 --woven; python3 -m plan.audit $D/tick/program | grep passed
sh tests/tape.sh $D --cards 2 --sides 2 --set '{"tape": "11 6 24 112 16", "position_bits": 6, "weight_running": 2048, "byte_price": 30}' | grep -c ^YES | grep 2; python3 -m plan.blind $D/program | grep agrees
python3 tests/indexed.py $D | says ok
for x in 1 2 8; do python3 tests/reading.py $D/$x $x | says ok; done
python3 tests/cells.py; python3 tests/cells.py bent; python3 tests/cells.py wider; python3 tests/formats.py; python3 tests/schema.py; python3 tests/budgets.py
python3 tests/curves.py; python3 tests/guards.py; python3 tests/noise.py; python3 tests/spec.py | says ok; python3 tests/keys.py $D | says ok; python3 tests/members.py | says ok; python3 tests/catalog.py | says ok; python3 tests/fitted.py; python3 tests/pins_read.py | says ok
python3 tests/each_field.py | says ok
python3 tests/harm.py $D | says ok
python3 tests/served.py | says ok; python3 tests/labels.py | says ok
python3 tests/takes.py | says ok
python3 tests/host.py | says ok
stored
python3 tests/lowered.py $D | says ok
./fp key examples/stored/kit | grep "^# key $(head -c 64 client/kits.txt)"
python3 tests/unable.py $D | says ok
python3 tests/vouched.py $D | says ok
python3 tests/shares.py $D | says ok
python3 tests/laid.py $D | says ok
python3 tests/instructions.py; python3 tests/options.py; python3 tests/keyed.py
python3 tests/rule.py | says ok; python3 run/tests/text.py | says ok; python3 run/tests/door.py | says passed; python3 run/tests/admit.py; python3 run/tests/master.py | says ok; python3 run/tests/silent.py | says ok; python3 run/tests/fill.py
