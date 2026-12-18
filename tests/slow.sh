#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The longer toys, on CPUs: tests/slow.sh [DIR [SETTINGS.json of ten bits]]. About 13 hours on 12 cores and 32 GB, with JOBS at a time. A job may take 15 GB, one that runs alone 31, and that of reference_bf16.py wants a machine of 40. If KL names Lean's programs (run/lean.py), they are asked too, in three hours more.
export JOBS=${JOBS:-2} OMP_NUM_THREADS=${OMP_NUM_THREADS:-6} TEN=${2:+$(realpath $2)}
needs="memory z3 transformers"
. "$(dirname "$0")/jobs.sh"
# jobs
[ -e SUMS ] || unrun SUMS; tests/listed.sh
[ -e lean/tools ] || unrun lean/; tests/lean_sums.sh
python3 tests/frame.py
for x in transformer hybrid general; do python3 tests/reference_$x.py; done
python3 tests/reference_hybrid.py all
tests/reference_road.sh $D whole shared classifier judge alone tables public proof proof_bf16 capped | says ok
tests/reference_road.sh $D round fewer pinned proof_class | says ok
[ -d tests/long ] || unrun tests/long; tests/reference_road.sh $D long rooms far $([ ! -d functions/far ] || echo paired) | says ok
alone python3 tests/reference_bf16.py; python3 tests/reference_bf16.py prove
alone test -n "$KL" || unrun KL; for x in transformer.py general.py "hybrid.py all" bf16.py; do python3 tests/lean_eval.py keep $D tests/reference_$x; done; python3 tests/lean_eval.py same $KL/kle $D; python3 tests/lean_rules.py $KL/kle; python3 tests/lean_tables.py $KL/kle; python3 tests/spec.py $KL/kld; python3 tests/members.py $KL/kld
test -n "$KL" || unrun KL; python3 tests/lean_tables.py $KL/kle | says ok; for x in free private states; do python3 tests/lean_ranges_bf16.py $KL/kle $x; done
alone test -n "$KL" || unrun KL; export KLE=$KL/kle OMP_NUM_THREADS=1 LEAN_NUM_THREADS=1; python3 tests/ranges_keygen.py; python3 tests/ranges.py general:round:2 transformer:round:1 transformer:far:1 hybrid:round:0
test -n "$KL" || unrun KL; KLE=$KL/kle tests/reference_road.sh $D whole classifier judge long alone round | says ok
python3 tests/required.py | says ok
python3 tests/required.py toy $D | says ok
alone env OMP_NUM_THREADS=1 python3 tests/ranges.py
python3 tests/ranges_keygen.py; python3 tests/schemes.py
python3 tests/exact_verdicts.py $D
for x in ops late_ops; do python3 tests/$x.py --cards 2 --dir $D --verifier verifier/target/release/verifier; done
python3 tests/exact_entries.py
paged '{"n1":[4,3],"n2":[4,2],"qh":[4,3]}' '{}'; paged '{"n1":[4,4],"n2":[4,4],"qh":[4,4]}' '{}'; paged '{"n1":[4,2],"n2":[4,3],"qh":[4,1]}' '{"off":["routed"]}'; paged '{"n1":[4,1],"n2":[4,1],"qh":[4,2]}' '{"off":["attention","shared","routed"]}'; test $(sort -u $D/class | wc -l) = 1
python3 tests/client.py
test -n "$KL" || unrun KL; python3 examples/toy.py $D/t; python3 check.py $D/t/example/{kit,ids,given} --requests $D/t/example/requests --toy --lean needed
test -n "$KL" || unrun KL; for x in "" "--once weights --link" "--once safeguard --whole" "--apart twin --whole" "--wrong true_slope:3" "--apart twin --wrong tail:2"; do python3 tests/rehearse.py $KL 2 safeguard:packed $x; done
leaned --fastest --packed --linked
leaned --bf16
python3 tests/labelled.py $D | says ok
leaned --hidden --packed --linked
alone test -n "$KL" || unrun KL; printf '%s\n' '{"text": "a"}' '{"text": "d", "limit": 99999}' > $D/texts; python3 run/all.py toy $D/s --version fastest --rooms all --linked --texts $D/texts || test $? = 2; python3 run/tests/offered.py $D/s/toy/plan $D/s/site $D/s/trial.*/client{,/got/clients/*} $D/offered
tests/steps.sh $D | says ok
tests/nameless.sh $D | says ok; python3 tests/host.py frames | says ok
test -n "$KL" || unrun KL; python3 tests/walked.py $KL | says ok
tests/listed_scores.sh $D | says ok
tests/block_steps.sh $D | says ok
tests/own_bf16.sh $D | says ok
alone tests/hidden_bf16.sh $D | says ok
alone env SOME=1 tests/hidden_bf16.sh $D | says ok
alone python3 run/all.py toy:nemotron $D --version hidden-bf16 --rooms all
python3 tests/guard_text.py
python3 tests/judge.py
python3 tests/takes.py frames | says ok
python3 tests/unnamed.py $D | says ok
alone python3 tests/class_kit.py
python3 tests/class_rooms.py $D | says ok
alone python3 run/all.py toy $D --version hidden --packed
alone python3 run/all.py toy $D --version bf16 --rooms all --classifier 10
alone python3 run/tests/again.py $D hidden | says ok
alone python3 run/tests/again.py $D fastest | says ok
alone python3 run/tests/same_copy.py $D fastest --linked | says ok
alone python3 run/all.py toy $D/j --version fastest --judges 16; alone python3 run/all.py toy $D/s --version fastest --judge $D/j/site
python3 tests/row.py toys $D; for x in $D/*/proof.jsonl $D/class/?/{proof,ranges}.jsonl; do python3 -m plan.unwritten $x; done; for x in exact chats whole bare; do python3 tests/row.py cpu $D $x; python3 tests/row.py judged $D cpu $x; done; python3 -m functions.ints.outcomes $D/chats/made/settings.json $D/chats/proof.jsonl; python3 tests/masks.py $D/{ten,exact}/{proof,ranges,0/guard,0/link}.jsonl; for x in exact chats; do python3 tests/masks.py $D/$x/proof.jsonl; done; ONLY='blanked|taken|neither' python3 tests/masks.py $D/class/1/proof.jsonl
REACH=68 python3 tests/toy.py --large --layers 1; ONLY='two sums' python3 tests/masks.py out/toy-large/program
python3 tests/kits.py $D; python3 run/tests/check.py $D $D/home
python3 tests/fixes.py thin
python3 tests/pins.py
python3 tests/pins.py mixed
python3 tests/strict.py
python3 tests/strict.py mixed
for x in some gated public; do python3 tests/hybrid_kinds.py mixed $x; done
python3 tests/hybrid_entries.py; python3 tests/scan_words.py; python3 tests/hybrid_float.py
MORE=marks=1 bash tests/whole.sh $D; ONLY='tenants|switches|vacanc|bare' python3 tests/masks.py $D/AGAG/{program,once}
python3 tests/wide.py prove
python3 tests/menu.py rooms uneven
python3 tests/menu.py rooms narrow '{"once": false, "layers": 2, "columns": 512, "engine": {"ring": 16}}'
alone python3 tests/class_rooms.py $D 2 '{"frame": "rooms", "rooms": [["to1K", 36, 1024], ["to4K", 6, 4096], ["to8K", 2, 8192]]}' | says ok
python3 tests/class_lengths.py $D thick | says ok
alone python3 tests/class_lengths.py $D thin llama | says ok
DEALT=1 LONG=0 CELLS=1 python3 tests/menu.py rooms narrow '{"once": false, "layers": 2, "packed": true, "folder": "'$D'"}'
python3 tests/pad.py
python3 tests/chats.py $D
python3 tests/behind.py $D; mkdir $D/a; APART=9 python3 tests/behind.py $D/a
python3 tests/behind.py $D exact
for f in super llama-5120 others-5376 $TEN; do python3 tests/forced.py $f; done
python3 tests/late.py; judged out/late2/{program,out/batch.proof,out/keep}
python3 tests/menu.py unique "{\"folder\": \"$D\"}"
python3 tests/wide.py unique
python3 tests/super.py unique $D whole=1
python3 tests/exact_codes.py
python3 tests/guard_settings.py $D 2 spelled thin; python3 tests/masks.py $D/guard
python3 tests/once.py
python3 tests/first.py 2
python3 tests/ints_convert.py; python3 tests/menu_score.py | says ok
python3 tests/held.py $D | says ok; python3 run/tests/guard.py $D/guard --packed
python3 tests/drawn.py $D | says ok
python3 tests/look.py $D | says ok; python3 tests/broad_families.py
python3 tests/gained.py check; python3 tests/cut_rules.py; LONG=0 CELLS=1 python3 tests/cut_rules.py
python3 tests/exact_float64.py
run/tests/judge.sh $D | says ok
[ -d tests/long ] || unrun tests/long; run/tests/rooms.sh $D ten | says passed; python3 run/tests/turns.py $D
alone run/tests/one_door.sh $D | says passed
python3 tests/toy.py
python3 tests/hybrid_shapes.py $D narrow loud growing | says ok
python3 tests/super.py rules $D; python3 tests/super.py alone $D packed=1
sh tests/serve.sh
python3 tests/mended.py | tail -1 | grep passed
sh tests/tape.sh $D --cards 2 | grep -c ^YES | grep 2
./build.sh test
make -s -C cpu CHECKED=$D/prove $D/prove; python3 tests/ops.py noise coins fold index commit woven padding fetch binary seals held along alike upper --cards 2 --dir $D --prover $D/prove
make -s -C cpu CHECKED=$D/prove $D/prove; python3 tests/hostile.py $D/toys $D/prove | says ok
alone python3 tests/common.py $D | says ok
alone python3 tests/short_rooms.py $D ten | says ok
alone python3 tests/short_rooms.py $D exact packed | says ok
alone run/tests/hidden.sh $D | says passed
alone run/tests/hidden_far.sh $D | says ok
alone python3 tests/class_far.py $D | says ok
export JOIN='{"parts": 2, "own": 4}'; FAR=4 TINY=1 python3 tests/far_first.py; FAR=2 python3 tests/far_first_super.py; FAR=2 python3 tests/far_score.py | says ok
alone python3 run/tests/again.py $D hidden --rooms all | says ok
alone paired --packed
alone paired --classifier 10
alone paired --rooms all --packed --linked
alone tests/long/paired.sh $D --linked | says passed
python3 tests/narrow/cases.py | says ok
FAR=2 FEW=1 python3 tests/narrowed.py rooms tests/narrow/far.model llama short "{\"positions\": 128, \"layers\": 2, \"folder\": \"$D\"}"
python3 tests/narrowed.py rooms tests/narrow/cut.model narrow uneven "{\"layers\": 4, \"folder\": \"$D/cut\"}"
python3 tests/narrowed.py rooms tests/narrow/tiny.model narrow uneven short "{\"folder\": \"$D\"}"; python3 tests/narrowed.py outside $D/narrow | says ok
FEW=1 python3 tests/narrowed.py rooms tests/narrow/general.model plainer "{\"folder\": \"$D\"}"; python3 tests/narrowed.py outside $D/plainer | says ok
for x in fuller uneven broader; do FEW=1 python3 tests/narrowed.py rooms public $x "{\"folder\": \"$D\"}"; done
alone tests/narrow_steps.sh $D | says ok
python3 tests/opened.py $D | says ok
python3 tests/shut.py $D | says ok
