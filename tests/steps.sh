#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
# The seven steps by ./fp on a toy: steps.sh DIR. With KL, Lean's tool for toys keeps the keys.
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../own.py" --test "$0" "$@"
set -eo pipefail
cd "$(dirname "$0")/.."
d=$(python3 own.py --scratch "${1:?}") spec="examples/toy.model examples/toy-served.constraints examples/toy-served.par" kept=${KL:+--kept}
ends() { local code=0; "${@:2}" || code=$?; test $code = $1; }
./fp check $spec
./fp toy $d/toy
ends 3 env KL=$d/none ./fp index $spec $d/unkept --toy --settings $d/toy/work --kept
test ! -e $d/unkept/prover
./fp index $spec $d/keys --toy --settings $d/toy/work $kept
echo Hello > $d/text; touch $d/log
model=examples/toy.model
./fp run $spec $d/toy/maverick $d/text --limit 3 --safeguards $d/toy/guard --settings $d/toy/work --work $d/alone.run --keys $d/keys > $d/ran
ends 3 ./fp commit $model examples/toy.constraints $d/toy/maverick $d/site
cp -a $d/keys/prover $d/torn; echo >> $(ls $d/torn/record/$(printf '?%.0s' {1..64}))
{ python3 run/setup.py $d/toy/maverick $d/torn $d/none --ahead 2>&1 || :; } | grep "another digest"
./fp commit $model $spec $d/toy/maverick $d/site --keys $d/keys --safeguards $d/toy/guard --mark $d/mark --log $d/log > $d/said
tail -n 1 $d/said > $d/pins
diff -r $d/keys/verifier $d/site/private/kit
mv $d/keys/verifier $d/alone; mv $d/keys/verifier.txz $d/alone.txz
./fp index $spec $d/keys --toy --from $d/site/public $kept
diff -r $d/keys/verifier $d/alone
sed -E 's/202048/1248/; s/5120/640/; s/200000/5/; s/40, kv_heads = 8/4, kv_heads = 2/; s/, mask = [^)]*.//; s/none,/none)/; /floor/d; s/8192/256/; s/16384/512/; s/= 128, top/= 16, top/; s/layers = .*/layers = 2 * [[local, mlp], [global, moe]]/' examples/maverick.model > $d/member
sed 's/(heads = 4/(heads = 8/' $d/member > $d/wider; sed 's/1e-5/1e-6/' $d/member > $d/another
ends 1 ./fp commit $d/keys $d/toy/maverick $d/no --member $d/wider --bare --safeguards $d/toy/guard --mark $d/mark
./fp commit $d/keys $d/toy/maverick $d/bare.site --member $d/member --bare --safeguards $d/toy/guard --mark $d/mark
ends 3 ./fp commit $d/keys $d/toy/maverick $d/bare.site --member $d/another --bare --safeguards $d/toy/guard --mark $d/mark
./fp check --key $d/keys/verifier $spec
own="$d/keys/verifier $d/pins" text="$d/site/text $d/pins"
./fp verify-commitment $own $d/site/public --toy $kept
sed -E 's/("safeguards?": ")[0-9a-f]{8}/\100000000/' $d/pins > $d/false
ends 1 ./fp verify-commitment $d/keys/verifier $d/false $d/site/public --toy $kept
sed -E 's/"safeguards?": "[0-9a-f]+", //' $d/pins > $d/short
ends 3 ./fp verify-commitment $d/keys/verifier $d/short $d/site/public --toy
./fp request ask $text $d/text $d/asked --limit 3
./fp run $d/site $d/asked $d/replies | tail -n +2 | diff - <(grep '^bits' $d/ran)
./fp request take $text $d/asked $d/replies $d/requests
sed 's/"reply": \[0/"reply": [1/' $d/requests > $d/other
ends 3 ./fp prove $d/site $d/other $d/proved
ends 3 ./fp prove $d/site $d/replies $d/proved --committed $d/site/public/all
./fp prove $d/site $d/replies $d/proved --committed $d/all
./fp verify $own $d/proved/verifier --requests $d/requests --text $d/site/text --toy --exact $kept | tee $d/heard
grep -F "; bits: $(sed -n 's/^bits of request 1: //p' $d/ran)" $d/heard
[ ! -e client/road.wasm ] || node tests/page.mjs $own $d/proved/verifier --requests $d/requests --text $d/site/text --toy --exact
ends 3 ./fp verify $d/keys/verifier $d/short $d/proved/verifier --requests $d/requests --text $d/site/text --toy --exact
cp -r $d/proved/verifier $d/lied; sed -i -E 's/"bits": ([0-9]+)/"bits": 1\1/' $d/lied/receipts
XDG_STATE_HOME=$d/lies ends 1 ./fp verify $own $d/lied --requests $d/requests --text $d/site/text --toy --exact
python3 -m functions.ends.revealed $d/proved/verifier/receipts > $d/committed
ends 2 ./fp verify $own $d/proved/verifier --committed $d/committed --toy $kept
ends 6 ./fp verify $own $d/proved/verifier --committed $d/all/* --toy $kept
echo '{"prompt": [5, 13, 45, 74, 81, 81, 84, 7, 14], "reply": [945, 819, 233], "seed": "'$(printf 'ab%.0s' {1..32})'", "temperature": 256, "limit": 3}' > $d/sampled
./fp prove $d/site $d/sampled $d/drawn --given
ends 2 ./fp verify $d/keys/verifier $d/site/public/ids.json $d/drawn/verifier --requests $d/sampled --toy  # exact, under a given seed
sed 's/abab/ABab/' $d/sampled > $d/capital; ends 3 ./fp prove $d/site $d/capital $d/none --given
printf 'Hello\nAgain\n' > $d/two
for try in 1 2 3 4; do  # One reply in 100 is cut at a control token, and doesn't pass as exact.
    sheet=$(./fp hands $d/site 2)
    ./fp request ask $text $d/two $d/asked2.$try --limit 3 --hands $sheet
    ends 3 ./fp request ask $text $d/text $d/asked3 --hands $sheet
    ./fp run $d/site $d/asked2.$try $d/replies2.$try --no-bits
    [ $(grep -Ec '"reply": \[([0-9]+, ){2}' $d/replies2.$try) != 2 ] || break
done
sed 's/"limit": 3/"limit": 2/' $d/asked2.$try > $d/asked4
ends 3 ./fp run $d/site $d/asked4 $d/replies4  # The shares are spent.
./fp prove $d/site $d/replies2.$try $d/proved2
drawn() { ./fp verify $own $d/proved2/verifier --requests $d/requests2 --text $d/site/text --toy --exact $kept; }
./fp request take $text $d/asked2.$try $d/replies2.$try $d/requests2
drawn
XDG_STATE_HOME=$d/elsewhere ends 2 ./fp verify $own $d/proved2/verifier --requests $d/requests2 --text $d/site/text --toy --lean off
sed '1s/"reply": \[/"reply": [20, /' $d/replies2.$try > $d/replies5
ends 3 ./fp request take $text $d/asked2.$try $d/replies5 $d/requests5
./fp request ask $text $d/text $d/asked6
drawn | grep "asks without a checked reply: $try,"
ends 1 ./fp verify $own $d/proved/verifier --requests $d/other --text $d/site/text --toy
ends 1 drawn
./fp run $spec $d/toy/maverick $d/text --limit 3 --safeguards $d/toy/guard --settings $d/toy/work | diff - $d/ran
XDG_STATE_HOME=$d/none ./fp run $spec $d/toy/maverick $d/text --limit 3 --safeguards $d/toy/guard --settings $d/toy/work --work $d/bare | diff - $d/ran
test $(grep -c . $d/log) = 3
touch $d/log2; ends 1 ./fp commit $d/keys $d/toy/maverick $d/site --safeguards $d/toy/guard --log $d/log2
for x in '' "$(cat $d/log; printf '%064d' 7)"; do echo "$x" > $d/log; ends 1 ./fp prove $d/site $d/replies $d/again; rm -r $d/site/private/HALTED $d/again; done
echo ok
