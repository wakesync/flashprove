#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# A spec without listed keys goes from its texts to a verdict, at full security on made-up weights: unseen.sh DIR MODEL [keys]
# Constraints and parameters lie beside MODEL, as for tests/unseen/hybrid.model. It takes Lean's programs (KL) and eight GPUs, but with keys, which ends ahead of them.
# TURN goes in front of each command that needs the GPUs. The same call goes on behind the last step that ended.
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../own.py" --test "$0" "$@"
set -eo pipefail
cd "$(dirname "$0")/.."
d=$(python3 own.py --scratch "${1:?}") s=${2%.model} turn=(${TURN:+--turn "$TURN"})
ends() { local code=0; "${@:2}" || code=$?; test $code = $1; }
spec="$s.model $s.constraints $s.par"
./fp check $spec $UNKEPT
test -e $d/drawn || ./fp draw $spec $d/drawn
./fp index $spec $d/keys --prover $UNKEPT
[ "$3" != keys ] || exit 0
printf '#!/bin/sh\nexec %s %s/build/prove "$@"\n' "$TURN" $PWD > $d/prove && chmod +x $d/prove
PROVER=$d/prove ./fp index $spec $d/keys --cards $UNKEPT
commit() { ./fp commit "$@" --drawn --mark $d/mark "${turn[@]}" $UNKEPT; }
printf 'Hello\nWhat is a proof?\n' > $d/text
if [ -d $d/keys/judge ]; then
    test -e $d/other.drawn || ./fp draw $d/keys/judge/{model,constraints,par} $d/other.drawn --seed 1
    cp $d/drawn/tokenizer.json $d/other.drawn
    commit $d/keys/judge $d/other.drawn $d/judge
    more="--judge $d/judge"
fi
commit $d/keys $d/drawn $d/site $more | tee $d/said
tail -n 1 $d/said > $d/pins
own="$d/keys/verifier $d/pins" text="$d/site/text $d/pins" lean=${UNKEPT:---lean needed}
[ -d $d/judge ] || ./fp verify-commitment $own $d/site/public $lean
[ ! -d $d/judge ] || { TURN_COMMAND=$TURN TOY=$lean run/tests/road.sh $d/site $d/road 2 --exact; echo ok; exit; }
test -e $d/asked || ./fp request ask $text $d/text $d/asked --limit 40
test -e $d/replies || ./fp run $d/site $d/asked $d/replies "${turn[@]}"
test -e $d/requests || ./fp request take $text $d/asked $d/replies $d/requests
test -e $d/proved/verifier || $TURN ./fp prove $d/site $d/replies $d/proved
./fp verify $own $d/proved/verifier --requests $d/requests --text $d/site/text --exact $lean
p=$d/site/private; ./fp eval $spec $p/weights $d/replies --ranges $([ ! -e $p/programs/1 ] || echo --words $p/programs/1/ranges.jsonl) > $d/computed
python3 tests/reference_road.py told $d/proved/verifier/receipts $d/computed
sed -E '1s/"reply": \[[0-9]+/"reply": [99/' $d/requests > $d/other
XDG_STATE_HOME=$d/lies ends 1 ./fp verify $own $d/proved/verifier --requests $d/other --text $d/site/text --exact $lean
echo ok
