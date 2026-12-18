#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
# A toy of each kind under one linked key of hidden-bf16's form, from texts to verdicts and a fresh copy: hidden_bf16.sh DIR [--cards]. With KL, Lean's tool for toys keeps the keys. With SOME=1 layers offer some kinds alone.
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../own.py" --test "$0" "$@"
set -eo pipefail
cd "$(dirname "$0")/.."
d=$(python3 own.py --scratch "${1:?}") kept=${KL:+--kept}
export PYTHONPATH=.:tests
ends() { local code=0; "${@:2}" || code=$?; test $code = $1; }
small='s/heads = 128/heads = 4/; s/groups = 8/groups = 2/; s/1024/128/; s/2688/128/; s/5376/256/; s/= 512,/= 8,/; s/= 22/= 3/; s/8192/128/; s/16384/256/; s/experts (<?=) 128/experts \1 4/'
sed -E "$small; s/262144/2048/; s/5120/128/; /late =/d; s/ . late//; s/ heads <= 48/ heads <= 8/; s/_heads <= 8/_heads <= 2/; s/<= 48/<= 3/" examples/hidden-bf16.model > $d/model
[ -z "$SOME" ] || sed -Ei '/depth </d; s/ plain . mamba/ mamba/; s/layers = .*/two = [[mixer, mlp | many], [mixer, moe] | [mixer]] layers = two + [[plain, many]] | two/' $d/model
sed -E "$small; s/202048/1248/; s/5120/64/; s/40, kv_heads = 8/2, kv_heads = 1/; /global =/,/floor/d; s/layers = .*/layers = [[local, mlp], [local, moe]]/" examples/maverick.model > $d/maverick.model
sed -E "$small; s/131072/1248/; s/4096/128/; s/32, kv_heads = 2/2, kv_heads = 1/; s/layers = .*/layers = [m, e, m, a, e]/" examples/nemotron.model > $d/nemotron.model
sed 's/= 28, expect = 3775/= 20, expect = 0/; s/unclear, //; s/262143/2047/' examples/hidden-bf16.constraints > $d/rules  # Fillers must be clear, so the answer isn't revealed.
sed 's/lengths, renewals]/renewals, roots] linked = 9000/' examples/toy-served.par > $d/par
[ -e $d/toy ] || python3 run/toy.py make $d/toy --hidden-bf16 --unplanned --heads
[ -e $d/keys/verifier ] || ./fp index $d/model $d/rules $d/par $d/keys --toy $kept
[ -e $d/no ] || ends 1 ./fp commit $d/keys $d/toy/maverick $d/no --member $d/nemotron.model --bare --safeguards $d/toy/guard --mark $d/mark
printf 'Hello\nA password\n' > $d/text
for x in ${MODELS:-maverick nemotron}; do
    s=$d/$x.site w=$(mktemp -d $d/$x.XXXX); own="$d/keys/verifier $w/pins"
    ./fp fits $d/$x.model $d/model
    ./fp commit $d/keys $d/toy/$x $s --member $d/$x.model --safeguards $d/toy/guard --mark $d/mark $2 | tail -n 1 > $w/pins
    diff -r $d/keys/verifier $s/private/kit
    ./fp verify-commitment $own $s/public --toy  # Under a root Lean checks these with a batch.
    ./fp request ask $s/text $w/pins $d/text $w/asked --limit 3
    ./fp run $s $w/asked $w/replies
    ./fp request take $s/text $w/pins $w/asked $w/replies $w/requests
    ./fp prove $s $w/replies $w/proved --committed $w/all
    ./fp verify $own $w/proved/verifier --requests $w/requests --text $s/text --toy --exact $kept
    ./fp eval $d/keys/{model,constraints,par} $s/private/weights $w/replies > $w/computed
    python3 tests/reference_road.py told $w/proved/verifier/receipts $w/computed
    ends 6 ./fp verify $own $w/proved/verifier --committed $w/all/* --toy $kept
    sed -E 's/"prompt": \[2047/"prompt": [5/' $w/requests > $w/other
    XDG_STATE_HOME=$w/state ends 3 ./fp verify $own $w/proved/verifier --requests $w/other --text $s/text --toy
    head -c 99999 /dev/zero > $s/private/keep/served  # So it takes a new copy, with links.
    sh run/tests/road.sh $s $w/road 2 ${2:+--exact}
    test -e $s/private/keep.1
done
echo ok
