#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
# The steps by ./fp for a spec that narrows a toy class (spec/COMPILER.md): narrow_steps.sh DIR [tap]
# With tap the layers are written out, the probe reads layer 1 alone, and a probe that reads layer 0 too is refused.
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../own.py" --test "$0" "$@"
set -eo pipefail
cd "$(dirname "$0")/.."
d=$(python3 own.py --scratch "${1:?}")
export KL=$d/none  # Lean's programs read lines only in classes of real sizes.
ends() { local code=0; "${@:2}" || code=$?; test $code = $1; }
test -e $d/toy/maverick || TINY= MENU="tests/narrowed.py plain" python3 run/toy.py make $d/toy --hidden --unplanned
sed 's/, lengths//' examples/toy-served.par > $d/par
sed 's/Hidden/M/; s/3775/0/; s/262143/2047/' examples/hidden.constraints > $d/rules
write() {  # NAME SED
    sed "s/depth <= 3/depth <= 2/; s/<= 256/<= 512/; s/<= 384/<= 512/; s/hidden = 128/hidden = 256/; s/, e, .m, e/, e/; s/, e]] |/, e] |/; $2" tests/narrow/tiny.model > $d/$1.short
    python3 tests/narrowed.py text $d/$1.short $d/toy/work > $d/$1
}
if [ -n "$2" ]; then
    sed -i 's/at = private/at = layer[1].input/' $d/rules
    write spec "/private depth/d; s/depth . .\[attn/2 * [[attn/; s/ | ..m, a..$//"
    ./fp index $d/spec $d/rules $d/par $d/keys-spec --toy --host $d/toy/work
    width=$(python3 -c "import json; c = json.load(open('$d/toy/maverick/config.json')); print(c.get('text_config', c)['hidden_size'])")
    for x in 0 1; do
        cp -r $d/toy/guard $d/guard$x; echo "100000000000000000 1" > $d/guard$x/marks
        python3 -c "import numpy as np; np.full($width, $x, '<i2').tofile('$d/guard$x/WPr.0'); np.arange($width, dtype='<i2').tofile('$d/guard$x/WPr.1')"
    done
    { ./fp commit $d/keys-spec $d/toy/maverick $d/refused --safeguards $d/guard1 --mark $d/mark1 2>&1 || :; } | grep 'safeguard.proof: .*NO'
    mv $d/toy/guard $d/toy/unread; mv $d/guard0 $d/toy/guard
else
write spec ""
write narrower "s/private experts = 16 . 8//; s/experts = experts/experts = 8/"
for x in spec narrower; do ./fp index $d/$x $d/rules $d/par $d/keys-$x --toy --host $d/toy/work; done
./fp check $d/spec $d/rules $d/par --key $d/keys-spec/verifier
ends 1 ./fp check $d/narrower $d/par --key $d/keys-spec/verifier
./fp commit $d/keys-narrower $d/toy/maverick $d/refused --safeguards $d/toy/guard --mark $d/mark 2>&1 | { grep "no member of the spec" || exit 1; } || test ! -e $d/refused/public/ids.json
fi
./fp commit $d/keys-spec $d/toy/maverick $d/site --safeguards $d/toy/guard --mark $d/mark > $d/said
tail -n 1 $d/said > $d/pins
sed s/2047/2046/ $d/rules > $d/start; ./fp index $d/spec $d/start $d/par $d/keys-start --toy --host $d/toy/work --prover
{ ./fp commit $d/keys-start $d/toy/maverick $d/beside --safeguards $d/toy/guard --mark $d/mark --beside $d/site 2>&1 || :; } | grep "another start token"
own="$d/keys-spec/verifier $d/pins" text="$d/site/text $d/pins"
./fp verify-commitment $own $d/site/public --toy
echo Hello > $d/text
./fp request ask $text $d/text $d/asked --limit 3
./fp run $d/site $d/asked $d/replies
./fp request take $text $d/asked $d/replies $d/requests
./fp prove $d/site $d/replies $d/proved
./fp verify $own $d/proved/verifier --requests $d/requests --text $d/site/text --toy
echo ok
