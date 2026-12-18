#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
# tests/long/paired.sh D [short] [--linked] [--cards]: toy sites of long and short bf16, from one text with two variants, the second beside the first. They have the same commitments.
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../../own.py" --test "$0" "$@"
set -eu
cd "$(dirname "$0")/../.."
D=$(python3 own.py --scratch "${1:?}"); shift; order="long short"; beside= links= first=weights
[ "${1:-}" != short ] || { order="short long"; shift; }
[ "${1:-}" != --linked ] || { first=root; links='s/renewals]/renewals, roots] linked = 9000/'; shift; }
export XDG_CACHE_HOME=$D/cache XDG_STATE_HOME=$D/state
python3 run/tests/rooms.py $D/toy far
echo Hello > $D/texts
sed 's/262144/2048/; s/8192/64/g; s/8191/63/; s/131072/1024/; s/6144/128/; s/<= 48/<= 4/; s/<= 16/<= 2/; s/9216/128/; s/152/4/; s/18432/256/
    /global = /,/body = /d; s/layers = .*/layers = [[local, mlp | moe]]/' examples/bf16.model > $D/model
for x in $order; do
    [ $x = long ] && own="maverick 1k 128 ,lengths,program" || own="short s1 63"
    read model room length more <<< $own
    sed "s/[.]short/.$x/; s/= 23, expect = 3775/= 22, expect = 0/" examples/bf16.constraints > $D/$x.rules
    sed "s/Key(.*)/Key(name = \"$room\", length = $length, slots = 2)/; s/, lengths/$more/; $links" examples/toy.par > $D/$x.par
    ./fp index $D/model $D/$x.rules $D/$x.par $D/$x.keys --toy --prover
    python3 -c "import own; (own.begun(own.Path('$D/$x')) / 'toy').mkdir()"
    ln -s $D/toy/$model $D/$x/toy/maverick; ln -s $D/toy/{rooms.json,guard} $D/$x/toy
    python3 run/all.py toy $D/$x --version long --prover-key $D/$x.keys/prover --mark $D/mark --texts $D/texts $beside "$@" > $D/$x.said || test $? = 2 -o $? = 6
    grep "^line 1: yes" $D/$x.said; grep "^spec .*, variant $([ $x = long ] && echo 2 || echo 1) of" $D/$x.said
    [ -z "${KL:-}" -o ! -x proved/out/lower ] || ! grep "^NOT ALL" $D/$x.said || exit 4
    beside="--beside $D/$x/site"
done
name() { python3 -c "import json; print(json.load(open('$D/$1/site/public/ids.json'))['$2'])"; }
test $(name long $first) = $(name short $first) -a $(name long safeguard) = $(name short safeguard)
for x in long short; do  # The key names its variant.
    ./fp check $D/model $D/$x.rules $D/$x.par --key $D/$x/site/private/kit --unkept
    cp -r $D/$x/trial.*/client $D/$x.home; python3 own.py $D/$x.home > /dev/null
    sed -i 'y/12/21/' $D/$x.home/kit/prove; sed -i -E 's/"kit": "[0-9a-f]+", //' $D/$x.home/pins
    python3 check.py $D/$x.home --once --toy | tail -n 1 | grep "^NO VERDICT.* other texts"
done
if ! grep -q '^SERVED = .*far' run/step.py; then  # ./fp run takes the service's writer.
    s=$D/long/site; text="$s/text $D/pins"; printf 'Hello\nAgain\n' > $D/two
    python3 - $s > $D/pins <<'END'
import json, sys
from pathlib import Path
from run.ask import text_sum
from run.rooms import kit_sum
site = Path(sys.argv[1])
print(json.dumps(json.loads((site / "public/ids.json").read_text()) | {"vk": kit_sum(site / "private/kit"), "text": text_sum(site / "text")}))
END
    ./fp request ask $text $D/two $D/asked --limit 3 --hands $(./fp hands $s 2)
    ./fp run $s $D/asked $D/replies
    ./fp request take $text $D/asked $D/replies $D/requests || test $? = 3  # A toy often draws control tokens.
    ./fp request ask $text $D/texts $D/asked1 --limit 3
    cat $D/asked1 $D/asked1 > $D/twice
    ./fp run $s $D/twice $D/none 2>&1 | grep "one seed"
    ./fp run $s $D/asked1 $D/replies1
    ./fp request take $text $D/asked1 $D/replies1 $D/requests1
    ./fp prove $s $D/replies1 $D/proved --mark $D/mark
    ./fp verify $s/private/kit $D/pins $D/proved/verifier --requests $D/requests1 --text $s/text --toy | grep "^line 1: yes"
fi
echo passed
