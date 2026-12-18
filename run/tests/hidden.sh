#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# A toy class in two rooms on the CPU prover, from setup to verdicts, and a further site with another plan under the same commitments: hidden.sh DIR
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../../own.py" --test "$0" "$@"
set -e
cd "$(dirname "$0")/../.."
d=$(python3 own.py --scratch "${1:?}")
printf '%s\n' '{"text": "a"}' '{"text": "d", "limit": 99999}' > $d/texts
python3 run/all.py toy $d/a --version hidden --rooms all --mark $d/mark --texts $d/texts > $d/said || test $? = 2
test "$(sed -n 's/^line .: yes, .*; length key \(..\); bits: .*$/\1/p' $d/said | xargs)" = "1k 2k"

# A maker who has no model gets the same kit, and the public folder has no settings.
test -e $d/kit || python3 run/kit.py make $d/a/toy/plan $d/a/site/public $d/kit > /dev/null
diff -r $d/kit $d/a/site/private/kit
test -z "$(find $d/a/site/public -name 'settings.json' -o -name 'model.json' -o -name '*.words')"

# One room with other slots
sed 's/"rooms": [^a-z]*1k.*128]]/"rooms": [["1k", 8, 64]]/' $d/a/toy/plan/record/record.json > $d/record
test -e $d/plan/record || python3 kit.py plan $d/record $d/plan --toy ${KL:+--lean $KL} > /dev/null
python3 run/setup.py $d/a/toy/maverick $d/plan $d/b --guard $d/a/toy/guard --beside $d/a/site --mark $d/mark
cmp $d/a/site/public/ids.json $d/b/public/ids.json
head -c 99999 /dev/zero > $d/b/private/keep/served  # So it takes a new copy, with links.
sh run/tests/road.sh $d/b $d/road.$$ 2
