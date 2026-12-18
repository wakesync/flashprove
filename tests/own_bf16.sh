#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
# Own specs in bf16 get keys, with another public base and with private tables: own_bf16.sh DIR. With KL, Lean's tool for toys keeps the keys.
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../own.py" --test "$0" "$@"
set -eo pipefail
cd "$(dirname "$0")/.."
d=$(python3 own.py --scratch "${1:?}") kept=${KL:+--kept}
small='s/262144/2048/; s/= 8192$/= 128/; s/6144/128/; s/<= 48/<= 4/; s/<= 16/<= 2/; s/9216/128/; s/152/4/; s/51/2/; s/18432/256/'
sed "$small; s/theta = 500000/theta = 10000/; /late = /d; s/ | late//" examples/bf16-alone.model > $d/public.model
sed "$small; s/^model [^ ]*/model Bf16/" examples/bf16-private.model > $d/private.model
sed 's/= 23, expect = 3775/= 20, expect = 0/' examples/bf16-alone.constraints > $d/rules
sed 's/lengths, //' examples/toy-served.par > $d/par
python3 run/toy.py make $d/toy --bf16 --unplanned
for x in public private; do ./fp index $d/$x.model $d/rules $d/par $d/$x --toy $kept; done
./fp commit $d/public $d/toy/maverick $d/refused --safeguards $d/toy/guard --mark $d/mark && exit 1
sed -i 's/"rope_theta": [0-9.]*/"rope_theta": 10000/' $d/toy/maverick/config.json
./fp commit $d/public $d/toy/maverick $d/site --safeguards $d/toy/guard --mark $d/mark
./fp verify-commitment $d/site/private/kit $d/site/public/ids.json $d/site/public --toy
./fp draw $d/public.model $d/rules $d/par $d/drawn; ./fp commit $d/public $d/drawn $d/bare --drawn --bare --mark $d/mark
echo ok
