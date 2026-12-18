#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
# A toy class with requests of two and four chunks on the CPU prover, from setup to verdicts, and the same keys from its spec: hidden_far.sh DIR
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../../own.py" --test "$0" "$@"
set -e
cd "$(dirname "$0")/../.."
d=$(python3 own.py --scratch "${1:?}")
printf '{"text": "a"}\n{"text": "%0300d"}\n' 0 > $d/texts
python3 run/all.py toy $d/a --spec hidden --length-keys 128K --mark $d/mark --texts $d/texts > $d/said || test $? = 2
test "$(sed -n 's/^line .: yes, .*; length key \(..\); bits: .*$/\1/p' $d/said | xargs)" = "4k 8k"
python3 run/kit.py make $d/a/toy/plan $d/a/site/public $d/kit > /dev/null
diff -r $d/kit $d/a/site/private/kit
echo ok
