#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
# A toy whose spec lists the score 0 alone: listed_scores.sh DIR
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../own.py" --test "$0" "$@"
set -eo pipefail
cd "$(dirname "$0")/.."
d=$(python3 own.py --scratch "${1:?}")
ends() { local code=0; "${@:2}" || code=$?; test $code = $1; }
sed 's/\[0, [0-9a-z, ]*any]/[0]/; s/= 320/= 100/' examples/toy-served.constraints > $d/exact
./fp toy $d/toy
./fp index examples/toy.model $d/exact examples/toy-served.par $d/keys --toy --settings $d/toy/work
./fp commit $d/keys $d/toy/maverick $d/site --safeguards $d/toy/guard --mark $d/mark | tail -n 1 > $d/pins
own="$d/keys/verifier $d/pins" text="$d/site/text $d/pins"
printf 'Hello\nAgain\n' > $d/two
./fp request ask $text $d/two $d/asked --limit 3
./fp run $d/site $d/asked $d/replies
./fp request take $text $d/asked $d/replies $d/requests
./fp prove $d/site $d/replies $d/proved
./fp verify $own $d/proved/verifier --requests $d/requests --text $d/site/text --toy
for x in replies requests; do sed -E '2s/"reply": \[[0-9]+/"reply": [20/' $d/$x > $d/$x.other; done
ends 2 ./fp prove $d/site $d/replies.other $d/half --given | grep "Line 2 gets no receipt"
test $(wc -l < $d/half/verifier/receipts) = 1
XDG_STATE_HOME=$d/elsewhere ends 2 ./fp verify $own $d/half/verifier --requests $d/requests.other --text $d/site/text --toy | grep "is withheld"
sed 's/"temperature": 0/"temperature": 101/' $d/replies > $d/hot
ends 3 ./fp prove $d/site $d/hot $d/none --given
ends 3 ./fp prove $d/site $d/replies $d/none --committed $d/all
{ ./fp serve $d/site $d/spool 2>&1 || :; } | grep "keys that list all scores"
echo ok
