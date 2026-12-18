#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The steps by ./fp on toys whose constraints have score and piece alone, or no question: block_steps.sh DIR [scored|unasked]
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../own.py" --test "$0" "$@"
set -eo pipefail
cd "$(dirname "$0")/.."
d=$(python3 own.py --scratch "${1:?}") kept=${KL:+--kept}
ends() { local code=0; "${@:2}" || code=$?; test $code = $1; }
./fp toy $d/toy
mkdir -m 700 $d/none
echo Hello > $d/text
for x in ${2:-scored unasked}; do
    spec=$d/$x.constraints s=$d/$x.site gone=unclear
    [ $x = unasked ] || gone="$gone|probe_0|saturated|pattern_\w+"
    sed -E "/^  ($gone) = /d; s/\b($gone), *//g; s/after_question/last_token/" examples/toy-served.constraints > $spec
    ./fp index examples/toy.model $spec examples/toy-served.par $s.keys --toy --settings $d/toy/work $kept
    ./fp commit $s.keys $d/toy/maverick $s --safeguards $d/none --mark $d/mark | tail -n 1 > $s.pins
    own="$s.keys/verifier $s.pins" text="$s/text $s.pins"
    ./fp verify-commitment $own $s/public --toy $kept
    for try in 1 2 3 4; do  # One reply in 100 is cut at a control token, and doesn't pass as exact.
        ./fp request ask $text $d/text $s.asked$try --limit 3 --hands $(./fp hands $s 1)
        ./fp run $s $s.asked$try $s.replies$try
        ! grep -Eq '"reply": \[([0-9]+, ){2}' $s.replies$try || break
    done
    ./fp request take $text $s.asked$try $s.replies$try $s.requests
    ./fp prove $s $s.replies$try $s.proved --committed $s.all
    given="$s.proved/verifier --requests $s.requests --text $s/text --toy $kept"
    ./fp verify $own $given --exact
    ends 6 ./fp verify $own $s.proved/verifier --committed $s.all/* --toy $kept
    sed -i -E 's/"bits": ([0-9]+)/"bits": 1\1/' $s.proved/verifier/receipts
    ends 1 ./fp verify $own $given
done
echo ok
