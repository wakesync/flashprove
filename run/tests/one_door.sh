#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# A short and a long toy site behind one door, on the CPU prover: one_door.sh DIR [all.py's options, such as --linked]. It takes 20 GB.
[ -n "${JOB_FOLDER:-}" ] || python3 "$(dirname "$0")/../../start.py" build client verifier cpu || exit
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../../own.py" --test "$0" "$@"
set -e
cd "$(dirname "$0")/../.."
d=${1:?} t=$(mkdir -p out && mktemp -d $PWD/out/door.XXXX)
shift
long=$(head -c 700 /dev/zero | tr '\0' x)
printf '%s\n' a $long '{"text": "c", "limit": 99999}' > $t/texts
python3 run/all.py toy $d --spec fastest --length-keys all --longer 256K --mark $d.mark --texts $t/texts "$@" > $t/said
test "$(sed -n 's/^line .: yes, .*; length key \(..\); bits: .*$/\1/p' $t/said | xargs)" = "s1 s2 1k"
tail -n 1 $t/said | grep '^PASSED \[site 1: PASSED .*; site 2: PASSED '

set -- $(grep '^Clients pin' $t/said | cut -d' ' -f3-)
sites="$d/site $t/1 $d/longer $t/2"
for x in ann bob; do python3 run/door.py $sites --add client $x $t/$x.token; done
./fp door $sites --port 0 > $t/url &
trap "kill $!" EXIT
while ! test -s $t/url; do sleep 1; done
both() { python3 run/both.py --drain $d/site $t/1 --halt -- $d/longer $t/2 --halt > /dev/null; }
call() { home=$1; shift; ./fp call $t/$home "$@"; }
ends() { words=$1; shift; call "$@" --toy | tail -n 1 | tee -a /dev/stderr | grep "^$words"; }
both  # lays the hands
call ann open $(cat $t/url) $t/ann.token $1 $2 $3 $4 --next $5 $6 $7 $8 --vouched me
ends 'NO VERDICT .*nothing is asked' ann check
ends PASSED ann check --once

# A short prompt at the long site's own address is refused.
call bob open $(cat $t/url)/2 $t/bob.token $5 $6 $7 $8
echo '{"text": "a", "limit": 900}' > $t/short
call bob ask $t/short
call ann ask $t/short --temperature 0
both
call bob check --toy | grep '^line 1: .*go to the site for shorter ones'
ends 'PASSED \[site 1: PASSED .*; site 2: NO VERDICT: nothing is asked' ann check

# One site's open lines hold the word back, and its no stays at both.
call ann ask $t/texts --temperature 0 --limit 8
python3 run/service.py $d/site $t/1 --drain --halt > /dev/null
ends 'PENDING \[site 1: PASSED .*; site 2: PENDING' ann check
both
ends 'PASSED \[site 1: PASSED .*; site 2: PASSED' ann check
rm $t/ann/2/checked/*
sed -i 's/"reply": \[[0-9]*/"reply": [33/' $t/ann/2/got/clients/*/replies
ends 'NO \[site 1: PASSED .*; site 2: NO' ann check --close
if call ann ask $t/short --temperature 0; then exit 1; fi
call ann/1 ask $t/short --temperature 0
ends 'NO \[site 1: NO' ann check
./fp verify $t/ann --toy | tail -n 1 | grep '^NO \[site 1: NO'
echo passed
