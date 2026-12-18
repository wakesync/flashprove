#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The road through the door on a toy's site: road.sh SITE OUT TEXTS [service.py's options]. TURN_COMMAND may name a command that waits for GPUs, and TOY other options of check.py than --toy.
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../../own.py" --test "$0" "$@"
set -e
cd "$(dirname "$0")/../.."
site=${1:?} out=$(python3 own.py --scratch "${2:?}") count=$3
shift 3
seq -f "Text %g" $count > $out/texts
pins=$(python3 -c "
import json, pathlib, record, run.ask
public = pathlib.Path('$site/public')
print(*run.ask.typed(json.load(open(public / 'ids.json'))), record.folder_sum(public / '../private/kit'), run.ask.text_sum(public / '../text'))")
python3 run/door.py $site $out/spool --add client client $out/client.token
python3 run/door.py $site $out/spool --port 0 > $out/url &
trap "kill $!" EXIT
while ! test -s $out/url; do sleep 1; done
cp "$(python3 run/seeds.py "$site" $count)" "$out/spool/hands"
python3 run/call.py $out/home open $(cat $out/url) $out/client.token $pins
python3 run/call.py $out/home ask $out/texts --limit 70
$TURN_COMMAND python3 run/service.py $site $out/spool --drain "$@"
python3 run/call.py $out/home fetch
python3 check.py $out/home $out/home/got/clients/* ${TOY---toy} > $out/said || test $? = 2
test $(grep -c ': yes, .*; bits: ' $out/said) = $count
for i in $(seq $count); do python3 run/call.py $out/home hand $(ls $out/home/sent):$i $out/handed && break; done
test ! -e $out/handed || python3 check.py $out/home/kit $out/home/pins $out/handed/given --requests $out/handed/requests --text $out/home/text ${TOY---toy} | grep '^line 1: yes, .*; bits: '
echo passed
