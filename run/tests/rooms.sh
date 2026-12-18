#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# A toy site of two rooms on the CPU prover, from setup to verdicts, and a provider who seats a request in another room: rooms.sh DIR [ten|whole|far|spelled] [--published]
# If KL names Lean's programs, the plan has their schedules, and check.py asks them too (not with ten).
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../../own.py" --test "$0" "$@"
set -e
cd "$(dirname "$0")/../.."
case "$*" in *--published) known=--published; set -- "$1" "${2%--published}";; esac
test "$2" != ten || known="$known --seating length"
set -- "$1" "${2:-ten}"
d=${1:?} t=$(mkdir -p out && mktemp -d out/rooms.XXXX)
all() { python3 run/all.py toy${2:+:$2} $d --version long --mark $d.mark --texts $1 $known || test $? = 2; }  # A toy often draws control tokens, which cut its replies.
test -e $d/site/public/ids.json || { echo Hello > $t/texts && all $t/texts $2 > /dev/null; }
test -z "$KL" || python3 run/lean.py keep $d/site/private/plans > /dev/null
most=$(python3 -c "import json; print(json.load(open('$d/site/private/kit/facts'))['rooms']['1k'])")
printf '%s\n' '{"text": "a"}' $(head -c $most /dev/zero | tr '\0' x) '{"text": "c", "limit": '$most', "temperature": 1}' '{"text": "d", "limit": 99999, "temperature": 1}' > $t/texts
all $t/texts $2 > $t/said
test "$(sed -n 's/^line .: yes, .*; length key \(..\); bits: .*$/\1/p' $t/said | xargs)" = "1k 2k 2k 2k"

# A kit's maker gets the same pin from the public files.
home=$(ls -dt $d/trial.* | head -n 1)/client
test -e $d/kit || { python3 run/kit.py rooms $d/again $d/site/public $d/toy/rooms.json && python3 run/kit.py make $d/again $d/site/public $d/kit; } > /dev/null
diff -r $d/kit $home/kit

# Under the published key another site makes the same first ID.
test "${known#--pub}" = "$known" || python3 run/long/setup.py setup $d/toy/maverick $d/twin --rooms 1k,2k --table $d/toy/rooms.json --guard $d/toy/guard --mark $d.mark $known --ids |
  grep "^Commitments and verifier key.*: $(python3 -c "import json; print(json.load(open('$d/site/public/ids.json'))['weights'])") "

# With a higher limit on the client's record, the first request belongs in the second room. It's refused under either name, but for its own where the rooms have one function.
for room in 2k 1k; do
  cp -r "$home" "$t/$room" && python3 own.py $t/$room && rm "$t/$room"/checked/*
  sed -i '1s/"limit": [0-9]*/"limit": '$most/ $t/$room/asked/*
  for file in $t/$room/got/clients/*/batches/*/room; do printf $room > $file; done
  python3 check.py $t/$room $t/$room/got/clients/* --toy > $t/said || :
  grep "^line 1: $(test $room = 1k -a $2 != far -a $2 != whole && grep -q '"spans": 1,' $home/kit/1k.facts && echo yes || echo no), " $t/said
done
grep "^line 2: no, the batch isn't" $t/said  # It is too long for the first room.

# With a lower limit the second request's room is too large.
cp -r "$home" $t/low && python3 own.py $t/low && rm $t/low/checked/*
sed -i '2s/"prompt": \[\([0-9]*\), [0-9, ]*]/"prompt": [\1]/; 2s/"limit": [0-9]*/"limit": 99/' $t/low/asked/*
python3 check.py $t/low $t/low/got/clients/* --toy | grep "^line 2: no, the batch isn't"

# An earlier home's replies don't cover for a room. The findings are typed.
cp -r "$home" $t/moved && python3 own.py $t/moved && rm $t/moved/asked/* $t/moved/checked/* && mkdir $t/1
python3 - $home $t/moved $most <<'END'
import json, sys
from pathlib import Path
home, moved, high = Path(sys.argv[1]), Path(sys.argv[2]), {"limit": int(sys.argv[3])}
r = json.loads(next(max(home.glob("checked/*")).open()))
r |= {"reply": [3] * 99 + [7], "limit": 9, "ending": "finished", "cut": False, "score": [900, 0, 1]}
for k, rows in enumerate(([high | {"by": "earlier"}] * 900, [{}] * 900 + [high | {"score": [14000, 0, 1]}] * 40)):
    for name in f"asked/00000{k}.t.{k}", f"checked/{k}.000000":
        (moved / name).write_text("".join(json.dumps(r | {"prompt": [5, k, i]} | x) + "\n" for i, x in enumerate(rows)))
END
python3 check.py $t/moved $t/1 --toy --brief | grep "^length key 2k from this home: not passed"

# Requests in tokens take the room that the batch names.
python3 - $home $t <<'END'
import json, shutil, sys
from pathlib import Path
home, t = map(Path, sys.argv[1:])
[given], r = home.glob("got/clients/*"), json.loads(next(max(home.glob("checked/*")).open()))
x = json.loads(next((given / "replies").open()))["proofs"][0]
shutil.copytree(home / "keep", shutil.copytree(given / "batches" / x["batch"], t / "one") / "keep", dirs_exist_ok=True)
(t / "one/receipts").write_text(json.dumps(x) + "\n")
(t / "own").write_text(json.dumps({key: r[key] for key in ("prompt", "reply", "seed", "temperature", "limit")}) + "\n")
END
python3 check.py $home/kit $d/site/public/ids.json $t/one --requests $t/own --toy | grep "^line 1: yes, .*; length key 1k"
echo passed
