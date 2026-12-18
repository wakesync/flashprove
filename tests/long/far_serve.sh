#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The service counts a room's two programs apart, and deals its batches.
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../../own.py" --test "$0" "$@"
set -e
cd "$(dirname "$0")/../.."
mkdir -p out
dir=$(mktemp -d out/halves.XXXX)
export XDG_STATE_HOME=$PWD/$dir/state
python3 tests/long/far.py $dir layers=2 slots=4 "$@" > /dev/null
mkdir -p $dir/private/kit; cp "$dir/program" "$dir/private/kit/a.proof.thin"; (cat $dir/program; echo) > $dir/private/kit/a.total.thin
PYTHONPATH=. python3 - $dir <<'END'
import sys
from pathlib import Path
from run import fill, hall, keeps, rooms
room = rooms.Room("a", Path(sys.argv[1]))
room.filler = room.shape.filler
assert keeps.opens(room.verifier("proof")[1])[0] != keeps.opens(room.verifier("total")[1])[0]
site, room.places = object.__new__(hall.Hall), fill.layout(room.shape, room.filler)
site.rooms, site.counts, site.alone = [room], {room: 2}, None
assert [sum(len(batches) for _, batches in site.deal([], True, 0, ["a"] * n)[0]) for n in range(4)] == [2, 1, 0, 0]
END
echo passed
