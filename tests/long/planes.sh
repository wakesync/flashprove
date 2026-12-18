#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Long integer requests on the CPU, with made-up weights: sh tests/long/planes.sh [DIR [all]]. 20 minutes on 12 cores and 20 GB; with all about an hour more, and 25 GB.
# It needs cpu/prove and both verifiers, and stops at the first part that fails.
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../../own.py" --test "$0" "$@"
set -e
export PROVE_REPLACES=1
dir=$(python3 "$(dirname "$0")/../../own.py" --scratch "${1:?}")
cd "$(dirname "$0")/../.."
export PYTHONPATH=.:tests:tests/long

python3 tests/long/two_rooms.py $dir/rooms plans

refused() {  # The planner says why, and writes nothing.
    words=$1; shift
    python3 -m functions.ints.small "$@" --cards 2 --toy 2>&1 | grep "$words"
    [ ! -e $dir/refused ]
}
W=$dir/rooms/weights; mkdir -p $dir/plain
python3 -c "import json, sys; s = json.load(sys.stdin); del s['chunk'], s['warmth']; print(json.dumps(s))" < $W/settings.json > $dir/plain/settings.json
refused "word joined" $dir/plain $dir/refused --spread --positions 384
refused "at most 384" $W $dir/longer --positions 768
refused "a slot holds" $W $dir/refused --spread --positions 512
refused "only past a chunk" $W $dir/refused --spread --positions 192
refused "at most 64$" $W $dir/refused --spread --positions 384 --slots 65
refused "share slots" $W $dir/refused --spread --positions 384 --packed
refused "serve requests of under" $W $dir/refused --spread --positions 3072

# Setup, and both verifiers on honest proofs and the wrong room.
python3 tests/long/two_rooms.py $dir/rooms proofs
[ "$2" = all ] || exit 0

# The same through a kit and check.py.
python3 tests/long/two_rooms.py $dir/rooms

# The model keeps all rules, and each table has one setting.
python3 tests/long/whole.py check
python3 tests/long/whole.py forced

# The whole road under the thin verifier.
python3 tests/long/long_row.py toys $dir whole
python3 tests/long/long_row.py cpu $dir whole; python3 tests/long/long_row.py judged $dir cpu whole
