#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# tests/long/kits.sh DIR [planes] [bf16]: toys of long requests (spec/LONG.md) from plan to kit and check.py on the CPU prover, with the audit,
# both verifiers and changed bytes. It needs cpu/prove, verifier and thin, 20 GB and 40 minutes. A second call goes on where planes stopped.
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../../own.py" --test "$0" "$@"
set -eu
export PROVE_REPLACES=1
D=$(python3 "$(dirname "$0")/../../own.py" --scratch "${1:?}"); shift
cd "$(dirname "$0")/../.."
export JOB_FOLDER=$D PYTHONPATH=.:tests:tests/long XDG_CACHE_HOME=$D/cache XDG_STATE_HOME=$D/state
changed() { python3 -c "import sys; x = bytearray(open(sys.argv[1], 'rb').read()); x[int(sys.argv[3]) % len(x)] ^= 1; open(sys.argv[2], 'wb').write(x)" "$@"; }

refused() {  # kit, ids, folder, requests: one byte of the proof, of an opening and of a request
    for file in proof:100000 receipts:-9; do
        copy=$(mktemp -d $D/changed.XXXX); cp -rL "$3/." "$copy"
        changed $3/${file%:*} $copy/${file%:*} ${file#*:}
        python3 check.py $1 $2 $copy --requests $4 --toy | tail -1 | grep "^NO:"
    done
    sed -E 's/"temperature": ?[0-9]+/"temperature": 7/' $4 > "$D/other"
    python3 check.py $1 $2 $3 --requests "$D/other" --toy | tail -1 | grep "^NO:"
}

planes() {
    python3 examples/toy.py $D/planes --long > $D/planes.log
    local x=$D/planes/example home=$D/planes/plan/0
    python3 -m plan.audit $D/planes/plan/proof.jsonl | grep passed
    verifier/target/release/verifier --toy $D/planes/plan/proof.jsonl $x/given/proof --keep $home/cpu --seal $x/kit/proof.seal --receipts $x/given/receipts --openings $home/openings.cpu | tail -1 | grep "^YES"
    python3 check.py $x/kit $x/ids $x/given --requests $x/requests --toy | tail -1 | grep "^PASSED"
    [ ! -e client/road.wasm ] || node tests/page.mjs $x/kit $x/ids $x/given --requests $x/requests --toy | tail -1 | grep "^PASSED"
    refused $x/kit $x/ids $x/given $x/requests
}

bf16() {
    x=$(mktemp -d $D/bf16.XXXX)
    tests/long/far_kit.sh $x
    rm "$x/proof/total"  # far_kit.sh ends with the wrong program's name there.
    refused $x/kit $x/ids $x/proof $x/batches/0
}

# tests/long/far_verdicts.py has the edges of bf16, and takes a quarter of an hour.
for part in ${@:-planes bf16}; do echo "$part:"; $part; done
echo passed
