# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Arguments: a prover with at least one option, then CARDS,SIZE,TREES,LOG_RATE,T ... Without a command it makes the CPU prover's files, and with one it compares.
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../../own.py" --test "$0" "$@"
set -eo pipefail
export PROVE_REPLACES=1
prover=$1
shift
for x in "$@"; do
  IFS=, read cards size trees rate t <<< "$x"
  if [ -z "$prover" ]; then
    python3 tests/long/folded.py --cards $cards --size $size --trees $trees --log-rate $rate --t $t
  else
    (cd build/folded/$cards.$size && mkdir -p keep/master &&
      ${prover%% *} program other.proof ${prover#* } --test-keys --keep keep --requests requests --receipts receipts --trace other.trace &&
      python3 ../../../cpu/diff.py cpu.trace other.trace cpu.proof other.proof)
  fi
done
