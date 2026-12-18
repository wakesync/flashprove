# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# tests/whole.sh FOLDER [PROVER and options]: unlike models in one frame with all kinds (spec/MIXED.md) have one program, and their proofs pass. MORE has further settings.
set -e -o pipefail
D=$1; shift; mkdir -p $D
for blocks in '*G*G' 'MEM*E'; do (
  own=$D/${blocks//\*/A}
  python3 tests/hybrid.py $own 'kinds=["M*GE", "M*GE", "M*GE"]' idle=true tenants=true $MORE 'ends={"lines": 2048, "at_once": 1}' 'model={"blocks": "'$blocks'", "vocabulary": 300}' once | grep -i audit
  python3 tests/prove.py $own $own/out ${@:-cpu/prove --model functions/hybrid/model.py}
  verifier/target/release/verifier $own/once $own/out/weights.proof --keep $own/out/keep --toy | tail -n 1
  verifier/target/release/verifier $own/program $own/out/batch.proof --keep $own/out/keep --receipts $own/out/receipts --toy | tail -n 1
) & done
wait -n
wait -n
cmp $D/*/program && cmp $D/*/once && cmp $D/*/setup && wc -c $D/*/out/*.proof
