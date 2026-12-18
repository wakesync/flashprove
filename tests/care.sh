#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Seeds, trials, routes and marks of the GPU prover, on a toy of tests/row.py under fresh keys: care.sh PLAN OWN OUT [PROVER]
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../own.py" --test "$0" "$@"
set -e
export PROVE_REPLACES=1
plan=$(realpath "${1:?}") own=${2:?} out=$(realpath -m "${3:?}") prover=${4:-$(dirname "$0")/../build/prove}
mkdir -p $out; mkdir $out/keep $out/keep/master $out/guard $out/guard/master
thin=$(realpath "${THIN:-$(dirname "$0")/../verifier/target/release/verifier}")
on=(--weights $plan/$own/weights --mark $out/marks --strict --thin "$thin")
prove() { $prover $plan/$1 $out/$2 "${on[@]}" "${@:3}" >> $out/log; }
batches() { prove proof.jsonl $1.% --keep $out/keep --second $out/guard --index $out/index --requests $plan/$own/batches/0 --layout $out/layout --check --batches - "${@:2}"; }
ends() { code=0; "${@:2}" 2>> $out/log || code=$?; test $code = $1 || { echo "ended with $code, not $1: ${*:2}"; exit 1; }; }
digest() { python3 -c "import hashlib, sys; x = open(sys.argv[1], 'rb').read(); print(hashlib.blake2b(x + bytes([0, 137] if len(x) % 2 else [9])).hexdigest()[:64], end='')" $1; }
seed() { head -c 32 /dev/urandom | od -An -tx1 | tr -d ' \n'; }

prove $own/master.jsonl unused --keep $out/keep/master
prove $own/setup.jsonl unused --keep $out/keep
ends 1 prove $own/setup.jsonl unused --keep $out/keep
prove $own/guard.master.jsonl unused --keep $out/guard/master
prove $own/guard.setup.jsonl unused --keep $out/guard
prove index.setup.jsonl unused --index $out/index
ends 1 prove index.setup.jsonl unused --index $out/index
test ! -e $out/index/key
prove $own/guard.jsonl.index.setup unused --index $out/guard.index
prove ranges.jsonl.index.setup unused --index $out/ranges.index
prove $own/guard.jsonl safeguard --keep $out/guard --index $out/guard.index --check
prove ranges.jsonl weights --keep $out/keep --index $out/ranges.index --check

a=$(seed) b=$(seed)
printf '%s\n' $a "$a trial" $b "" | batches usual --defer
test $(digest $out/usual.0) = $(cat $out/usual.1)
ends 1 cmp -s $out/usual.0 $out/usual.2
counts=$(cat $out/keep/key $out/guard/key | cksum)
printf '%s\n' "$b trial" "$a trial" | batches slow --shift 1 --no-fuse --one-track --plain-rounds --no-wait
test $(digest $out/usual.2) = $(cat $out/slow.0)
cmp $out/usual.1 $out/slow.1
test "$counts" = "$(cat $out/keep/key $out/guard/key | cksum)"
echo | ends 1 batches no --second $out/keep

for door in --trace=x --redraw=0 --wipe=0 --mistyped=1; do echo | ends 2 batches no ${door/=/ }; done
printf '#!/bin/sh\ncase "$*" in *--inputs*) exec "%s" "$@"; esac; cat > /dev/null; exit 1\n' "$thin" > $out/refuses && chmod +x $out/refuses
printf '%s trial\n' $a $a $a $a | ends 4 batches no --defer --thin $out/refuses
echo 00 | ends 1 batches no
echo | CUDA_ENABLE_COREDUMP_ON_EXCEPTION=1 ends 1 batches no
echo | (unset PROVE_REPLACES; ends 2 batches usual)
echo kept > $out/target && ln -s target $out/link.0
echo "$a trial" | ends 1 batches link
test "$(cat $out/target)" = kept
for mark in $out/marks/*; do head -c 24 /dev/zero | dd of=$mark conv=notrunc status=none; done
echo "$a trial" | batches sealed
cp -p "$out/keep/key" "$out/older"
install -m 644 /dev/null $out/later.0
echo | batches later
test $(stat -c %a $out/later.0) = 600
chmod 644 $out/keep/master/key
ends 12 prove ranges.jsonl no.0 --keep $out/keep --index $out/ranges.index
cat $out/older > $out/keep/key
echo | ends 12 batches no
test ! -e $out/no.0
echo passed
