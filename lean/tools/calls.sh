#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# calls.sh KL TOY: wrong calls and bad files against klv, klq, klt, klb and kld (in the folder KL), on the toy of tests/kernel.py KL 2 safeguard: (in the folder TOY). One line a case.
K=$(realpath "${1:?}") && T=$(realpath "${2:?}") && W=$(mktemp -d) && W=$(realpath "$W") && cd "$W" || exit 2; O=$T/out; P=$O/keep/public; bad=0
is() { want=$1; name=$2; shift 2; timeout 120 "$@" > out 2> err; got=$?; s=ok
  [ $got = $want ] && ! grep -qiE 'panic|backtrace|uncaught|overflow' out err || { s=WRONG; bad=1; }; echo "$s $name: $got, $(tail -1 out | cut -c1-110)"; }
hex() { od -An -v -tx1 $1 | tr -d ' \n'; }
TEXTS="once=$T/weights.once.moves gonce=$T/safeguard.once.moves"; IDS="id=$(hex $P/weights.id) gid=$(hex $P/safeguard.id)"
ONCE="weights=$O/weights.proof names=$P/weights.names gweights=$O/safeguard.proof gnames=$P/safeguard.names"; Z=$(printf '0%.0s' $(seq 64))
python3 -c "
import json,sys
for i, l in enumerate(open('$O/told')): print(json.dumps(json.loads(l) | {'number': i}))" > r
edit() { python3 -c "
import json
a = [json.loads(l) for l in open('r')]
for i, x in enumerate(a): $1
for x in a: print(json.dumps(x))"; }
edit "a[i] = {'number': int.from_bytes(bytes.fromhex(x['opening'])[:4], 'little'), 'bits': x['bits'], 'opening': x['opening']}" > c
is 3 usage $K/klv; is 3 "search is gone" $K/klv search; is 0 help $K/klv help; is 3 usage $K/klq; is 3 tool $K/klv verify x; is 3 option $K/klv keep a b statment=x pin=$Z
is 0 keep $K/klt keep $T/program.moves plain $TEXTS; PLAIN=$(tail -1 out)
is 3 "keep again" $K/klt keep $T/program.moves plain $TEXTS
is 0 seal $K/klt seal plain $T/program.moves.seal kept kept=$PLAIN; KEPT=$(tail -1 out)
head -c 100 $T/program.moves.seal > cut; is 1 "short seal" $K/klt seal plain cut k2 kept=$PLAIN; is 3 "no seal" $K/klt pair plain kept=$PLAIN $IDS $ONCE batch=$O/batch.proof receipts=r requests=r
is 0 hold $K/klt pair kept kept=$KEPT $IDS $ONCE hold=held; HELD=$(tail -1 out)
is 0 "hold again" $K/klt pair kept kept=$KEPT $IDS $ONCE hold=held; is 3 "hold over another file" $K/klt pair kept kept=$KEPT $IDS $ONCE hold=r
is 0 note $K/klv note held; is 3 "note of no such kind" $K/klv note r
toy() { w=$1; n=$2; shift 2; is $w "$n" $K/klt pair held held=$HELD $IDS "$@"; }
toy 5 client batch=$O/batch.proof receipts=r requests=r; toy 5 committed batch=$O/batch.proof committed=c; toy 5 "both ways" batch=$O/batch.proof receipts=r requests=r committed=c
is 5 "on kept" $K/klt pair kept kept=$KEPT $IDS $ONCE batch=$O/batch.proof receipts=r requests=r
is 3 "klv on a toy's held" $K/klv pair held held=$HELD $IDS batch=$O/batch.proof receipts=r requests=r
is 3 "klv on a toy's kept" $K/klv pair kept kept=$KEPT $IDS $ONCE batch=$O/batch.proof receipts=r requests=r
PIN=$($K/klt pin $T/program.moves $TEXTS)
is 3 "klv keep without a spec" $K/klv keep $T/program.moves k2 pin=$PIN $TEXTS; is 1 "klv keep on no spec" $K/klv keep $T/program.moves k2 pin=$PIN $TEXTS spec=r; is 3 "klv pair without a spec" $K/klv pair $T/program.moves pin=$PIN $TEXTS $IDS $ONCE batch=$O/batch.proof receipts=r requests=r
is 1 "another pin" $K/klv keep $T/program.moves k2 pin=$Z $TEXTS; is 1 "klq, another pin" $K/klq $T/program.moves pin=$Z $TEXTS
is 3 "no text" $K/klv keep nothing k2 pin=$Z $TEXTS; is 3 "no folder" $K/klv keep $T/program.moves no/k2 pin=$PIN $TEXTS
: > empty; head -c 300000 /dev/urandom > noise; truncate -s 3G huge; mkfifo pipe; head -c 300000 $O/batch.proof > short; cat $O/batch.proof noise > long
for n in 0 1 40 100 300000 -100; do python3 -c "
a = bytearray(open('$O/batch.proof', 'rb').read()); a[$n] ^= 1; open('flip', 'wb').write(a)"; toy 1 "byte $n changed" batch=flip receipts=r requests=r; done
for f in empty noise huge short long; do toy 1 "batch $f" batch=$f receipts=r requests=r; toy 1 "receipts $f" batch=$O/batch.proof receipts=$f requests=r; toy 1 "committed $f" batch=$O/batch.proof committed=$f
  toy 1 "layout $f" batch=$O/batch.proof receipts=r requests=r packed=$f
  for k in weights names gweights gnames; do is 1 "$k $f" $K/klt pair kept kept=$KEPT $IDS $(sed -E "s#(^| )$k=[^ ]*# $k=$f#" <<< $ONCE) hold=h2; done
  is 1 "link $f" $K/klt pair kept kept=$KEPT $IDS $ONCE linked=$f hold=h2
  [ $f = huge ] || { is 3 "held $f" $K/klt pair $f held=$HELD $IDS batch=$O/batch.proof receipts=r requests=r; is 3 "certificates $f" $K/klt ahead $T/program.moves $TEXTS proofs=$([ $f = empty ] && echo none || echo $f); }; done
for f in nothing pipe /dev/zero .; do toy 3 "batch $f" batch=$f receipts=r requests=r; toy 3 "requests $f" batch=$O/batch.proof receipts=r requests=$f; done
i=0; for l in '{"number":0,"score":[1e999999999,0,0],"receipt":"00"}' '{"number":0,"score":[],"receipt":"00"}' '{"number":0,"score":[0,0,0],"receipt":"zz é"}' '{"number":0' "$(printf '[%.0s' $(seq 100000))" "{\"number\":$(printf '9%.0s' $(seq 100000))}"; do
  echo "$l" > j; toy 1 "receipt line $((++i))" batch=$O/batch.proof receipts=j requests=r; toy 1 "committed line $i" batch=$O/batch.proof committed=j; toy 3 "request line $i" batch=$O/batch.proof receipts=r requests=j; done
python3 -c "
import json
for l in open('r'): x = json.loads(l); x['reply'][0] ^= 1; print(json.dumps(x))" > other; toy 1 "other replies" batch=$O/batch.proof receipts=r requests=other
is 3 "other digest" $K/klt pair held held=$Z $IDS batch=$O/batch.proof receipts=r requests=r; is 3 "other ID" $K/klt pair held held=$HELD id=$Z gid=$Z batch=$O/batch.proof receipts=r requests=r
is 3 "hold with a batch" $K/klt pair kept kept=$KEPT $IDS $ONCE hold=h2 batch=$O/batch.proof; toy 3 "batches with a batch" batches=r batch=$O/batch.proof
python3 -c "
import json
for l in open('r'): x = json.loads(l); x.pop('ending', 0); print(json.dumps(x | {'temperature': 0, 'stops': x['reply'][-1:]}))" > stops; toy 1 "other temperatures" batch=$O/batch.proof receipts=r requests=stops
mkdir a=b; cp held a=b/held; is 5 "a path with =" $K/klt pair ./a=b/held held=$HELD $IDS batch=$O/batch.proof receipts=r requests=r; rm a=b/held; rmdir a=b
is 0 mark $K/klv note; (echo '{"salt": "00"}'; cat r) > salted; is 2 "rule, salt by line" $K/klv rule salted; is 2 "rule, salt by word" $K/klv rule r salt=00; is 3 "rule without salt" $K/klv rule r
echo x > s; toy 3 "other spec" batch=$O/batch.proof receipts=r requests=r spec=s
printf "batch=$O/batch.proof receipts=r requests=r\nbatch=huge receipts=r requests=r\n" > two; toy 1 "two batches" batches=two
SEAL=$T/program.moves.seal; B="batch=$O/batch.proof"
for n in 0 40 70 -1; do python3 -c "
a = bytearray(open('$SEAL', 'rb').read()); a[$n] ^= 1; open('flip', 'wb').write(a)"; [ $n = 0 ] && cp flip root; is 1 "seal, byte $n changed" $K/klt seal plain flip k2 kept=$PLAIN; done
for f in empty noise huge; do is 1 "seal $f" $K/klt seal plain $f k2 kept=$PLAIN; done
is 3 "seal missing" $K/klt seal plain nothing k2 kept=$PLAIN; is 1 "sealed twice" $K/klt seal kept $SEAL k2 kept=$KEPT; is 3 "seal, other digest" $K/klt seal plain $SEAL k2 kept=$Z
is 3 "klv seals a toy" $K/klv seal plain $SEAL k2 kept=$PLAIN; is 3 "hold without seal" $K/klt pair plain kept=$PLAIN $IDS $ONCE hold=h2; is 3 "split without seal" $K/klt split plain k2 h2 kept=$PLAIN
toy 3 "seal beside held" $B committed=c seal=$SEAL
is 0 split $K/klt split kept base own kept=$KEPT; BASE=$(sed -n 2p out); OWN=$(tail -1 out)
is 0 "hold base" $K/klt pair base kept=$BASE $IDS $ONCE hold=heads; HEADS=$(tail -1 out)
is 0 join $K/klt join own heads joined own=$OWN held=$HEADS $IDS; cmp -s joined held || { echo "WRONG joined isn't held"; bad=1; }
is 1 "base alone" $K/klt pair base kept=$BASE $IDS $ONCE $B committed=c; is 1 "heads alone" $K/klt pair heads held=$HEADS $IDS $B committed=c; is 3 "own alone" $K/klt pair own held=$OWN $IDS $B committed=c
is 3 "join on held" $K/klt join own held k2 own=$OWN held=$HELD $IDS
M="id=$(hex $P/weights.id) weights=$O/weights.proof names=$P/weights.names"; G="gid=$(hex $P/safeguard.id) weights=$O/safeguard.proof names=$P/safeguard.names"
is 0 "model's side" $K/klt commit kept kept=$KEPT $M hold=ms; MS=$(tail -1 out); is 0 "safeguard's side" $K/klt commit base kept=$BASE $G hold=gs; GS=$(tail -1 out)
is 0 "join of sides" $K/klt join kept ms gs sides kept=$KEPT held=$MS gheld=$GS $IDS; cmp -s sides held || { echo "WRONG sides aren't held"; bad=1; }
is 0 "join of sides on base" $K/klt join base ms gs sides2 kept=$BASE held=$MS gheld=$GS $IDS; cmp -s sides2 heads || { echo "WRONG sides aren't heads"; bad=1; }
is 3 "sides swapped" $K/klt join kept gs ms k2 kept=$KEPT held=$GS gheld=$MS $IDS; is 3 "side twice" $K/klt join kept ms ms k2 kept=$KEPT held=$MS gheld=$MS $IDS
is 3 "sides, other ID" $K/klt join kept ms gs k2 kept=$KEPT held=$MS gheld=$GS id=$Z gid=$(hex $P/safeguard.id); is 3 "sides, other digest" $K/klt join kept ms gs k2 kept=$KEPT held=$Z gheld=$GS $IDS
is 3 "held as a side" $K/klt join kept held gs k2 kept=$KEPT held=$HELD gheld=$GS $IDS; is 3 "side alone" $K/klt pair ms held=$MS $IDS $B committed=c; is 3 "klv on a toy's sides" $K/klv join kept ms gs k2 kept=$KEPT held=$MS gheld=$GS $IDS
is 1 "side, other proof" $K/klt commit kept kept=$KEPT id=$(hex $P/weights.id) weights=$O/safeguard.proof names=$P/weights.names hold=k2; is 1 "side, noise for names" $K/klt commit kept kept=$KEPT id=$(hex $P/weights.id) weights=$O/weights.proof names=noise hold=k2
is 1 "side, noise for a link" $K/klt commit kept kept=$KEPT $M linked=noise hold=k2; is 3 "side without seal" $K/klt commit plain kept=$PLAIN $M hold=k2; is 3 "side, both IDs" $K/klt commit kept kept=$KEPT $M gid=$Z hold=k2
for k in reports opened pairs; do toy 3 "$k is gone" $B receipts=r requests=r $k=r; done; toy 3 "receipts alone" $B receipts=r; toy 3 "requests alone" $B requests=r
edit "x['number'] += 1000" > j; toy 1 "numbers of no slot" $B receipts=j requests=j; is 3 "name with an ending" $K/klt pair held held=$HELD id=$(hex $P/weights.id).far gid=$(hex $P/safeguard.id) $B receipts=r requests=r
edit "x['bits'] ^= 1" > j; toy 1 "other bits" $B receipts=j requests=r; edit "x['bits'] += 2 ** 200" > j; toy 1 "more bits" $B receipts=j requests=r
edit "x.pop('bits')" > j; toy 1 "no bits" $B receipts=j requests=r; edit "x.pop('opening')" > j; toy 1 "no opening" $B receipts=j requests=r
edit "x['opening'] = x['opening'][:-2]" > j; toy 1 "short opening" $B receipts=j requests=r; edit "x['opening'] += '00'" > j; toy 1 "long opening" $B receipts=j requests=r
for n in 0 10 80 -1; do edit "y = bytearray.fromhex(x['opening']); y[$n % len(y)] ^= 1; x['opening'] = y.hex()" > j; toy 1 "opening, byte $n changed" $B receipts=j requests=r; done
edit "a[i] = x | {k: a[-1 - i][k] for k in ('bits', 'opening')} if i < len(a) / 2 else x" > j; cmp -s j r || toy 1 "another slot's opening" $B receipts=j requests=r
sed -E 's/"bits": ([0-9]+)/"bits": 1\1/' c > j; toy 1 "committed, other bits" $B committed=j; sed -E 's/"number": ([0-9]+)/"number": 1\1/' c > j; toy 1 "committed, other slot" $B committed=j
sed -E "s/^\\{/{\"commitment\": \"$Z\", /" c > j; toy 1 "committed, other commitment" $B committed=j
cat c c > j; toy 1 "committed twice" $B committed=j; head -1 c > j; toy 5 "committed, one slot" $B committed=j
is 3 "policy without a spec" $K/klv policy c
echo x > x; S="$K/klv spec $T/program.moves pin=$PIN $TEXTS"; is 3 "written without par" $S spec=x written=x; is 3 "par without spec" $S written=x par=x; is 3 "old word statement" $S statement=x spec=x
is 1 "no model" $S spec=x; is 1 "no model as written" $S spec=x written=x par=x; toy 3 "par beside held" $B committed=c written=x par=x
is 3 "seal, no oseal" $K/klv seal x x k3 kept=$Z oseal=nothing gseal=x; is 3 "visit is gone" $K/klv visit x; is 3 "small is gone" $K/klo small x; is 3 "pin beside a kept twin" $K/klo kept kept kept=$KEPT pin=$Z
cp held $'a\nYES'; is 3 "a name with a line" $K/klv note $'a\nYES'; toy 3 "a word with a line" batch=$'a\nYES' receipts=r requests=r
is 2 "kld usage" $K/kld; is 2 "kld on noise" $K/kld check noise; is 2 "kld on no spec" $K/kld check x; is 2 "kld on nothing" $K/kld check nothing
is 2 "klb usage" $K/klb digest model x 1 2 3 4 5 6; echo "0 weight (" > l; is 1 "klb on no layout" $K/klb digest model l 1 2 3 4 5 6 7
is 3 "closed output" bash -c "set -o pipefail; $K/klt keep $T/program.moves k3 $TEXTS | true"; is 0 "closed errors" bash -c "$K/klt pair kept kept=$KEPT $IDS $ONCE hold=held -v 2> >(true)"
is 3 "little memory" bash -c "ulimit -v 20000000; exec $K/klt pair held held=$HELD $IDS batch=$O/batch.proof receipts=r requests=r"
ls | grep -E 'part$|^h2$|^k2$' && bad=1; cd /; rm -f "${W:?}"/*; rmdir "$W"; exit $bad
