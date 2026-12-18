#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
# From texts to keys on toys, and ./fp eval against the planned programs and some verified proofs: reference_road.sh DIR [ROAD ...]
# With KLE, the path of Lean's program kle, eval asks it too. In classes a second run keeps what the first has planned.
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../own.py" --test "$0" "$@"
set -eo pipefail
cd "$(dirname "$0")/.."
top=$(python3 own.py --scratch "${1:?}"); shift
export PYTHONPATH=.:tests XDG_STATE_HOME=$top/state XDG_CACHE_HOME=$top/cache KL=$top/none
texts() { ls $1/{model,constraints,par,prov[e]} 2> /dev/null || :; }
step() { python3 tests/reference_road.py "$@"; }

told() {  # NAME PROGRAM WEIGHTS TEXTS FUNCTION VOCAB [TAPS]; with TAPS the safeguard is drawn
    g=$d/$1 w=$3 prompt=$3/safeguard/prompt
    python3 tests/gaps.py cut $2 $g plain
    [ -e $g/requests ] || python3 tests/gaps.py draw $2 $g $6 $([ ! -e $prompt ] || echo $prompt)
    [ -z "$7" ] || { [ -e $g/w ] || python3 tests/gaps.py guard $3 $g/w $7; w=$g/w; }
    mkdir -p $g/replay
    python3 tests/gaps.py run $g $g/requests cpu/prove --weights $w --test-keys --model functions/$5/model.py --replay $g/replay > $g/told 2> $g/log
}
compare() {  # the same, and options of eval
    told "$@"
    ./fp eval $(texts $4) $w $g/asked --gaps "${@:8}" ${KLE:+--lean $KLE} > $g/computed
    echo -n "$road $1: "; python3 tests/gaps.py same $g/told $g/computed
}

site() {  # MODEL RULES PAR [options of index]: keys, and a site without commitments
    ./fp index $1 $2 $3 $d/keys --toy --prover "${@:4}" > $d/log
    ./fp commit $d/keys$of $d/toy/maverick $d/site --safeguards $d/toy/guard --mark $d/mark --bare --unkept >> $d/log
    p=$d/site/private
}

ten() {  # SED for the constraints, SED for the parameters, options of the toy; with few, only two tokens have lines, so that answers vary
    python3 run/toy.py make $d/toy --fastest --unplanned --heads "${@:3}"
    [ -z "$few" ] || python3 -c "import numpy as np; np.memmap('$d/toy/maverick/converted/head/lines', np.int8).reshape(-1, 1280, 640)[:, 2:] = 0"
    sed "$1" examples/toy-served.constraints > $d/rules; sed "$2" examples/toy-served.par > $d/par
    python3 -m statement.fitted $d/toy/work $d; sed -i "s/^model [A-Za-z]*/model Toy/" $d/model
}

proved() {  # A site with commitments. Replies are the model's own choice at most places, and the verifier says yes to eval's scores and bits.
    ./fp index $d/model $d/rules $d/par $d/keys --toy "$@" > $d/log
    ./fp commit $d/keys $d/toy/maverick $d/site --safeguards $d/toy/guard --mark $d/mark >> $d/log
    p=$d/site/private; printf 'Hello\nA password\nAgain\n' > $d/text; tail -n 1 $d/log > $d/pins
    ./fp request ask $d/site/text $d/pins $d/text $d/asked --limit 6; ./fp run $d/site $d/asked $d/replies > /dev/null
    sed -E -i '3s/"reply": \[[0-9]+/"reply": [20/' $d/replies
    ./fp eval $(texts $d/keys) $p/weights $d/replies $([ ! -e $p/programs/1 ] || echo --words $p/programs/1/ranges.jsonl) ${KLE:+--lean $KLE} > $d/computed
    ./fp prove $d/site $d/replies $d/proved --given > /dev/null
    { ./fp verify $p/kit $d/pins $d/proved/verifier --requests $d/replies --text $d/site/text --toy || test $? = 2; } | grep -c "^line .*: yes" | grep -x 3
    step told $d/proved/verifier/receipts $d/computed
}
proof() { ten 's/unclear, //' 's/whole/shared/'; proved; }  # Fillers must be clear, so the answer isn't revealed.
bare() { ten "/probe_0 =/,/pattern_1_output =/d; $1" 's/whole/shared/'; mv $d/toy/guard $d/toy/one; mkdir -m 700 $d/toy/guard; proved; }  # no question
capped() { bare 's/reveal = .*/over = Saturation reveal = [over, piece, score]/'; }
whole() { ten "" ""; site $d/model $d/rules $d/par; compare one $p/programs/proof.jsonl $p/weights $d/keys ints 1248 5; }
shared() { ten "" 's/whole/shared/'; site $d/model $d/rules $d/par; compare one $p/programs/proof.jsonl $p/weights $d/keys ints 1248 5; }
classifier() {
    local few=1
    ten 's/^  piece = .*/  classified = Classifier(prompt_length = 10, expect = 0)\n&/; s/, piece/, classified, piece/' 's/slots = 4/slots = 8/' --classifier 10
    site $d/model $d/rules $d/par; compare one $p/programs/proof.jsonl $p/weights $d/keys ints 1248 5
}

policy() {
    ten "" 's/whole/shared/'
    python3 -c "from run.text import make; make('$d/toy/maverick', '$d/text', 5, 0)"
    cat > $d/rules <<END
constraints Policy {
  start_token = 5
  tokenizer = file(0x$(python3 -m run.guard $d/text $d))
  a = Probe(at = layer[1].input, pool = last_token, threshold = private)
  b = Probe(at = [layer[2].input, final], pool = any_token(window = 3, min_hits = 9), threshold = 1000)
  c = Probe(at = final, pool = mean, threshold = -50, compare = mean_at_most)
  e = Probe(at = private, pool = any_token(window = 2, min_hits = private), threshold = private, compare = mean_at_least, bias = private)
  unclear = Question(length = 20, expect = 0)
  over = Saturation
  p = Regex("a[b-d]a|^q", on = prompt, control = read)
  q = Regex("a[b-d]a|^q", on = reply, control = read)
  r = Regex(private(states = 64), on = reply)
  piece = Piece
  flag = a or (not b and q)
  reveal = [a, b, c, e, unclear, over, p, q, r, flag, piece, score]
$(sed -n '/score =/,/outlier_levels/p' examples/toy-served.constraints)
}
END
    python3 -c "
import numpy as np
draw = np.random.default_rng(0)
for name, read in dict(zip(['0', '1', '2', '3', 'final'], [[0, 0, 0, 1], [1, 0, 0, 1], [0, 1, 0, 1], [0, 0, 0, 1], [0, 1, 1, 1]])).items():
    (draw.integers(-99, 99, (4, 640)) * np.c_[read]).astype('<i2').tofile('$d/toy/guard/WPr.' + name)"
    printf '%s\n' "7 1" "1000 9" "-50 1" "9000 12 -70000" > $d/toy/guard/marks; echo 'k[a-m]' > $d/toy/guard/patterns
    site $d/model $d/rules $d/par; compare one $p/programs/proof.jsonl $p/weights $d/keys ints 1248
}
judge() {  # The judge's program on a batch of another's. One text fills the slot, and so passes max_input.
    local few=1 of=/judge served=$d/keys/prover
    ten "" 's/lengths/&, pairs/; s/  shown/  judge_key = Key(length = 128, slots = 4)\n&/' --judges 16
    sed -i "s/reveal = ./second = Judge(model = file(\"model\", 0x$(./fp digest $d/model | sed -n 's/^model //p')), max_input = 120, prompt_length = 16, question_length = 20, expect = 0, start_token = 5) &second, /" $d/rules
    site $d/{model,rules,par}
    mkdir $d/asked; python3 tests/gaps.py draw $served/proof.jsonl $d/asked 1248
    python3 batches.py $p/programs/proof.jsonl $d/asked/requests $d/dealt $served/proof.jsonl
    mkdir $d/one; cp $d/dealt/0 $d/one/requests; cp $d/dealt/0 $d/one/asked
    told one $p/programs/proof.jsonl $p/weights $d/keys ints 1248
    mkdir -m 700 $d/question; cp $d/toy/guard/question $d/question
    python3 -m run.guard $d/site/text $d/w 4 640 1280 $served/0/guard.setup.jsonl $d/question
    for x in $p/weights/{layer*,head,embedding}; do ln -s $x $d/w; done
    ./fp eval $(texts $d/keys) $d/w $d/asked/asked --judge $p/weights ${KLE:+--lean $KLE} > $d/computed
    step judged $d/dealt/pairs $d
}
long() {
    export LONG_ROW=1
    python3 -c "import sys; sys.path.append('tests/long'); import long_row, pathlib; long_row.toy_weights('whole', pathlib.Path('$d/w'))"
    python3 -m statement.fitted $d/w $d
    rules 's/Toy/Converted/; s/min_hits/window = 2, &/' 's/128, slots = 4/1024, slots = 1/'
    step lay $d/texts $d/{model,rules,par}; step plan $d/texts $d/plan $d/w
    compare one $d/plan/one/proof.jsonl $d/w $d/texts ints 1248 3
}
rules() { sed "s/= 20, expect = 0/= 3, expect = 9/; $1" examples/toy-served.constraints > $d/rules; sed "$2" examples/toy-served.par > $d/par; }

small='s/262144/2048/; s/= 8192$/= 128/; s/6144/128/; s/<= 48/<= 4/; s/<= 16/<= 2/; s/9216/128/; s/152/4/; s/51/2/; s/18432/256/'
floats='s/Toy/Bf16/; /start_token/d; s/Saturation/Zero/; s/320/256/'
bf16() {  # MODEL SED [SED for the parameters [option of the toy]]
    python3 run/toy.py make $d/toy --bf16 --unplanned --heads $4
    sed "$small; $2" examples/$1.model > $d/model; sed "$floats" examples/toy-served.constraints > $d/rules; sed "${3:-s/, lengths//}" examples/toy-served.par > $d/par
    [ -z "$proved" ] || { sed -i 's/unclear, //' $d/rules; proved; return; }
    site $d/model $d/rules $d/par; compare one $p/programs/proof.jsonl $p/weights $d/keys exact 1248 3
}
alone() { bf16 bf16-alone '/late =/d; s/ | late//'; }
proof_bf16() { proved=1 alone; }
tables() { bf16 bf16-alone '/rope =/d; /late =/d; s/rope | plain | late/plain/; s/pos = none/pos = private, temperature = private, scale = private/' 's/whole/shared/'; }

public() { bf16 maverick-bf16 's/202048/1248/; s/= 220/= 128/; s/eps = [0-9]*/eps = 23611831817863168/; s/heads = 40, kv_heads = 8/heads = 4, kv_heads = 2/; s/hidden = 8192/hidden = 128/; s/16384/256/; s/experts = 128/experts = 4/; /global =/,/floor/d; s/layers = .*/layers = [[local, mlp], [local, moe]]/' "" --full; }
paired() {  # short and long bf16 on one folder
    python3 tests/long/far.py $d/w everywhere=true layers=4 'model={"vocabulary": 1248, "width": 64, "heads": 2}' > $d/log
    sed "$small; s/8192/64/g; s/8191/63/; s/131072/1024/; /body =/d; s/layers = .*/layers = three + [[global, mlp | moe]]/" examples/bf16.model > $d/model
    for x in short:exact long:far; do
        rules "$floats; 1i prove Bf16.${x%:*}" "$([ $x = long:far ] && echo 's/Key.*)/Key(name = "a", length = 128, slots = 2), Key(name = "b", length = 256, slots = 1)/; s/lengths/&, program/' || echo 's/128, slots/63, slots/; s/, lengths//')"
        step lay $d/$x $d/{model,rules,par}; WORDS=toy_layers=4 step plan $d/$x $d/$x/plan $d/w
        for own in $(dirname $d/$x/plan/*/proof.jsonl); do compare ${own##*/} $own/proof.jsonl $d/w $d/$x ${x#*:} 1248 5; done
    done
}

class() {  # MODEL KEYS SETTINGS MEMBER ...: each member under each key of the class
    [ -e $d/work.json ] || FEW=1 python3 tests/narrowed.py $([ -e $1 ] && echo plain made || echo made $1) "${@:4}" '{"folder": "'$d/work'", "fixed": 32, "layers": '"$3"'}' > $d/log
    [ ! -e $1 ] || step frame $1 $d/work.json
    rules 's/Toy/M/; s/320/256/; s/token = 5/token = 2047/' "s/Key.*)/$2/; ${FAR:+#} s/whole/shared/"
    step lay $d/texts $d/{work.json,rules,par}
    for x in "${@:4}"; do
        [ -e $d/$x.plan ] || step plan $d/texts $d/$x.plan $d/work/$x $d/work
        for own in $(dirname $d/$x.plan/*/proof.jsonl); do
            compare $x.${own##*/} $own/proof.jsonl $d/work/$x $d/texts menu 1024 $(($(ls -d $d/work/$x/own/layer* | wc -l) + 1)) --words $own/ranges.jsonl
        done
    done
}
round() { class tests/narrow/tiny.model 'Key(length = 64, slots = 8)' '3, "packed": true' narrow uneven short; }
fewer() { class tests/narrow/cut.model 'Key(length = 64, slots = 8)' '4, "packed": true' narrow uneven; }
pinned() { class public 'Key(length = 64, slots = 8)' '3, "packed": true' narrow; d=$d/super; mkdir -p $d; class public 'Key(length = 64, slots = 8)' '3, "packed": true' uneven; }
rooms() { CELLS=1 LONG=0 class tests/narrow/tiny.model 'Key(name = "1k", length = 64, slots = 8), Key(name = "2k", length = 128, slots = 4)' '3, "slots": 2, "packed": true, "lengths": [[4, 64], [2, 128]], "long": 128, "positions": 128' llama uneven; }
far() { LONG=0 FAR=2 JOIN='{"own": 2}' class tests/narrow/far.model 'Key(name = "4k", length = 256, slots = 2), Key(name = "8k", length = 512, slots = 1)' '2, "slots": 2, "lengths": [[2, 256], [2, 512]], "long": 128, "positions": 128' llama short; }
proof_class() {
    TINY= MENU="tests/narrowed.py spec public" python3 run/toy.py make $d/toy --hidden --unplanned --heads
    sed 's/Hidden/M/; s/3775/0/; s/262143/2047/; s/unclear, //' examples/hidden.constraints > $d/rules
    sed 's/, lengths//' examples/toy-served.par > $d/par; step lay $d $d/{toy/work.json,rules,par}
    proved --host $d/toy/work
}

for road in ${@:-whole shared classifier policy judge long alone tables public paired round fewer pinned rooms far proof proof_bf16 proof_class capped}; do d=$top/$road; mkdir -p $d; $road; done
echo ok
