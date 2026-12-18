#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# bash check.sh: checks this folder and ../lean-spec: text, build (build.sh all), the Lean on the page, that Proofs/Bridge/Back keeps off the earlier theorems (tools/Back.lean), axioms, names, Theorems/ without its own imports of proofs, that the page's names are the sets with a closing theorem, and a replay of each file in Lean's kernel.
# "kept" does so, without page and sets, for the theorems on descriptions that klv keeps (tools/kept.txt). ../lean and ../proved have to be built, and have checks of their own; parts want no other build.
# In parts, also on several machines: kept, "base [NAME ..]" (the text, its proofs and Runs/; names that begin so) and "set NAME .." (names that begin with Sets.NAME, or Run.X) build and replay,
# and write out/parts/PART with the compiled files and their sums. Copy parts into another copy's out/parts. Each call takes and trusts the parts there (their code runs: take your own alone),
# and replays only files that no part lists with the same source, imports and bytes. Mathlib's bytes aren't compared. Only the call without a word checks all.
# THREADS: Lean processes at once; GB: free memory.
# Last line "check.sh: passed: .." and exit code 0; "check.sh: FAILED: STEP: .." and 1; 2 if it can't start. Logs: out/check/. It writes where build.sh does.
# Trusted: README.md, RUNS.md and the page's words and script, which are in no sum; the definition Readable.IsPublished, and the statements in Proofs/Bridge/Boxes, which tie the page's names and boxes to it; Lean; the compiled files of Mathlib, ../lean and ../proved, which aren't replayed; an earlier build and parts (the last line says so).
# The build runs code of this folder (tools/pinned.txt names the files), in part compiled (out/read/native.so, and dry.so, where four functions of the text are empty). The kernel checks the terms that it writes; what it reads, and that it leaves compiled code alone, is trusted.
# Nothing here says that the statements say what they should.
set -u -o pipefail; export LC_ALL=C; umask 022; unset CDPATH
cd "$(dirname "$(realpath "$0")")" || exit 2
closed=$(bash build.sh closed | paste -sd' ') || exit 2   # this also refuses links
how="built from nothing"; own=". ../lean-spec ../lean-spec/rust"; [ -z "$(ls -d $(printf '%s/.lake/build ' $own) 2> /dev/null)" ] || how="on an earlier build, which it trusts"
C=$PWD/out/check part=$(printf '%s %.40s' $(date +%s%N) "$*" | tr -c A-Za-z0-9 -)
case ${1:-} in "" | kept | base | set) ;; *) sed -n 4,10p check.sh; exit 2;; esac
mkdir -p out && exec 9> out/lock && flock -n 9 || { echo "check.sh: another call runs here"; exit 2; }
[ "$how" != "built from nothing" ] || rm -rf out/read
mkdir -p "$C" out/parts && find "$C" -type f -delete || exit 2
bad() { echo "check.sh: FAILED: $*"; exit 1; }
say() { echo "$((SECONDS / 60)) min  $*"; }
why() { echo "$(grep -aE -m 2 "$1" "$2" | cut -c1-200 | paste -sd' ') ($2)"; }
sums() { bash build.sh sum | cut -c1-64; }

v=$(lean --version) && [[ $v = *"version $(sed 's/.*:v//' lean-toolchain),"* ]] || bad "text: lean doesn't start, or isn't the version in lean-toolchain (install elan)"
[ "$(cat {.,../lean,../lean-spec,../lean-spec/rust,../proved}/lean-toolchain | sort -u | wc -l)" = 1 ] && ! grep -rnE --include='*.lean' --exclude-dir=.lake '.\<import +[A-Z]|^import +Top[A-Z]' ../lean-spec/{Statements,Theorems,rust/RustSpec} || bad "text: another version of Lean, or an odd import (above)"
told=$(sums) && ! grep -qvxE '[0-9a-f]{64}' <<< "$told" || bad "text: a sum can't be taken"
[[ ${1:-} = @(base|set) ]] || for s in $told; do grep -qF "$s" README.md || bad "text: README.md doesn't tell the sum $s"; done
sets=$(ls Sets/*/Closed.lean | cut -d/ -f2 | paste -sd' ')
[ -n "$sets" ] || bad "text: no set"; say "text: sum ${told:0:64}, sets: $sets; $v"

grep -qx "library=$(cd ../proved/out/aeneas && find . ! -type d | sort | xargs sha256sum | sha256sum | cut -c1-64)" ../proved/pins || bad "text: ../proved/out/aeneas hasn't the sum of ../proved/pins"
for f in kept pinned tops untrusted; do [ -s tools/$f.txt ] || bad "text: no tools/$f.txt"; done
kinds() { xargs sha256sum | sed 's| .*/| |' | sort -u; }
[ -z "$(comm -23 <(find $(printf 'Sets/%s/choices ' $sets) -type f 2> /dev/null | kinds) <({ grep -rhoE 'choices% "[^"]+' Sets | cut -c11-; grep -rhoE 'wordsData \S+ "[^"]+' Sets | sed 's|.*"||; s|$|/choices/words|'; } | kinds))" ] || bad "text: choices of a closed set differ from those that its rooms read"
parts=$(ls -A out/parts | wc -l); [ "$(find out/parts -mindepth 2 -maxdepth 2 -type f \( -name sums -o -name how ! -empty \) ! -path '*/.*' | wc -l)" = $((2 * parts)) ] || bad "text: a part without sums or how"
for d in out/parts/*/files; do [ -z "$(find "$d" ! -type d 2> /dev/null | sed -E 's,.*/build/(lib/lean|ir)/,,; s/\..*//; s,/,.,g' | sort -u | comm -23 - <(cut -d' ' -f1 "$d/../sums" 2> /dev/null | sort))" ] || bad "text: $d has files that its sums don't name"; done
odd=$(grep -rlE --include='*.lean' --exclude-dir=.lake 'run_(cmd|elab|meta|tac|conv)|#eval|#guard|_elab\>|\<elab(_rules)?\>|initialize|simproc|(@|attribute *)\[[^]]*\<(tactic|init|delab|norm_num|positivity)\>' ../lean-spec | sort | paste -sd' ')
[ "$odd" = "$(echo ../lean-spec/Proofs/{Blind/Kernel,Family/Published,Framing/Named,Keyed/Reframed,Picked/Source,Under/Sides}.lean)" ] && ! grep -qwE 'run_(cmd|elab|meta|tac)|#eval|by_elab|elab_rules|initialize|d?simproc' $odd || bad "text: code that runs in the build: $odd"
[[ ${1:-} = @(base|set) ]] || for d in lean proved; do (cd ../$d && lake build --no-build) > "$C/under.log" 2>&1 || bad "build: ../$d isn't built"; done
: > "$C/start"; bash build.sh write || bad "build: build.sh write"
for d in out/parts/*/files; do [ -d "$d" ] || continue
  find "$d" -type f | sed -E 's,.*/build/(lib/lean|ir)/,,; s/\..*//; s,/,.,g' | sort -u | tee -a out/read/taken | comm -13 - <(sort -u out/read/built) > "$C/odd"; cp "$C/odd" out/read/built
  (cd "$d" && find . -regextype egrep -type f -regex '\./(lean-spec|lean-spec/rust|readable)/\.lake/build/(lib/lean|ir)/[A-Za-z0-9_/]+\.(trace|(c|[io]lean)(\.hash)?)' -exec cp -a --parents -t ../../../../.. {} +) && rm -r "$d" || exit 1
done
bash build.sh "${@:-all}" > "$C/build.log" 2>&1; red=$?
[ $red = 0 ] || [[ ${1:-} = @(base|set) && $how = "built from nothing" ]] || bad "build: $(why '^(✖|error|build.sh)' "$C/build.log")"
! grep -aqE 'declaration uses .sorry|PANIC' "$C/build.log" || bad "build: $(why 'uses .sorry|PANIC' "$C/build.log")"
ulimit -s unlimited 2> /dev/null
named() { sed 's|^\./||; s,^\(Runs\|out/written\)/,,; s/\.o\?lean$//; s|/|.|g' | sort; }
built() { for d; do (cd $d/.lake/build/lib/lean 2> /dev/null && find . -name '*.olean'); done | named; }
files() { for d; do (cd $d && find . -regex '\./\(\.lake\|out/[^w].*\|rust\|tools/.*\)' -prune -o -name '*.lean' -print); done | named; }
S=$(lean --print-prefix) && B=$(lake env printenv LEAN_PATH) || bad "build: Lean's folders can't be named"
lanes() { awk -v n="${THREADS:-$(nproc)}" -v g=$1 -v f="${GB:-}" '/^MemAvailable:/ {m = int((f ? f : $2 / 1000000) / g) + 1; print m < n ? m : n}' /proc/meminfo; }; n=$(lanes 10)
files $own > "$C/files"   # what parts bring without a source goes
sort -u out/read/taken | comm -23 - "$C/files" | tr . / | while read -r f; do rm -f {.,../lean-spec{,/rust}}/.lake/build/lib/lean/"$f".*; done
built $own > "$C/built"
replay() {
  each() { xargs -r -P $1 -n 1 sh -c 'MODULE=$1 "$0" --tstack=2000000 tools/Replay.lean' "$S/bin/lean"; }
  { grep -E '^(Sets|Certs)\.' "$C/$1" | each $n; grep -vE '^(Sets|Certs)\.' "$C/$1" | each $(lanes 4); } > "$C/replay.$1" 2>&1
  sort "$C/replay.$1" | cmp -s - <(sed 's/^/replayed /' "$C/$1") || bad "replay: not one line for each file: $(grep -av -m 2 '^replayed ' "$C/replay.$1" | cut -c1-200 | paste -sd' ') ($C/replay.$1; out of memory: fewer THREADS)"
}
odd=$(find "$S" ../{lean,proved}/.lake \( -name '*.olean*' -o -name '*.c' -o -path '*/build/bin/*' \) -cnewer "$C/start"); [ -z "$odd" ] || bad "build: compiled files of Lean, Mathlib, ../lean or ../proved were written: $(head -n 1 <<< "$odd")"
odd=$(find {.,../{lean,lean-spec,lean-spec/rust}}/.lake/build/lib/lean ../proved/.lake/build/lib/lean/FV -name '*.olean.*' ! -name '*.olean.hash' -o -name '*.ir' 2> /dev/null); [ -z "$odd" ] || bad "build: a further part among the compiled files: $(head -n 1 <<< "$odd")"
IFS=: read -ra dirs <<< "$B"; odd=$(find "${dirs[@]}" -maxdepth 1 -regex '.*/\(Init\|Std\|Lake\|Lean\|LeanChecker\)\(\..*\)?' 2> /dev/null | grep -v "^$S"); [ -z "$odd" ] || bad "build: named as Lean's own: $odd"
odd=$(for d in $own ../{lean,proved}; do built $d | cut -d. -f1 | sort -u; done | sort | uniq -d); [ -z "$odd" ] || bad "build: in two folders: $odd"
# left: those that no part lists.
keys() { LEAN_PATH=$B "$S/bin/lean" --run tools/Imports.lean "$1" | python3 -I tools/keys.py "$v"; }
[ $# = 0 ] && from=$C/built || from=out/read/targets
[ $red = 0 ] || { sort $from | comm -12 - <(sort -u out/read/built) > "$C/green"; from=$C/green; }   # a part keeps what was built
: > "$C/mark"; keys "$from" > "$C/keys" && [ -z "$(cut -d' ' -f1 "$C/keys" | comm -13 - <(sort "$from"))" ] || bad "build: a module has no sum"
join "$C/keys" "$C/built" | comm -23 - <(cat /dev/null out/parts/*/sums 2> /dev/null | sort) > "$C/left.sums"; cut -d' ' -f1 "$C/left.sums" | sort > "$C/left"
[ $# = 0 -a "$how" != "built from nothing" ] || { sort -u out/read/built | comm -13 - "$C/left" > "$C/odd"; [ ! -s "$C/odd" ]; } || bad "build: not built here, and in no part: $(why . "$C/odd")"
if [ $# = 0 ]; then
  comm -3 "$C/files" "$C/built" > "$C/odd"
  files . | tee "$C/here" | grep -vE '^(Protocol|Prover|Direct|Chain|Dyadic|Floats|Mixed|Modular|Third|Gauge|Conform|Top|TopTwin|TopRooms|Certified|Emit|Present|Certs|Consts|Lots|Run|Native|Sets)(\.[A-Za-z][A-Za-z0-9_]*)*$' >> "$C/odd"
  [ ! -s "$C/odd" ] || bad "build: the compiled files aren't the Lean files, or a name is odd: $(why . "$C/odd")"
  sort -u out/read/taken | comm -12 - "$C/left" | comm -23 - <(sort -u out/read/built) > "$C/odd"; [ ! -s "$C/odd" ] || bad "build: from a part that doesn't list it: $(why . "$C/odd")"
  python3 -I tools/shown.py spec/STATEMENTS.html > "$C/page" 2>&1 && say "page: $(cat "$C/page")" || bad "page: $(why 'sources|build' "$C/page")"
fi
over=; [ $parts = 0 -a ! -s out/read/taken ] || over=", and up to $(comm -13 "$C/left" "$C/built" | wc -l) files from $parts parts, which it trusts ($(sort out/parts/*/how | uniq -c | xargs -L 1 | paste -sd\; | tr -cd '[:print:]'))"
say "build: $(grep -c '' "$C/built") files"; steps=build
export LEAN_PATH=$B:$C LEAN_SYSROOT=$S LEAN_NUM_THREADS=2 LEAN_STACK_SIZE_KB=2000000 C

if [[ ${1:-} != @(base|set) ]]; then   # A gap in a proof shows as the axiom sorryAx. The walks take in ../lean and ../proved/FV.
  ! files ../lean-spec{,/rust} | grep -vE '^((Statements|Theorems|Proofs|RustSpec|RustProofs)(\.[A-Za-z][A-Za-z0-9_]*)+|PageAxioms|[A-Z][a-z]*Check)$' || bad "text: a name is odd (above)"
  { cut -d' ' -f1 "$C/keys"; built ../{lean,proved}; } | grep -vE '^Aeneas(Meta)?(\.|$)' | sort -u > "$C/ours"
  "$S/bin/lean" --run tools/Imports.lean "$C/ours" | cut -f3 | tr ' ' '\n' | sort -u | comm -13 - "$C/ours" > "$C/roots"; one='^(Sets|Proofs|Theorems|PageAxioms|Rust|FV\.[^E]|Check)'   # one walk
  grep -E "$one" "$C/roots" | sed 's/^/import /' > "$C/Together.lean" && "$S/bin/lean" -R "$C" -o "$C"/Together.{o,}lean || bad "axioms: no joint root"
  roots="Together $(grep -vE "$one" "$C/roots")"
  xargs -P $n -n 1 bash -o pipefail -c 'LEAN_NUM_THREADS=8 "$0" --run ../lean/tools/Axioms.lean "$C/ours" $1 2>&1 | grep -avE "^(theorem|name) Sets\.\w+\.Run\." > "$C/axioms.$1"' "$S/bin/lean" <<< $roots; x=$?
  for a in $roots; do say "$(tail -n 1 "$C/axioms.$a" | cut -c1-200)"; done; [ $x = 0 ] || bad "axioms: one of these walks failed ($C/axioms.*)"
  of() { sed -nE "s/^($1) //p" "$C"/axioms.* | sort -u; }
  none() { cat > "$C/odd"; [ ! -s "$C/odd" ] || bad "$1: $(why . "$C/odd")"; }
  none "axioms: not loaded" < <(of module | comm -3 - "$C/ours")
  [ $# != 0 ] || none closed < <(xargs -P $n -n 1 sh -c '"$0" --run tools/Closed.lean "$C/here" $2 $1 > "$C/closed.$2" 2>&1 || echo "$2: $(head -n 1 "$C/closed.$2")"' "$S/bin/lean" "$sets" <<< "Emit Conform.Main Conform.Rooms $(printf 'Sets.%s.Closed ' $sets)" || echo xargs)
  [ $# != 0 ] || { "$S/bin/lean" --run tools/Back.lean > "$C/axioms.back" 2>&1 && say "$(tail -n 1 "$C/axioms.back")" || bad "back: $(why '^[^p]' "$C/axioms.back")"; }
  { built ../{lean,proved}; files ../lean-spec{,/rust}; } | grep -vE '^(Rust)?Proofs' | sort | comm -12 - "$C/ours" > "$C/doors"; "$S/bin/lean" --run tools/Doors.lean "$C/doors" > "$C/axioms.doors" || bad "axioms: doors"
  # Files with code that runs in the build.
  { of pin; grep -rlawE --include='*.lean' --exclude-dir=.lake 'run_(cmd|elab|meta|tac|conv)|include_str|#eval|#guard|eval%|(by_|command_|term_)?elab(_rules)?|macro(_rules)?|initialize|d?simproc(_decl)?|unsafe|syntax|[Tt]actic|delab|CSimp|Lean\.[A-Za-z]+|(open|namespace|import|export)( +[^ ]+)* +Lean|[A-Za-z]*(Core|Meta|Elab|Tactic|Macro)M' ../{readable,lean,lean-spec,proved/FV} | sed 's/^\.\../commands /'; } | sort -u > "$C/pinned"
  none "axioms: not as in tools/pinned.txt" < <(comm -$([ $# = 0 ] || echo 2)3 "$C/pinned" tools/pinned.txt)
  "$S/bin/lean" --run tools/Imports.lean tools/kept.txt | cut -f1 | sed 's/.*/takes & /' > "$C/kept" || bad "names: kept"; none "names: a statement names a proof" < <(grep -Ff "$C/kept" "$C/pinned")
  none "axioms: opaque, and not in a proof" < <(of opaque | comm -23 - <(sed -n 's/^opaque //p' "$C/pinned") | sed -E 's/\._(number|text)_[0-9]+$//' | sort -u | comm -23 - <(of theorem))
  none "axioms: compiled to other code without a proof, or unsafe" < <({ of swapped; of unsafe | grep -v '\._unsafe_rec$'; grep -rl --include='*.lean' --exclude-dir=.lake _unsafe_rec . ../lean-spec; } | tee "$C/untrusted" | grep -vxFf tools/untrusted.txt)
  # Each theorem of Theorems/ is listed, and what is listed or named in a text is there. Their names have a capital.
  listed() { sed -n 's/^#print axioms //p' "$@" | sort -u; }; rust=$(printf 'Statements.rustAcceptsOnly%s\n' WhatPasses BitsThatPass SameWeightsProofsThatPass); all=$(echo ../lean-spec/{PageAxioms,Proofs/Earlier/Theorems,Theorems/Kept}.lean)
  none "names: not listed" < <(grep -rE --include='*.lean' '^theorem ' ../lean-spec/{,Proofs/Earlier/}Theorems | sed -E 's,^[^:]*/Surface/[^:]*:theorem ,:theorem Surface.,; s/^[^:]*:theorem ([A-Za-z0-9_.]*).*/Statements.\1/' | sort | comm -23 - <(listed $all); listed $all | grep -E '^Statements\.(Surface\.)?[a-z0-9_]*$'; listed ${all#* } | grep Surface)
  none "names: no theorem" < <({ listed ${all##* }; echo "$rust"; grep -ohE '\b(TwoParty|Proved)(\.[A-Za-z_][A-Za-z0-9_]+)+' ../lean-spec/{README,CLAIMS}.md; [ $# != 0 ] || { listed $all; cat tools/tops.txt; }; } | sort -u | comm -23 - <(of theorem))
  none "names: no theorem of Theorems/Kept" < <({ grep -ohE '\[spec[a-z, ]*: [^]]*' ../lean/*.md | cut -d: -f2 | tr , '\n' | tr -d ' '; grep -ohE '(^|[^A-Za-z0-9_./])[a-z][a-z0-9]*[A-Z][A-Za-z0-9_]*' ../lean-spec/{README,CLAIMS}.md | sed 's/^[^a-z]//'; } |
    grep -vxE 'ePrint|arXiv|vLLM' | sed 's/^/Statements./' | sort -u | comm -23 - <({ listed ${all##* }; echo "$rust"; } | sort); grep -qE '\[spec[a-z, ]*: ' ../lean/*.md || echo none)
  none "names: not there" < <({ grep -ohE '\bKL(\.[A-Za-z_][A-Za-z0-9_]*)+' ../lean-spec/{README,CLAIMS}.md; [ $# != 0 ] || grep -ohE '\b(Readable|KL\.Shut)(\.[A-Za-z_][A-Za-z0-9_]*)+' README.md; } | sort -u | comm -23 - <(of 'theorem|name|opaque'))
  # The theorems state the same without their own imports of proofs (black boxes still load some), but one that is stated there.
  grep -E '^(Theorems\.|RustSpec\.Theorems$)' "$C/ours" | grep -vx Theorems.PublishedExpand > "$C/stated"
  none "statements: another reading without the proofs" < <(xargs -P $n -n 1 bash -c 'f=${1//.//}.lean; mkdir -p "$C/${f%/*}"; grep -shvE "^import (Rust)?Proofs\." ../lean-spec/{,rust/}$f > "$C/$f"
    "$0" -R "$C" -Ddebug.proofAsSorry=true -DautoImplicit=false $([[ $1 = T* ]] || echo -Dbackward.isDefEq.respectTransparency.types=false) -o "$C/$f.o" "$C/$f" > "$C/$f.log" && "$0" --run tools/Again.lean $1 "$C/$f.o"' "$S/bin/lean" < "$C/stated" 2>&1 | sort | comm -3 - <(sed 's/$/ #[]/' "$C/stated" | sort))
  say "axioms: $(of theorem | wc -l) theorems outside Sets/*/Run; $(of opaque | wc -l) opaque or partial definitions"; steps="text, build, axioms, names, statements"
fi

scripts=$(cat *.sh tools/*.{lean,py} Runs/*.py ../lean/tools/Axioms.lean | sha256sum | cut -c1-16); replay left; steps="$steps, replay of $(grep -c '' "$C/left") files, $how$over, on $v; scripts $scripts; sum of the sums $(sha256sum <<< "$told" | cut -c1-64)"
odd=$(find "${dirs[@]}" "$S/lib/lean" -name '*.olean*' -cnewer "$C/mark" 2> /dev/null); [ -z "$odd" ] || bad "build: written after the build: $(head -n 1 <<< "$odd")"
unset LEAN_PATH LEAN_SYSROOT; keys "$from" | cmp -s - "$C/keys" && [ "$(sums)" = "$told" ] || bad "text: files changed during the run"
if [ $# != 0 ]; then
  mkdir -p "out/parts/$part/files" && (cd .. && shopt -s nullglob && tr . / < "$C/left" | while read -r f; do
    printf '%s\n' {readable,lean-spec{,/rust}}/.lake/build/{lib/lean/$f.*,ir/$f.[c]{,.hash}}; done | xargs -r -d '\n' cp -a --parents -t "readable/out/parts/$part/files") &&
    echo "machine $(cksum <<< "$HOSTNAME" | cut -d' ' -f1), scripts $scripts, $how$([ $red = 0 ] || echo ', with failures')" > "out/parts/$part/how" && cp "$C/left.sums" "out/parts/$part/sums" || exit 1
  [ $red = 0 ] || bad "build: $(why '^(✖|error|build.sh)' "$C/build.log"); the rest is in out/parts/$part"
  echo "check.sh: part passed ($*): $steps: out/parts/$part; $((SECONDS / 60)) min"; exit
fi
sha256sum $(find {.,../lean-spec}/.lake/build/bin -type f -executable) spec/STATEMENTS.html
echo "check.sh: passed: page, $steps; ../lean and ../proved have checks of their own; closed: $closed; $((SECONDS / 60)) min"
