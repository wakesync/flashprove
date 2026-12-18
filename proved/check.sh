#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# bash check.sh fetch [CHECKOUT]   gets Aeneas's Lean library by git (or from a checkout of the pinned commit), patches it into out/aeneas, tests its sum, and gets Charon's Rust
# bash check.sh [THREADS]          checks this folder offline: text, translation, its match with the builds, proofs, axioms, replay in Lean's kernel, tests, sums of the builds
# bash check.sh proofs [THREADS]   the same without Charon and Aeneas: FV/Gen is then taken as it is (Charon's Rust is still needed)
# bash check.sh read               prints what a person has to read
# Last line "check.sh: passed: .." and exit code 0; "check.sh: FAILED: .." and 1; 3 if a tool is missing. Logs: out/check/. It writes in out, .lake and ../lean/.lake.
# Trusted: these scripts; Lean; the compiled files of Mathlib and ../lean, which ../lean/tools/check.sh checks; an earlier .lake/build (the last line says so).
set -u -o pipefail; export LC_ALL=C; unset CDPATH
from=$(realpath "${2:-.}"); cd "$(dirname "$0")" && . ./pins || exit 3
bad() { echo "check.sh: FAILED: $*"; exit 1; }
say() { echo "$((SECONDS / 60)) min  $*"; }
library() { (cd out/aeneas && find . ! -type d | sort | xargs sha256sum | sha256sum | cut -c1-64); }

if [ "${1:-}" = fetch ]; then
  if [ $# = 1 ]; then
    from=$PWD/out/checkout
    git init -q "$from" && git -C "$from" fetch -q --depth 1 https://github.com/AeneasVerif/aeneas $aeneas && git -C "$from" checkout -q $aeneas || bad "fetch: git"
  fi
  [ ! -d out/aeneas ] || rm -r out/aeneas
  mkdir -p out/aeneas && cp -r "$from"/backends/lean/Aeneas{,Meta}{,.lean} "$from/LICENSE.md" out/aeneas && patch -s -p1 -d out/aeneas < ../third_party/aeneas/aeneas.patch || bad "fetch: patch"
  [ $(library) = $library ] || bad "fetch: the library's sum is $(library), not that of pins"
  rustup toolchain install $charon_rust --profile minimal --no-self-update --component rust-src > /dev/null || bad "fetch: rustup"
  echo "check.sh: fetched"; exit
fi
if [ "${1:-}" = read ]; then
  tail -n +1 FV/{Top*,Given,Lower,Lower/{Digits,Judge,Note,Twin},Exe/Lower,Sound/Note,Gen/FunsExternal}.lean *.lean src/{byte_io,files,kind,lib,par,simd,simd_clmul}.rs ../third_party/*/proved_clmul_soft.rs bin/* fast/* web/{flags,*.rs,run.mjs} flags pins lake* {alike,build,check,translate}.sh *.awk names.txt
  for f in $(find FV -type f | sort); do   # what could change the reading of another file
    grep -HE '\b(syntax|notation3?|infix[lr]?|prefix|postfix|instance|d?simproc\w*|export|unif_hint|default_instance|attribute|coe|csimp|binder_predicate|(declare|register)_\w+|\w+_elab)\b' $f
    awk '/(^|[^A-Za-z_])(macro|macro_rules|elab[A-Za-z_0-9]*)([^A-Za-z_]|$)/ {on = 1; from = NR} /^ *$/ && NR > from + 12 {on = 0} on {print FILENAME ": " $0}' $f   # 12 lines, and on to an empty one
  done; exit 0
fi
steps="text, translation"; [ "${1:-}" != proofs ] || { steps="text (NOT the translation)"; shift; }
free=$(awk '/^(MemAvailable|SwapFree):/ {s += $2} END {print int(s / 4000000) + 1}' /proc/meminfo) n=$(nproc)
n=${1:-$((n < free ? n : free))}; [[ $n =~ ^[1-9][0-9]*$ && $# -le 1 ]] || { sed -n '4,9p' check.sh; exit 3; }
for v in LEAN_PATH LEAN_SYSROOT LEAN_CC LAKE_ARTIFACT_CACHE; do [ -z "${!v:-}" ] || { echo "MISSING: $v must be unset"; exit 3; }; done
[ -d out/aeneas ] || { echo "MISSING: out/aeneas. bash check.sh fetch gets it."; exit 3; }
v=$(lean --version) && [[ $v = *"version $(sed 's/.*:v//' lean-toolchain),"* ]] || { echo "MISSING: the Lean of lean-toolchain, by elan"; exit 3; }
how="built from nothing"; [ ! -e .lake/build ] || how="on an earlier build in .lake/build, which it trusts"
C=out/check; mkdir -p $C
all() { sha256sum $(find . ../third_party \( -path ./.lake -o -path ./out \) -prune -o -type f -print | sort) | sha256sum; library; bash ../lean/tools/check.sh sum; }
begun=$(all)

# text. That lower accepts is seen by running compiled code, which has to be the code of the theorem. rustc and Charon have to read src/ alike.
[ $(library) = $library ] || bad "text: out/aeneas hasn't the sum of pins"
cmp -s lean-toolchain ../lean/lean-toolchain && [ ! -e lakefile.lean ] && [ ! -e .lake/package-overrides.json ] || bad "text: Lake would follow other settings"
grep -qF "\"$(sh build.sh sources)\"" FV/Sources.lean || bad "text: FV/Sources.lean doesn't hold what sh build.sh sources prints"
lean=$(tail -n 1 <<< "$begun"); grep -qF "$lean" ../lean/README.md || bad "text: ../lean has the sum $lean, which its README.md doesn't tell"
grep -qF "$lean" README.md || lean="$lean (NOT the one that README.md names)"
both=$(sha256sum flags src/* ../third_party/*/proved_* FV/Gen/* | sha256sum | cut -c1-64); [ $both = $translated ] || bad "text: the crate and FV/Gen have the sum $both, not that of pins"
none() { [ -z "$2" ] || bad "text: $1: $(head -n 3 <<< "$2")"; }
none "a link" "$(find . ../third_party out/aeneas .lake \( -path ./out -o -path ./.lake \) -prune -o -type l -print 2> /dev/null)"
none "lower imports other files than its own" "$(grep -rhE '^ *((public|meta) +)*import +(all +)?(FV|Aeneas)' FV/{Val,Prog,Lower,Sources}.lean FV/{Op,Lower,Exe} 2>&1 | grep -vE '^import FV\.(Val|Prog|Lower|Sources|(Op|Lower)\.\w+)$')"
none "in the Lean" "$(grep -rnE '\b(unsafe\w*|implemented_by|extern|(builtin_)?initialize|native_decide|bv_decide|skipKernelTC|computed_field|run_(cmd|meta|elab|tac|conv)|\w+_elab|d?simproc\w*|add\w*(Decl|Compile)\w*|compileDecls?|(modify|set)Env)\b|_(unsafe_rec|impl)\b|#eval|: command =>' FV 2>&1)"
tools='\b(Lean|E?IO|BaseIO|autoParam|\w*[Aa]esop\w*|Qq|T?Syntax|(Tactic|Meta|Core|Macro|Simp|\w*Elab)M)\b'
none "Lean's own tools, in a file that isn't read" "$(grep -rnE "$tools" FV 2>&1 | sed -E 's/\bLean\.Order\b//g' | grep -E "^grep|$tools" |
  grep -vE '^FV/(Top\w*|Given|Sound/Note|Lower|Lower/(Digits|Judge|Note|Twin)|Exe/Lower)\.lean:|^[^:]+:[0-9]+:(open Lean( Meta Elab Tactic)? in|/-[^/]* -/)$')"
none "an attribute in the Lean" "$(grep -rhozE '(@|\battribute\b)[[:space:]]*\[[^]]*]|\battribute\b' FV 2>&1 | tr '\0\n' '\n ' |
  grep -vxE '(@|attribute )\[((, )?(local |-)?(always_inline|csimp|discriminant isize|global_simps|inline|instance|irreducible|macro_inline|reducible|rust_loop(_body)?|rust_trait "[a-zA-Z:]+"|simps?|step(_simps)?))+]')"
none "in the Rust" "$(grep -rnE '\bcfg(_attr|_select)?\b|debug_assert|catch_unwind|global_allocator|no_mangle|\b(include(_str|_bytes)?|(option_)?env|Drop|extern|static|macro\w*)\b|/\*|[^ -~]|\[\s*path\b|\b(charon|aeneas)\s*::|#!' src ../third_party/*/proved_* fast/simd* 2>&1 |
  grep -vE '^[^:]+:[0-9]+:#\[cfg\(test\)\] #\[path = "\.\./tests/\w+\.rs"\] mod tests;$|^fast/simd\w*\.rs:[0-9]+:#\[cfg\((not\()?target_arch = "\w+"\)+\]$|^src/kind\.rs:')"
none "an attribute" "$(grep -rhoE '#[^]]*]?' src ../third_party/*/proved_* 2>&1 | grep -vxE '#\[(cfg\(test\)|path = "\.\./tests/\w+\.rs"|cold|inline(\((always|never)\))?|derive\(Clone, Copy\)|repr\((transparent|align\([0-9]+\))\))]')"
none "a module in a file" "$(grep -rnE '\bmod\b' src ../third_party/*/proved_* 2>&1 | grep -vE '^[^:]+:[0-9]+: *//|^src/lib\.rs:[0-9]+:pub mod \w+;$|^[^:]+:[0-9]+:#\[cfg\(test\)\] #\[path = "\.\./tests/\w+\.rs"\] mod tests;$')"
none "a string that may go on in the next line" "$(grep -rnE '"' src ../third_party/*/proved_* 2>&1 | grep -vE '^[^:]+:[0-9]+:( *//|[^"\\]*("[^"\\]*"[^"\\]*)+$)'; grep -rnF "'\"" src ../third_party/*/proved_*)"
none "a name that is passed on" "$(grep -rnE '\buse\b|\bpub(\([^)]*\))? *(//.*)?$' src ../third_party/*/proved_* 2>&1 | grep -vE '^[^:]+:[0-9]+:( *//|use [^/;]*;$)')"
none "a trait of Rust's library" "$(grep -rnE '\b(Clone|(Partial)?(Eq|Ord)|\w*Iterator|Extend|(Try)?(From|Into)|Default|To(Owned|String)|As(Ref|Mut)|(Into)?Future)\b' src ../third_party/*/proved_* 2>&1 | grep -vE '^[^:]+:[0-9]+: *(//|#\[derive\(Clone, Copy\)\]$)')"
none "a path into Rust's library" "$(grep -rhoE '\b(std|core|alloc)\b(::\w+)*' src ../third_party/*/proved_* 2>&1 | grep -vxE 'std::(mem::replace|ops)')$(grep -rhE '\bstd::ops\b' src ../third_party/*/proved_* | grep -vxE 'use std::ops::\{((Add|Mul|Neg|Sub)(, )?)+\};')"
none "what fast/ replaces calls files that aren't read" "$(grep -hoE '\b(crate|super)\b(::\w+)?' src/{byte_io,par,simd,simd_clmul}.rs ../third_party/*/proved_clmul_soft.rs 2>&1 | grep -vxE 'crate::(byte_io|clmul_soft)')"
none "in src/kind.rs" "$(grep -vxE '|//.*|#\[inline\(always\)\]|pub fn \w+\(\) -> bool \{ !?cfg!\((target_\w+ = "\w+"|any\(target_\w+ = "\w+"(, target_\w+ = "\w+")*\))\) \}' src/kind.rs 2>&1)"
[ "$(cat flags)" = "--edition=2024 -Coverflow-checks=on -Cdebug-assertions=off -Cpanic=abort" ] || bad "text: flags"
none "a build's own flag could undo flags" "$(cat */*flags 2>&1 | xargs -n 1 | grep -vE '^(--target|-Ctarget-feature|-Cstrip|-Clink-arg)=')"
grep -qF $(bash check.sh read | sha256sum | cut -c1-64) README.md || bad "text: README.md doesn't tell the sum of what bash check.sh read prints"
say "text: $v"

if [[ $steps != *NOT* ]]; then
  sh translate.sh > $C/translation.log 2>&1 || { x=$?; tail -n 20 $C/translation.log; [ $x != 3 ] || exit 3; bad "translation"; }
  say "translation"
fi
sh alike.sh > $C/alike.log 2>&1 || { x=$?; tail -n 24 $C/alike.log; [ $x != 3 ] || exit 3; bad "alike"; }
say "$(tail -n 1 $C/alike.log)"; called=$(cat out/alike/called); steps="$steps, builds read alike"

ulimit -s unlimited 2> /dev/null
LEAN_NUM_THREADS=$n lake build > $C/build.log 2>&1 && ! grep -aq PANIC $C/build.log || bad "proofs: $(grep -aE -m 2 '^(✖|error)|PANIC' $C/build.log | cut -c1-200) ($C/build.log)"
names() { (cd "$1" && find . -name "*.$2") | sed "s|^\./||; s/\.$2\$//; s|/|.|g" | sort; }
names .lake/build/lib/lean olean > $C/modules
names FV lean | sed 's/^/FV./' | cmp -s - <(grep '^FV\.' $C/modules) || bad "proofs: the compiled files aren't the Lean files"
say "proofs: $(grep -c '' $C/modules) files"
for x in walk replay; do
  lake env lean --run Final.lean $x $(cat $C/modules) > $C/$x.log 2>&1 && grep -q ^$x $C/$x.log || bad "$x: $(head -n 9 $C/$x.log)"
  say "$(cat $C/$x.log)"
done

sh build.sh test > $C/test.log 2>&1 || { x=$?; tail $C/test.log; [ $x != 3 ] || exit 3; bad "tests"; }
say "tests; $(tail -n 1 $C/test.log)"
[ ! -d out/sums ] || rm -r out/sums
sh build.sh lower sums > $C/sums || bad "builds"
frame() { grep -qaP "\x23\x80{4}\x00.{0,9}\x42$1" <(tr '\n' '\t' < out/sums/fv.wasm); }   # the stack's pointer less a number; web/run.mjs paints 2^18 bytes
frame '[\x00-\x3f]\x7d' && ! frame '[\x80-\xff]{2}[\x10-\xff]' || bad "builds: a frame of fv.wasm may pass the paint"
cat $C/sums; builds="builds (NO ../SUMS to compare)"
[ ! -e ../SUMS ] || { builds=builds; [ $(grep -cxFf ../SUMS $C/sums) = $(grep -c '' $C/sums) ] || bad "builds: not all are in ../SUMS"; }
if [ -d stored ]; then   # the stored toy, and another file in its proof's place, through the builds that run here
  E=../examples/stored; G=$E/given; set -- $(grep -oE '\w{64}' $E/ids); P=stored/$(sed -n 's/.* plan stored - //p' programs.sums); builds="$builds, a toy on"
  wasm() { node -e 'const w = process.argv.slice(1), all = [...w.map(x => x.split("=")[1]), ...w[1] ? fs.readdirSync(w[1]).map(x => w[1] + "/" + x) : []];
    import("./web/run.mjs").then(async x => process.exit((await x.ask(fs.readFileSync("out/sums/fv.wasm"), w, new Map(all.map(y => [y, y])))).code))' -- "$@"; }
  for f in out/sums/$(uname -m)*/fv wasm; do
    if [ $f = wasm ]; then node -e 'navigator, process.getBuiltinModule("fs")'; else $f --version; fi > /dev/null 2>&1 || continue
    try() { $f verify $P plan=$(b2sum $P/plan | cut -c1-64) toy=yes gid=$1 id=$2 weights=$G/keep/weights.proof names=$G/keep/weights.names gweights=$G/keep/safeguard.proof \
      gnames=$G/keep/safeguard.names re{ceip,ques}ts=$G/receipts batch=$3 > $C/toy.log 2>&1; echo $?; }
    [ $(try $1 $2 $G/proof)$(try $1 $2 $G/keep/weights.proof) = 51 ] || bad "builds: $f on the stored toy"
    builds="$builds $(basename ${f%/fv})"
  done
fi
[ "$(all)" = "$begun" ] && [ "$(cat out/alike/called)" = "$called" ] || bad "text: the sources changed during the run"
echo "check.sh: passed: $steps, proofs, axioms, replay, tests, $builds; $how; ../lean $lean; $((SECONDS / 60)) min"
