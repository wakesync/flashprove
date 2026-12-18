#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Builds the proved verifier by the compiler of ../rust-toolchain.toml, offline, with the same bytes in every folder and on every machine.
#   sh build.sh fetch             gets the compiler by rustup, and by cargo the crates under Rust's library
#   sh build.sh native|plain|wasm builds out/fv for this machine, with or without fast/, or out/fv.wasm. The exit code is 3 if a tool is missing
#   sh build.sh lower             builds out/lower by lake, on ../lean
#   sh build.sh sums              builds for all machines, and prints what SUMS must hold
#   sh build.sh test              runs the tests in Rust
#   sh build.sh sources           prints the sum that ties fv to lower (FV/Sources.lean)
set -eu; umask go-w
unset CDPATH
case $(uname -sm) in "Linux x86_64" | "Linux aarch64") ;; *) echo "MISSING: Linux on x86-64 or arm64. A page built there runs in browsers elsewhere." >&2; exit 3 ;; esac
cd "$(dirname "$0")"
pin=$(sed -n 's/^channel = "\(.*\)"$/\1/p' ../rust-toolchain.toml)
usual="$(cat flags) -C opt-level=3 -C codegen-units=1 -C strip=debuginfo -C linker=rust-lld"
web="-C no-vectorize-slp -C llvm-args=-disable-lsr -C llvm-args=-combiner-disabled -A warnings"
lanes="-Z crate-attr=feature(portable_simd)" wasm="-Z crate-attr=feature(simd_wasm64)"
export RUSTUP_AUTO_INSTALL=0 LC_ALL=C

sum() { sha256sum | cut -c1-64; }
missing() { echo "MISSING: $1. sh proved/build.sh fetch gets it." >&2; exit 3; }

crate() {  # each file's name in the crate, and its place
    for f in src/*.rs ../third_party/*/proved_*.rs; do name=${f##*/}; echo src/${name#proved_} $f; done | sort
}

lay() {  # FOLDER: the Rust as the compilers read it
    cp -r bin fast flags tests web "$1"
    mkdir "$1/src"
    crate | while read -r name f; do cp $f "$1/$name"; done
}

sources() {  # without the lines that are comments; the last file holds checksums of the definitions that it runs
    { echo flags; crate; printf 'FV/%s.lean\n' Lower/Note Lower/Twin Exe/Lower; } | while read -r name f; do
        echo $name $(sed -E '\%^ *(//|-- )%d; \%^/-.*-/$%d; \%^/-%,\%-/$%d' ${f:-$name} | sum)
    done | sum
}

compiler() {
    root=$(rustup run $pin rustc --print sysroot 2> /dev/null) && [ -d "$root/lib/rustlib/$1" ] || missing "Rust $pin with $1"
    unset LD_LIBRARY_PATH $(env | sed -n 's/^\(RUST[A-Z_]*\)=.*/\1/p')
}

library() (  # ROOT CRATES FOLDER: Rust ships no library for the browser's target, so the compiler at ROOT builds it from its sources
    own=$1/lib/rustlib/src/rust/library to=$3/lib/rustlib/wasm64-unknown-unknown/lib seen=
    mkdir -p "$to"
    while read -r name edition from features; do
        [ -d "$own/$from" ] && from=$own/$from || from=$(echo "$2/$from"-[0-9]*)
        STD_ENV_ARCH=wasm64 "$1/bin/rustc" "$from/src/lib.rs" --crate-name $name --crate-type rlib --edition $edition --sysroot "$3" $(cat web/flags) $web \
            -C opt-level=3 -C codegen-units=1 -C panic=abort -C metadata=library -Z force-unstable-if-unmarked --cap-lints allow --out-dir "$to" \
            --remap-path-prefix "$PWD=." --remap-path-prefix "$own=/rustc/library" --remap-path-prefix "$2=crates" $seen $features
        seen="$seen --extern $name"
    done << 'END'
core 2024 core
compiler_builtins 2024 compiler-builtins/compiler-builtins --cfg feature="compiler-builtins" --cfg feature="mem" --cfg feature="unstable-intrinsics" --cfg f16_enabled --cfg f128_enabled --cfg intrinsics_enabled --cfg arch_enabled --cfg optimizations_enabled
alloc 2024 alloc
cfg_if 2018 cfg-if
libc 2021 libc
dlmalloc 2021 dlmalloc
hashbrown 2021 hashbrown --cfg feature="nightly" --cfg feature="rustc-internal-api" --cfg feature="rustc-dep-of-std"
rustc_demangle 2015 rustc-demangle
std_detect 2024 std_detect
unwind 2024 unwind
panic_abort 2024 panic_abort
std 2024 std --cfg backtrace_in_libstd
END
)

narrow() {  # FILE
    [ -d "$root/lib/rustlib/$machine-unknown-linux-musl" ] || missing "Rust $pin for this machine"
    "$root/bin/rustc" web/narrow.rs $usual --target $machine-unknown-linux-musl
    ./narrow $1
}

compile() (  # KIND FILE [FLAGS, for a print of what the compiler reads]: web and each kind with flags in fast/ take three files there in place of those of src/, and the heap
    kind=$1 out=$PWD/$2 top=$PWD safe="-F unsafe-code" heap= print=${3-}
    from=$({ echo $pin $kind; sha256sum ../VERSION build.sh flags bin/* $(crate | cut -d' ' -f2) fast/* web/flags web/*.rs; sources; } | sum)
    [ -f "$out" ] && [ "$(cat "$out.from" 2> /dev/null)" = "$from $(sum < "$out")" ] && exit
    case $kind in web) target=src ;; *) target=${kind%-*}-unknown-linux-musl ;; esac
    compiler $target
    [ $kind != web ] || [ -d out/crates ] || missing out/crates
    export FV_SOURCES=$(sources) FV_BUILD="fv $(cat ../VERSION) for $kind, with$([ -f fast/$kind.flags -o $kind = web ] || echo out) fast/"
    mkdir -p "${out%/*}"
    mkdir "$out.$$"
    trap 'rm -r "$out.$$"' EXIT
    lay "$out.$$"
    cd "$out.$$"
    case $kind in
    web) cp fast/simd.rs fast/simd_clmul.rs fast/par.rs src; safe="$lanes $wasm" heap="--cfg fast $wasm"; library "$root" "$top/out/crates" root; set -- --sysroot root $(cat web/flags) $web ;;
    *-*) cp fast/simd.rs fast/simd_clmul.rs fast/par.rs src; safe="$lanes $(cat fast/$kind.flags)" heap="--cfg fast"; set -- --target $target ;;
    *) set -- --target $target ;;
    esac
    commit=$("$root/bin/rustc" -vV | sed -n 's/^commit-hash: //p')
    set -- $usual "$@" --remap-path-prefix "$PWD=." --remap-path-prefix "$root/lib/rustlib/src/rust=/rustc/$commit"
    "$root/bin/rustc" src/lib.rs --crate-name fv --crate-type rlib "$@" $safe
    if [ -n "$print" ]; then
        "$root/bin/rustc" src/lib.rs --crate-name fv --crate-type rlib "$@" $safe $print -o "$out.lib"
        "$root/bin/rustc" bin/main.rs --extern fv=libfv.rlib "$@" $heap $print -o "$out.main"
        exit
    fi
    "$root/bin/rustc" bin/main.rs --extern fv=libfv.rlib "$@" $heap -o made
    [ $kind != web ] || narrow made
    echo "$from $(sum < made)" > from
    mv -fT made "$out"
    mv -fT from "$out.from"
)

case ${1-} in lay | library) "$@"; exit ;; esac  # for translate.sh
machine=$(uname -m) runs= kinds="x86_64 x86_64-v3 x86_64-v4 aarch64 aarch64-aes"
if [ "${1-}" = read ]; then  # FLAGS FOLDER, for alike.sh
    jobs=
    for m in $kinds web; do compile $m $3/$m "$2" & jobs="$jobs $!"; done
    for job in $jobs; do wait $job; done
    exit
fi
for f in fast/$machine-*.flags; do  # the kinds that this machine runs, the best last
    for flag in $(sed 's/.*=//; s/[+,]/ /g; s/lzcnt/abm/; s/aes/aes pmull/' $f); do grep -qw $flag /proc/cpuinfo || continue 2; done
    runs="$runs $(basename $f .flags)"
done
for x in ${@:-help}; do
    case $x in
    fetch)
        rustup toolchain install $pin --profile minimal --no-self-update --component rust-src --target x86_64-unknown-linux-musl,aarch64-unknown-linux-musl
        to=$PWD/out/crates; cd /  # so that no settings in folders above count
        cargo +$pin vendor -q --locked --versioned-dirs --manifest-path "$(rustup run $pin rustc --print sysroot)/lib/rustlib/src/rust/library/Cargo.toml" "$to" > /dev/null
        cd "${to%/out/crates}" ;;
    native) best=$machine$runs; compile ${best##* } out/fv ;;
    plain) compile $machine out/fv ;;
    wasm) compile web out/fv.wasm ;;
    lower)
        lake --version > /dev/null || { echo "MISSING: Lean, by elan (../lean/README.md)." >&2; exit 3; }
        grep -qF $(sources) FV/Sources.lean || { echo "FV/Sources.lean doesn't hold what sh build.sh sources prints" >&2; exit 1; }
        ulimit -s unlimited 2> /dev/null || :
        lake build -q --log-level=error lower
        mkdir -p out
        cp --remove-destination .lake/build/bin/lower out/lower ;;
    sums)
        jobs=
        for m in $kinds; do compile $m out/sums/$m/fv >&2 & jobs="$jobs $!"; done
        compile web out/sums/fv.wasm >&2
        for job in $jobs; do wait $job; done
        (cd out/sums; sha256sum $(printf '%s/fv ' $kinds) fv.wasm) ;;
    test) (
        compiler $machine-unknown-linux-musl
        [ ! -d out/tests ] || rm -r out/tests
        mkdir -p out/tests
        lay out/tests
        cd out/tests
        set -- $usual --target $machine-unknown-linux-musl -A warnings
        "$root/bin/rustc" src/lib.rs --crate-name all --test -Z panic-abort-tests "$@"
        ./all -q
        for m in $runs; do
            "$root/bin/rustc" tests/same_simd.rs "$@" $lanes $(cat fast/$m.flags)
            ./same_simd
        done
        if [ -d ../crates ] && node -e 'navigator, process.getBuiltinModule("fs")' 2> /dev/null; then
            library "$root" ../crates root
            "$root/bin/rustc" tests/same_simd.rs $usual -A warnings --sysroot root $(cat web/flags) $web $lanes $wasm
            narrow same_simd.wasm
            node -e 'import("./web/run.mjs").then(async x => ({ code, cores } = await x.ask(fs.readFileSync("same_simd.wasm"), []), process.exit(code || +(cores != x.CORES))))'
            runs="$runs web"
        fi
        echo "fast/ was compared with src/ for:${runs:- none, as this machine runs none}" ) ;;
    sources) sources ;;
    *) sed -n '4,10s/^# //p' build.sh; exit 1 ;;
    esac
done
