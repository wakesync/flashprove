#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Builds the programs in Rust by the pinned compiler alone, offline, with the same bytes in every folder and on every machine.
#   ./build.sh fetch                          gets the compiler by rustup, and what parts need beside it; nothing else here uses the network
#   ./build.sh proved|road|wasm|verifier ...   builds what has changed. A client needs the first two. The exit code is 3 if the compiler is missing. A plain build by proved/build.sh stays plain
#   ./build.sh sums                           builds for all machines, and prints what SUMS must hold
#   ./build.sh test                           runs the tests in Rust
# It calls rustc itself, so no setting of cargo's has a say in a build. The flags match Cargo.toml.
set -eu; umask go-w
unset CDPATH
case $(uname -sm) in "Linux x86_64" | "Linux aarch64") ;; *) echo "MISSING: Linux on x86-64 or arm64. A page built there runs in browsers elsewhere." >&2; exit 3 ;; esac
cd "$(dirname "$0")"
pin=$(sed -n 's/^channel = "\(.*\)"$/\1/p' rust-toolchain.toml)
usual="--edition 2024 -C opt-level=3 -C overflow-checks=on -C panic=abort -C codegen-units=1 -C strip=debuginfo -C linker=rust-lld"
wide="-C target-feature=+pclmulqdq -C target-cpu=x86-64"
web="-C llvm-args=-disable-lsr -C llvm-args=-combiner-disabled -C link-arg=--initial-memory=536870912 -C link-arg=--max-memory=2147483648"
export CARGO_PKG_VERSION="$(cat VERSION)" RUSTUP_AUTO_INSTALL=0

sum() { sha256sum | cut -c1-64; }

compile() (  # NAME TARGET FILE [FLAGS]
    name=$1 target=$2 out=$PWD/$3; shift 3
    case $name in verifier) cd verifier; set -- "$@" -C no-vectorize-slp ;; *) cd client ;; esac
    [ ! -d src/chain ] || set -- "$@" --cfg 'feature="chain"'
    from=$({ echo $pin $target $usual "$@" $CARGO_PKG_VERSION; find src ../client/kits.txt ../client/src/road/labelled.txt ../third_party/*/*.rs -type f | LC_ALL=C sort | xargs sha256sum; } | sum)
    [ -f "$out" ] && [ "$(cat "$out.from" 2> /dev/null)" = "$from $(sum < "$out")" ] && exit
    root=$(rustup run $pin rustc --print sysroot 2> /dev/null) && [ -d "$root/lib/rustlib/$target" ] || {
        echo "MISSING: Rust $pin for $target. ./build.sh fetch gets it." >&2
        exit 3
    }
    unset LD_LIBRARY_PATH $(env | sed -n 's/^\(RUST[A-Z_]*\)=.*/\1/p')
    commit=$("$root/bin/rustc" -vV | sed -n 's/^commit-hash: //p')
    mkdir -p "${out%/*}"
    mkdir "$out.$$"
    [ $name = road ] && main=src/road/main.rs || main=src/main.rs
    "$root/bin/rustc" $main --crate-name $name --target $target $usual "$@" -o "$out.$$/$name" \
        --remap-path-prefix "$PWD=." --remap-path-prefix "$root/lib/rustlib/src/rust=/rustc/$commit"
    echo "$from $(sum < "$out.$$/$name")" > "$out.$$/from"
    mv -fT "$out.$$/$name" "$out"
    mv -fT "$out.$$/from" "$out.from"
    rmdir "$out.$$"
)

part() {  # NAME MACHINE [FOLDER]
    case $1.$2 in
    wasm.*)
        [ $# = 3 ] || rm -f client/road.wasm
        compile road wasm32-wasip1-threads ${3-client/target/web}/road.wasm $web -C lto=off
        [ $# != 3 ] || return 0
        sh proved/build.sh wasm
        mkdir -p client/out
        cp --remove-destination proved/out/fv.wasm proved/programs.sums proved/web/*.mjs client/out
        sh proved/unpack.sh client/out
        cp client/target/web/road.wasm client ;;
    proved.*)
        sh proved/unpack.sh proved/out
        sh proved/build.sh $(proved/out/fv --version 2> /dev/null | grep -q without && echo plain || echo native) ;;
    test.*)
        for x in road verifier; do
            compile $x ${2%-v?}-unknown-linux-musl out/rust/$x --test -Z panic-abort-tests $(case $x.$2 in verifier.*-v?) echo $wide-${2#*-}; esac)
            out/rust/$x -q
        done ;;
    road.*) compile $1 ${2%-v?}-unknown-linux-musl ${3-client/target/release}/$1 ;;
    verifier.x86_64-v?) compile $1 x86_64-unknown-linux-musl ${3-verifier/target/release}/$1 $wide-${2#*-} ;;
    verifier.*) compile $1 $2-unknown-linux-musl ${3-verifier/target/release}/$1 ;;
    *) sed -n '4,8s/^# //p' build.sh; exit 1 ;;
    esac
}

together() {  # runs each line as a call of part, side by side
    jobs= code=0
    while read -r words; do part $words & jobs="$jobs $!"; done
    for job in $jobs; do wait $job || code=$?; done
    return $code
}

if [ "$*" = fetch ]; then
    rustup toolchain install $pin --profile minimal --no-self-update --target x86_64-unknown-linux-musl,aarch64-unknown-linux-musl,wasm32-wasip1-threads
    sh proved/build.sh fetch
elif [ "$*" = sums ]; then
    { echo wasm all out/sums; for m in x86_64 aarch64; do for x in road verifier; do echo $x $m out/sums/$m; done; done
      for m in x86_64-v3 x86_64-v4; do echo verifier $m out/sums/$m; done; } | together >&2
    sh proved/build.sh sums
    cd out/sums; sha256sum x86_64/road x86_64/verifier x86_64-v3/verifier x86_64-v4/verifier aarch64/road aarch64/verifier road.wasm
else
    machine=$(uname -m)
    has() { for flag; do grep -qw $flag /proc/cpuinfo || return; done; }
    ! has avx2 bmi1 bmi2 fma abm movbe f16c pclmulqdq || { has avx512f avx512bw avx512cd avx512dq avx512vl && machine=$machine-v4 || machine=$machine-v3; }
    for x in ${@:-help}; do echo $x $machine; done | together
fi
