// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Whether the processor has what the flags in this folder turn on. It is compiled without them.

#[cfg(target_arch = "x86_64")]
pub fn fits(build: &str) -> bool {
    macro_rules! has { ($($x:tt)*) => { $(std::arch::is_x86_feature_detected!($x))&&* } }
    has!("avx2" "bmi1" "bmi2" "lzcnt" "movbe" "popcnt" "pclmulqdq")
        && (build.contains("-v3") || has!("fma" "f16c" "avx512f" "avx512cd" "avx512dq" "avx512bw" "avx512vl"))
}

#[cfg(target_arch = "aarch64")]
pub fn fits(_: &str) -> bool {
    std::arch::is_aarch64_feature_detected!("aes")
}
