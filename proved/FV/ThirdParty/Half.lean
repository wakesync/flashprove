-- Copyright (c) 2019, Google Inc. (gcm_nohw.c)
-- Copyright (c) 2016 Thomas Pornin (ghash_ctmul.c)
/- clmul_soft::half, on numbers.
   Adapted from the 32-bit form of gcm_nohw.c in BoringSSL (Android 14) and from ghash_ctmul.c in BearSSL 0.6.
   Licences: ISC and MIT, see third_party/boringssl/LICENSE. Modified by Anthropic, December 2026 (written as a definition on numbers). Changes are under this file's licences. -/
def FV.Carryless.half (a b : Nat) : Nat :=
  let t (i j : Nat) := (a &&& 0x11111111 <<< i) * (b &&& 0x11111111 <<< j) % 2 ^ 64
  let row (j k l m : Nat) := (t 0 j ^^^ t 1 k ^^^ t 2 l ^^^ t 3 m) &&& 0x1111111111111111 <<< j
  row 0 3 2 1 ^^^ row 1 0 3 2 ^^^ row 2 1 0 3 ^^^ row 3 2 1 0
