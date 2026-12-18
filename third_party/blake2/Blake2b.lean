/-
   BLAKE2 reference source code package - reference C implementations

   Copyright 2012, Samuel Neves <sneves@dei.uc.pt>.  You may use this under the
   terms of the CC0, the OpenSSL Licence, or the Apache Public License 2.0, at
   your option.  The terms of these licenses can be found at:

   - CC0 1.0 Universal : http://creativecommons.org/publicdomain/zero/1.0
   - OpenSSL license   : https://www.openssl.org/source/license.html
   - Apache 2.0        : http://www.apache.org/licenses/LICENSE-2.0

   More information about the BLAKE2 hash function can be found at
   https://blake2.net.
-/

-- Adapted from the BLAKE2 reference source code package, blake2b-ref.c (as Qt 6.4.2 bundles it).
-- Licence: CC0 1.0, see LICENSE.
-- Modified by Anthropic PBC, December 2026, under the licence above: in Lean, without a key.
-- For client/Rule.lean.

namespace Rule

def blake2b_IV : Array UInt64 := #[
  0x6a09e667f3bcc908, 0xbb67ae8584caa73b,
  0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
  0x510e527fade682d1, 0x9b05688c2b3e6c1f,
  0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

def blake2b_sigma : Array (Array Nat) := #[
  #[  0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15 ],
  #[ 14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3 ],
  #[ 11,  8, 12,  0,  5,  2, 15, 13, 10, 14,  3,  6,  7,  1,  9,  4 ],
  #[  7,  9,  3,  1, 13, 12, 11, 14,  2,  6,  5, 10,  4,  0, 15,  8 ],
  #[  9,  0,  5,  7,  2,  4, 10, 15, 14,  1, 11, 12,  6,  8,  3, 13 ],
  #[  2, 12,  6, 10,  0, 11,  8,  3,  4, 13,  7,  5, 15, 14,  1,  9 ],
  #[ 12,  5,  1, 15, 14, 13,  4, 10,  0,  7,  6,  3,  9,  2,  8, 11 ],
  #[ 13, 11,  7, 14, 12,  1,  3,  9,  5,  0, 15,  4,  8,  6,  2, 10 ],
  #[  6, 15, 14,  9, 11,  3,  0,  8, 12,  2, 13,  7,  1,  4, 10,  5 ],
  #[ 10,  2,  8,  4,  7,  6,  1,  5, 15, 11,  9, 14,  3, 12, 13,  0 ],
  #[  0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15 ],
  #[ 14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3 ]]

def rotr64 (w c : UInt64) : UInt64 := w >>> c ||| w <<< (64 - c)

/-- a, b, c and d are places in v. -/
def G (m : Array UInt64) (r i a b c d : Nat) (v : Array UInt64) : Array UInt64 :=
  let v := v.set! a (v[a]! + v[b]! + m[blake2b_sigma[r]![2 * i + 0]!]!)
  let v := v.set! d (rotr64 (v[d]! ^^^ v[a]!) 32)
  let v := v.set! c (v[c]! + v[d]!)
  let v := v.set! b (rotr64 (v[b]! ^^^ v[c]!) 24)
  let v := v.set! a (v[a]! + v[b]! + m[blake2b_sigma[r]![2 * i + 1]!]!)
  let v := v.set! d (rotr64 (v[d]! ^^^ v[a]!) 16)
  let v := v.set! c (v[c]! + v[d]!)
  v.set! b (rotr64 (v[b]! ^^^ v[c]!) 63)

def ROUND (m v : Array UInt64) (r : Nat) : Array UInt64 :=
  v |> G m r 0  0  4  8 12
    |> G m r 1  1  5  9 13
    |> G m r 2  2  6 10 14
    |> G m r 3  3  7 11 15
    |> G m r 4  0  5 10 15
    |> G m r 5  1  6 11 12
    |> G m r 6  2  7  8 13
    |> G m r 7  3  4  9 14

def load64 (x : List UInt8) : UInt64 := ((x.take 8).foldr (fun (b : UInt8) w => 256 * w + b.toNat) 0).toUInt64

/-- BLAKE2b-512 of at most 128 bytes, as eight words. The parameters are digest_length 64, fanout 1, depth 1. -/
def blake (x : List UInt8) : Array UInt64 :=
  let h := blake2b_IV.modify 0 (· ^^^ load64 [64, 0, 1, 1])
  let m := (Array.range 16).map fun i => load64 (x.drop (8 * i))
  let (t0, f0) := (x.length.toUInt64, (-1 : UInt64))
  let v := h ++ (blake2b_IV.modify 4 (· ^^^ t0)).modify 6 (· ^^^ f0)
  let v := (List.range 12).foldl (ROUND m) v
  (Array.range 8).map fun i => h[i]! ^^^ v[i]! ^^^ v[i + 8]!

end Rule
