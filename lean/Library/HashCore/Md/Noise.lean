-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. vLLM and Triton (Copyright contributors to the vLLM project; Copyright 2018-2020 Philippe Tillet; Copyright 2020-2022 OpenAI; Apache-2.0, MIT) for a part.
HashCore/Md/Noise.lean: the table TG, TN with the unit ns (TN = floor(TG / 2^(48 - ns))), the slot of a word
and the word W from BLAKE2b.
-/
import HashCore.Md.Arith
import HashCore.Grade.Tag
import HashCore.Hash64
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace HashCore.Md

/-- y rounded to 24 significant bits, ties to even; y itself if y is below 2^24. -/
def r24 (y : Nat) : Nat :=
  let k := bitlength y - 24
  let q := y / 2 ^ k
  let twice := 2 * (y % 2 ^ k)
  if k = 0 then y
  else if 2 ^ k < twice ∨ (twice = 2 ^ k ∧ q % 2 = 1) then (q + 1) * 2 ^ k
  else q * 2 ^ k

/-- The bits of a binary logarithm's fraction, highest first, appended to f, from the mantissa w. -/
def blogBits : Nat → Nat → Nat → Nat
  | 0, _, f => f
  | n + 1, w, f =>
    let t := w ^ 2
    let b := t / 2 ^ 127
    blogBits n (t / 2 ^ (63 + b)) (2 * f + b)

/-- blog(y) = n 2^48 + f: the binary logarithm of y, for y from 1 to 2^64 - 1, in units of 2^-48. -/
def blog (y : Nat) : Nat :=
  let n := bitlength y - 1
  n * 2 ^ 48 + blogBits 48 (y * 2 ^ (63 - n)) 0

/-- ln2(y): y times ln 2, rounded down. -/
def ln2 (y : Nat) : Nat := 195103586505167 * y / 2 ^ 48

/-- gu(x): -ln(-ln(1 - u)) + 5 ln 2 in units of 2^-48, for u about x / 2^31. -/
def gu (x : Nat) : Nat :=
  let u := max (r24 (r24 x * (2 ^ 24 - 1))) (2 ^ 24 - 1)
  if u < 2 ^ 39 then ln2 (60 * 2 ^ 48 - blog u)
  else ln2 (53 * 2 ^ 48 - blog (ln2 (55 * 2 ^ 48 - blog (2 ^ 55 - u))))

/-- The least and the largest k that the slot's rule gives to e and m, if there are any. -/
def kRange (e m : Nat) : Option (Nat × Nat) :=
  if e = 0 then (if m = 0 then some (0, 0) else none)
  else if e ≤ 11 then
    (if m % 2 ^ (11 - e) = 0 then
      let k := 2 ^ (e - 1) + m / 2 ^ (11 - e)
      some (k, k)
    else none)
  else if e ≤ 30 then
    let k := 2 ^ (e - 1) + m * 2 ^ (e - 11)
    some (k, k + 2 ^ (e - 11) - 1)
  else none

/-- The least and the largest x that the slot's rule sends to a slot, if there are any. x is k on side 0
and 2^31 - 1 - k on side 1. -/
def xRange (slot : Nat) : Option (Nat × Nat) :=
  (kRange (slot / 2 ^ 10 % 2 ^ 5) (slot % 2 ^ 10)).map fun r =>
    if slot / 2 ^ 15 = 0 then r else (2 ^ 31 - 1 - r.2, 2 ^ 31 - 1 - r.1)

/-- TG[slot]: the mean of gu at the two ends of the slot, rounded down; 0 for a slot that no x reaches
and outside the 65,536 entries. -/
def TG (slot : Nat) : Nat :=
  if slot < 2 ^ 16 then
    match xRange slot with
    | some (a, b) => (gu a + gu b) / 2
    | none => 0
  else 0

/-- TN[slot] = floor(TG[slot] / 2^(48 - ns)). -/
def TN (ns slot : Nat) : Nat := TG slot / 2 ^ (48 - ns)

/-- TG, its entries kept once made. -/
noncomputable def tgTab : Tab Nat := Tab.memo (2 ^ 16) TG

/-- TN from the cached TG; equal to TN. -/
noncomputable def TNc (ns slot : Nat) : Nat := tgTab.get slot / 2 ^ (48 - ns)

/-- The slot of a word W. -/
def noiseSlot (W : Nat) : Nat :=
  let x := if W < 2 ^ 31 then W else 2 ^ 32 - 1 - W
  let side := if 2 ^ 30 ≤ x then 1 else 0
  let k := if side = 1 then 2 ^ 31 - 1 - x else x
  let e := bitlength k
  2 ^ 15 * side + 2 ^ 10 * e + 2 ^ 11 * k / 2 ^ e % 2 ^ 10

/-- What BLAKE2b with a 64-byte digest hashes for sixteen words' noise: the key's 32 bytes, u32 pos, u32 (v div 16), the byte 64. 41 bytes, one block. -/
def keyInput (S pos b : Nat) : Bytes := le 32 S ++ le 4 pos ++ le 4 b ++ [64]

/-- W(S, pos, v), the u32 number v mod 16, little-endian, of that digest. A public function: no program asks it of the oracle. -/
def hw (S pos v : Nat) : Nat := wide32 (blake2b64 (keyInput S pos (v / 16))) (v % 16)

theorem TNc_eq (ns slot : Nat) : TNc ns slot = TN ns slot := by simp [TNc, tgTab, TN]

end HashCore.Md
