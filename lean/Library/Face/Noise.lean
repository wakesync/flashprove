-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. vLLM and Triton (Copyright contributors to the vLLM project; Copyright 2018-2020 Philippe Tillet; Copyright 2020-2022 OpenAI; Apache-2.0, MIT) for a part.
Face/Noise.lean: the sampling noise. A key, a position and a word give a 32-bit number, and plainNoise turns it
into a Gumbel value in units of 2^-bits: it folds the number below 2^31 and takes the mean of gumbel at the two ends of a range that holds it. The word with the largest logit plus noise is a sample at temperature 1 only if a logit
unit is 2^-bits nat, and then up to the roundings of gumbel and plainNoise and as far as the 32-bit numbers are uniform.
Only at a mode with classes, without price classes and without lists (Face/Reply's TakesTemperature) may a request name a temperature t / 256, t from 1 to 320,
beside its seed: the noise is then multiplied by it and rounded down, the logits stay as they are, and so do all numbers of a rule, which
count in logit units. Under the conditions above the word with the largest logit plus noise is then a sample at that temperature, up to
one more rounding of less than a logit unit, which is 256 / t units of 2^-bits in the noise's own scale.
A key has 32 bytes, and the 32-bit numbers are cut from BLAKE2b with a 64-byte digest of the key,
the position and the block of 16 words (hashedNumber). Nothing here says that these numbers are uniform.
The protocol's hash is the first 32 bytes of the same function, at inputs that are kept apart from these by moving some of them (Face/Hash). The top statements take it as a fixed function and the protocol's hash as a random oracle. Sources: vLLM, Triton (CREDITS.md, 7).
-/
import ThirdParty.BLAKE2.Blake2bRef

set_option autoImplicit false

namespace FlashProve

/-- The lists that a mode takes: the bits of a word, and the least and the most bits of a position. -/
structure ListShape where
  (wordBits least most : Nat)
  deriving DecidableEq

/-- The number 2 · (S + 2^256 · t) + 2^266 stands for the key S below 2^256 at the temperature t / 256, for t from 1 to 320. It is even, so it claims no class;
it is 2^266 or more, so it is no seed and no seed at a temperature; its highest bit is bit 266, and that of a list is a bit 96 + 32 k, so it is no list. -/
def IsKey (number : Nat) : Prop :=
  number % 2 = 0 ∧ number / 2 ^ 266 = 1 ∧ 1 ≤ number / 2 ^ 257 % 512 ∧ number / 2 ^ 257 % 512 ≤ 320

instance (number : Nat) : Decidable (IsKey number) := by unfold IsKey; infer_instance

/-- The key in such a number. -/
def keyIn (number : Nat) : Nat := number / 2 % 2 ^ 256

/-- 256 times its temperature. -/
def keyTemperature (number : Nat) : Nat := number / 2 ^ 257 % 512

/-- The key at the temperature t / 256, written for t from 1 to 320 and a key below 2^256; for other values it may be the number of another key at another temperature. -/
def keyAt (temperature key : Nat) : Nat := 2 * (key + 2 ^ 256 * temperature) + 2 ^ 266

/-- The 41 bytes that are hashed: the key in 32 bytes, the position in 4, the block in 4, each with its lowest byte first and cut to these bytes, and the byte 64. A key of 2^256 or more, or a position or block of 2^32 or more, has the bytes of a smaller one. -/
def keyInput (key position block : Nat) : List UInt8 :=
  let bytes (length n : Nat) : List UInt8 := (List.range length).map fun i => (n >>> (8 * i)).toUInt8
  bytes 32 key ++ bytes 4 position ++ bytes 4 block ++ [64]

/-- BLAKE2b of these bytes, with a 64-byte digest and without BLAKE2b's own key, in the plain definition that Face/Hash uses. The digest is read as a number, its lowest byte first. -/
def hashedBlock (key position block : Nat) : Nat :=
  (Run.Blake2b.Spec.blake2b #[] (keyInput key position block).toArray 64).toList.foldr (fun byte rest => byte.toNat + 256 * rest) 0

/-- Digit word mod 16, in base 2^32 from the lowest, of the value of f at the key, the position and the block word / 16. -/
def hashedNumberBy (f : Nat → Nat → Nat → Nat) (key position word : Nat) : Nat :=
  f key position (word / 16) / 2 ^ (32 * (word % 16)) % 2 ^ 32

/-- The 32-bit number of a key, a position and a word. -/
def hashedNumber (key position word : Nat) : Nat := hashedNumberBy hashedBlock key position word

/-- The 32-bit number of a position and a word, whatever the temperature. -/
def noiseNumber (number position word : Nat) : Nat := hashedNumber (keyIn number) position word

/-- The number of bits of n. -/
def bitLength (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

/-- y rounded to 24 significant bits, ties to even. -/
def roundTo24Bits (y : Nat) : Nat :=
  let unit := 2 ^ (bitLength y - 24)
  if unit < 2 * (y % unit) ∨ (unit = 2 * (y % unit) ∧ y / unit % 2 = 1) then (y / unit + 1) * unit else y / unit * unit

/-- The bits of the fraction of a binary logarithm, appended to the bits found so far, by repeated squaring of the mantissa. -/
def logarithmBits : Nat → Nat → Nat → Nat
  | 0, _, found => found
  | n + 1, mantissa, found =>
    let bit := mantissa ^ 2 / 2 ^ 127
    logarithmBits n (mantissa ^ 2 / 2 ^ (63 + bit)) (2 * found + bit)

/-- ln (2^k / y) in units of 2^-48. -/
def logarithmBelow (k y : Nat) : Nat :=
  let n := bitLength y - 1
  195103586505167 * (k * 2 ^ 48 - (n * 2 ^ 48 + logarithmBits 48 (y * 2 ^ (63 - n)) 0)) / 2 ^ 48

/-- -ln (-ln (1 - u)) + 5 ln 2 in units of 2^-48, for u about x / 2^31. -/
def gumbel (x : Nat) : Nat :=
  let u := max (roundTo24Bits (roundTo24Bits x * (2 ^ 24 - 1))) (2 ^ 24 - 1)
  if u < 2 ^ 39 then logarithmBelow 60 u else logarithmBelow 53 (logarithmBelow 55 (2 ^ 55 - u))

/-- The noise, in units of 2^-bits. The 32-bit number is folded to x below 2^31; all x in one half of that range whose distances
to its end have the same length and eleven leading bits get the mean of the values at the least and the largest of them. -/
def plainNoise (bits seed position word : Nat) : Nat :=
  let w := noiseNumber seed position word
  let x := if w < 2 ^ 31 then w else 2 ^ 32 - 1 - w
  let fromEnd (k : Nat) := if x < 2 ^ 30 then k else 2 ^ 31 - 1 - k
  let unit := 2 ^ (bitLength (fromEnd x) - 11)
  let least := fromEnd x / unit * unit
  (gumbel (fromEnd least) + gumbel (fromEnd (least + unit - 1))) / 2 / 2 ^ (48 - bits)

/-- The number 1 + 2 j + 2^64 · (1 + e), for j from 1 and below 2^63, claims the class j (Face/Classes); e is 0 for no noise, s + 1 for the seed, seed at a temperature, key or list s. Seeds, seeds at a temperature, keys and lists
claim none. -/
def claimIn (number : Nat) : Nat := if 2 ^ 64 ≤ number ∧ number % 2 = 1 then number % 2 ^ 64 / 2 else 0

/-- The seed, seed at a temperature, key or list under all the claims (a claim written over a claim hides it). -/
def unclaimed (number : Nat) : Option Nat :=
  if claimIn number = 0 then some number else if number / 2 ^ 64 = 1 then none else unclaimed (number / 2 ^ 64 - 2)
termination_by number
decreasing_by all_goals (unfold claimIn at *; split at * <;> omega)

/-- The number 2 · s + 2^65 · t stands for the seed s below 2^64 at the temperature t / 256, for t from 1 to 320 other than 256.
It is even, so it claims no class, and below 2^74, so it is no list: a list is 2^96 or more. -/
def IsTempered (number : Nat) : Prop :=
  number % 2 = 0 ∧ 1 ≤ number / 2 ^ 65 ∧ number / 2 ^ 65 ≤ 320 ∧ number / 2 ^ 65 ≠ 256

instance (number : Nat) : Decidable (IsTempered number) := by unfold IsTempered; infer_instance

/-- 256 times the temperature, of a seed or of a key; 256 for every other number. -/
def temperatureIn (number : Nat) : Nat :=
  if IsTempered number then number / 2 ^ 65 else if IsKey number then keyTemperature number else 256

/-- The seed under a temperature; every other number itself, a key with its temperature too. -/
def seedIn (number : Nat) : Nat := if IsTempered number then number % 2 ^ 65 / 2 else number

/-- The seed at the temperature t / 256, written for t from 1 to 320 and a seed below 2^64; for other values it may be the number of another seed at another temperature. -/
def tempered (temperature seed : Nat) : Nat := if temperature = 256 then seed else 2 * seed + 2 ^ 65 * temperature

/-- The number that stands for a key, or for a seed, at the temperature t / 256. -/
def seedCode (keys : Bool) (temperature seed : Nat) : Nat := if keys then keyAt temperature seed else tempered temperature seed

/-- The noise times the temperature, rounded down. -/
def temperedNoise (bits number position word : Nat) : Nat :=
  plainNoise bits (seedIn number) position word * temperatureIn number / 256

/-- The noise does not read the claim. -/
def noise (bits number position word : Nat) : Nat := (unclaimed number).elim 0 (temperedNoise bits · position word)

end FlashProve
