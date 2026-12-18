-- BLAKE2 reference source code package. Copyright 2012, Samuel Neves.
-- third_party/blake2/NOTICE has the package's heads in full.
/- blake_ref::g1 and g2, on words. Adapted from G of blake2b-ref.c, in halves as in blake2b-round.h, of the BLAKE2 reference source code package.
   Licence: CC0 1.0, see third_party/blake2/LICENSE. Modified by Anthropic, December 2026 (written as a definition on words, with the rotations as arguments). Changes are under this file's licence. -/
import HashCore.Hash64
open Run.Blake2b (Quad rotr64)

def FV.Blake.halfG (p q s a b c d : UInt64) : Quad :=
  let a := a + b + s; let d := rotr64 (d ^^^ a) p; let c := c + d; ⟨a, rotr64 (b ^^^ c) q, c, d⟩
