-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the one-time proofs hand to a batch. -/
import FV.Given
import KL.PathsKlv
namespace FV.Head
open KL KL.Klv FlashProve.Compiler

def half (k : Kept) (safeguard : Bool) : Half := if safeguard then k.papers.guard else k.papers.model
/-- The link that a head's bytes stand for. -/
def link (k : Kept) (safeguard : Bool) (head : Bytes) : Link ℕ := let part := (half k safeguard).committed safeguard
  ⟨head.take 96, [(part.copy.1, part.copy.2, (head.drop 96).take 32)], (head.drop 128, [])⟩
/-- One half of Kept.heads. -/
def checked (k : Kept) (safeguard plain : Bool) (c : VerifiableInference.Commitment) (proof : ByteArray) (later : Option ByteArray) (names : ByteArray) : Option (Link ℕ) :=
  let T := k.papers; let h := half k safeguard; let I := if safeguard then T.index else {}
  let first := once T false I h (if safeguard then k.guard else k.model)
  if plain then File.link (Hash.blake true) (Hash.drawn true) (h.committed safeguard) first c proof names h.roots
  else File.linked (Hash.blake true) (Hash.drawn true) (h.committed safeguard) (if safeguard then "link2" else "link") first
    (tied T false I h true (if safeguard then k.guardLink else k.link)) c proof later names h.roots

theorem heads_eq (k : Kept) (c c' f later plain) : k.heads false c c' f later plain =
    (checked k false plain c f.weights later.1 f.names).bind fun x => (checked k true plain c' f.guardWeights later.2 f.guardNames).map (x, ·) := rfl
end FV.Head
