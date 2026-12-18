-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalAnyKeysBrought.lean: statement 22 for any keys on one commitment to the weights. Each proof brings the bytes of its files, so the keys needn't be apart. After KL/FinalSetsAny. -/
import KL.FinalAnyKeys
import KL.FinalAny
noncomputable section
namespace KL.Final.Keys
open KL.Klv KL.Main KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable {Name : Type} (keys : Keys Name)
/-- The files of a key, with any bytes in the places that hold digests. -/
structure Brought {Name : Type} (keys : Keys Name) extends Picked where
  key : Name
  isKey : setup = keys.setup key
variable {keys} in
def Weights.under (weights : keys.Weights) (brought : keys.Brought) : brought.files.Weights := let own : brought.setup.Weights := brought.isKey ▸ weights.at brought.key; own
/-- **One extractor**: the weights that 22 extracts under some bytes for some key. -/
def sealedExtractor (commitment : Commitment) (log : QueryLog) : Option keys.Weights :=
  if found : ∃ weights : keys.Weights, ∃ picked : Picked, (∃ key, picked.setup = keys.setup key) ∧ weights.1 ∈ (picked.weights commitment log).map (·.1) then some found.choose else none
variable {keys} in
theorem Proof.picked (x : keys.Brought) {c log w} (m : w ∈ x.weights c log) : ∃ v, keys.sealedExtractor c log = .some v ∧ w = v.under x ∧ ∀ p o, x.files.ValidOutput w p o → keys.ValidOutput v p o := by
  obtain ⟨⟨_, _⟩, i, e⟩ := x; cases e
  have e := (keys.alike i).secrets (keys.settings i) false false
  have found : ∃ weights : keys.Weights, ∃ y : Picked, (∃ key, y.setup = keys.setup key) ∧ weights.1 ∈ (y.weights c log).map (·.1) :=
    ⟨⟨w.1, (congrArg (clip · _) e.1.1).symm.trans w.2.1, (congrFun e.2.1 _).mp w.2.2⟩, _, ⟨i, rfl⟩, congrArg _ m⟩
  obtain ⟨y, -, u⟩ := found.choose_spec; obtain ⟨w', u, z⟩ := Option.map_eq_some_iff.1 u
  have same : w = found.choose.at i := Subtype.ext ((anyFiles_oneClaim _ y w m w' u).2.1.trans z)
  exact ⟨_, dif_pos found, same, fun p o v => valid (i := i) (same ▸ v)⟩
end KL.Final.Keys
