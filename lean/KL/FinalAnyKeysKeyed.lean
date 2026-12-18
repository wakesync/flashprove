-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalAnyKeysKeyed.lean: statements 1 to 3 for any number of setups on one pair of commitments, each with an index and seals of its own. After KL/FinalKeyed. -/
import KL.FinalKeyed
import KL.FinalAnyKeys
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal NNRat Classical
namespace Keys
variable {Name : Type} (keys : Keys Name)
def tagged : Modes (keys.Places × Tag) keys.Weights keys.Safeguard ℕ :=
  { (keys.setup keys.base).protocols with Name := ℕ, Proof := ProofFiles, batch m := (keys.setup m.1.1).tagged.batch (m.1.2, m.2) }
def sealing : Paths.Sealing keys.tagged where
  key m sealed := let own := (keys.setup m.1.1).sealing.key (m.1.2, m.2) sealed; ⟨own.name, own.shape, own.root, own.rounds⟩
  take m := (keys.setup m.1.1).sealing.take (m.1.2, m.2)
  make places := (keys.setup places.1).sealing.make places.2
/-- Each key has the form, the tag stands at one place in all, and keys with one frame of the index have one index. -/
def Formed : Prop := ∀ room, (keys.setup room).Formed ∧ (keys.files room).schedules.describe.length = (keys.files keys.base).schedules.describe.length ∧
  ∀ other, (keys.setup room).indexFrame = (keys.setup other).indexFrame → (keys.setup room).SameIndex (keys.setup other)
abbrev KeyedProof : Type := keys.sealing.Proof
abbrev KeyedProver : Type := let Randomness := keys.tagged.model.Randomness
  RandomizedOracleAlgorithm Randomness × (keys.Weights → Randomness → List Token → List Token → RandomizedOracleAlgorithm keys.KeyedProof)
end Keys
namespace Keys.Keyed
open Final.Keyed.Proof
variable {Name : Type} (keys : Keys Name) (formed : keys.Formed) (apart : keys.Apart)
namespace Proof
include formed apart
theorem kin : Kin keys.setup := by
  refine ⟨(formed · |>.1), fun i j => (formed i).2.1.trans (formed j).2.1.symm, fun i j e => ⟨?_, (formed i).2.2 j e⟩, _, Final.Keyed.Proof.alike _ (fun i j σ b => ?_) (Keys.Proof.apart apart)⟩
  · exact congrArg (·.labels) ((keys.alike i).programs.2.2.trans (keys.alike j).programs.2.2.symm)
  have a := (keys.alike i.1).programs; have a' := (keys.alike j.1).programs; have k := (keys.alike i.1).matrices; have k' := (keys.alike j.1).matrices
  have s : (keys.setup i.1).kernel.Shares (keys.setup j.1).kernel := Papers.shares ⟨a.1.trans a'.1.symm, a.2.1.trans a'.2.1.symm, a.2.2.trans a'.2.2.symm⟩ ⟨k.1.trans k'.1.symm, k.2.trans k'.2.symm⟩
    (Keys.Proof.kernel_is _) (Keys.Proof.kernel_is _) rfl fun g l _ => by cases g <;> cases l <;> rfl
  have unfed j : CommitKey.Unfed (keys.files j).schedules := fun x m => List.lookup_eq_none_iff.2 fun q u => by
    simpa using fun e : x = q.1 => grants_unfed _ (granting _ (keys.accepted j)) x m (e ▸ List.mem_map_of_mem u)
  have h : Tie.halfAt (keys.files i.1).schedules b = Tie.halfAt (keys.files j.1).schedules b := by cases b; exacts [a.1.trans a'.1.symm, a.2.1.trans a'.2.1.symm]
  have sizes := congrArg (fun h : Half => (h.code, h.longer, h.rows, h.tail, ([] : List ℕ))) h; have texts := congrArg (fun h : Half => (h.part, h.ties.at, (h.tries true).at, h.bound, h.frame)) h
  have draws l y : Draws (keys.setup i.1).kernel.toGround (keys.setup j.1).kernel.toGround (((Tie.halfAt (keys.files i.1).schedules b).tries l).at y).moves := by
    have := s.draws b l y; rw [h]; cases b <;> cases l <;> exact fun {_ _ _ _} a => this.1 a
  cases b
  · exact ⟨sizes, texts, Eq.refl Word.point, congrArg (fun h : Half => h.data.leaves h.part) h, fun l s => by have := @draws l s; cases l <;> exact @this⟩
  · exact ⟨sizes, texts, Eq.refl Word.point, Final.Proof.unfed_eq (unfed _) (unfed _) h, fun l s => by have := @draws l s; cases l <;> exact @this⟩
end Proof
end Keys.Keyed
end KL.Final
