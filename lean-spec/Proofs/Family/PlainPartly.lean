-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.PlainChecked
import Proofs.Further.Members

/-! Keys and members for descriptions whose provers have an extended proof bound only. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Family
open Statements Proofs.Pair Proofs.Core Proofs.Front Proofs.Tie
variable [intake : KL.Final.Intake] (pp : Given) (on) (l : List ℕ) (b : ProofBound) (u : ForBoth ℕ)

def Partly : Prop := ∃ d marks, flashProveExtendedProverCheck pp.description d marks = some b
abbrev extended {d marks} (k : flashProveExtendedProverCheck pp.description d marks = some b) (chosen := (⟨0, 0⟩ : ChosenProofBound)) (covered : b.Covers chosen ∧ chosen.batches ≤ 2 ^ 15 := by exact ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _⟩) :
    ExtendedParameters flashProveTranslator flashProveExtendedProverCheck := ⟨pp, d, marks, b, k, chosen, covered⟩

theorem serves_laid (laid : ∀ V, Is pp.description V → Further.Laid pp.spec V) (covers : flashProveChecker.coversKeys pp.spec pp.parameters pp.description) : Serves (bareOf pp on pp.parameters.lengths b u) := fun n m => by
  obtain ⟨V, c⟩ := chosen_of pp.toPublicParameters
  obtain ⟨key, m', rfl⟩ := List.mem_map.1 m
  obtain ⟨i, -, t⟩ := List.any_eq_true.1 (List.all_eq_true.1 covers key m')
  have t := tied_of c.is t
  have e := read_eq pp.passes t
  obtain ⟨_, _, _, read, tie⟩ := t
  obtain ⟨p, k⟩ := key_at V (.ofNat _ i)
  have laid := laid V c.is
  suffices ∀ I, I = bare pp.description V → ∃ p : I.iop.BatchLayout, ∀ M B r, classRelation.Holds pp.spec.resolvedText M B r → r.text.length + B.addedTokens < (key.field "length").number →
      let q := encode pp.spec.resolvedText r; I.iop.WellFormed (0 :: q.prompt) q.output ∧ I.iop.Admitted p [⟨q.prompt, q.output, 0⟩] from this _ c.bare
  rintro _ rfl
  refine ⟨p, fun M B r h short => k _ _ ((KL.Final.wellFormed_iff _ _ tie _ _).2 ?_)⟩
  obtain ⟨a, b, v⟩ := (holds_iff pp.passes).2 h
  obtain ⟨b, -⟩ := (served_constraints _).1 b
  have := Key.serves _ read tie (e ▸ Pair.plain pp.passes) (M := M) (blocks := [B]) (r := r.1) (bits := r.2)
    (fun M m => let ⟨w, ⟨M', u, z, _⟩, _⟩ := Further.serves pp.passes c.is laid (e ▸ m); ⟨(weightsIn V w).at _, M', by rw [weights_eq, e]; exact u, by
      have k := opened_at pp.passes c.is w; cases k.1.symm.trans u; exact e ▸ k.2.1, e ▸ z⟩)
    (fun m => let ⟨g, z⟩ := laid.2 _ (e ▸ m); ⟨(V.safeguardEquiv g).at _, by rw [safeguard_eq, e]; exact z⟩)
    (e ▸ (served_model _).1 a) (e ▸ b) (e ▸ (valid_in pp.passes b).1 v) (by simpa using short)
  rw [e] at this; exact this

theorem serves_partly (k : Partly pp b) (covers : flashProveChecker.coversKeys pp.spec pp.parameters pp.description) : Serves (bareOf pp on pp.parameters.lengths b u) :=
  let ⟨_, _, k⟩ := k; serves_laid pp on b u (Further.extended (extended pp b k)) covers

theorem members_partly (k : Partly pp b) {whole} (no : ¬ whole) : Members (bareOf pp on l b u) whole := by
  obtain ⟨_, _, k⟩ := k
  obtain ⟨-, -, ⟨⟨g₀⟩, _, -, w₀, -⟩, -⟩ := Proved.extendedProversExist (extended pp b k)
  have sets g : classRelation.AreConstraints pp.spec.resolvedText (tensorReaders.constraints pp.spec.resolvedText (pp.bare.safeguard g)) := sets_iff.1 ((members pp).2 g)
  have e M B (k : classRelation.AreConstraints pp.spec.resolvedText B) : specRelation.IsValid pp.spec.served M ⟨B, []⟩ = classRelation.IsValid pp.spec.resolvedText M B := funext fun _ => propext (Family.valid_iff pp.passes k)
  refine ⟨⟨fun w => (served_model _).1 ((members pp).1 w), sets⟩, fun M m => ?_, ⟨(w₀, g₀)⟩, (absurd · no)⟩
  obtain ⟨w, a, v⟩ := Further.commitAllMembers.2.2 (extended pp b k) M ((served_model _).2 m)
  refine ⟨w, a, ?_, fun B o => ?_⟩
  · obtain ⟨_, z, -⟩ := v _ (sets_iff.2 (sets g₀))
    rw [served_text] at z; exact z
  · obtain ⟨g, -, z⟩ := v ⟨B, []⟩ (sets_iff.2 o)
    exact ⟨g, (e M B o).symm.trans (z.trans (e _ _ (sets g)))⟩
end Proofs.Family
