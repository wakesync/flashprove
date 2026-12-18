-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/TieIds/Fam3.lean: places grow: what is Good at more places is Good at fewer (good_of_sub).
-/
import HashCoreProof.FS.Main
import HashCoreProof.Bin.Field
import HashCore.HashPts
import HashCoreProof.RS.List
import HashCoreProof.RS.Points
import HashCoreProof.Complete.Bytes
import VerifiableInference.SoundnessBindingAndZeroKnowledgeVariants
import HashCore.Md.Noise
import Theory.Cube2.Defs
import Theory.Thin.HzCover
import HashCoreProof.RS.Tight

set_option autoImplicit false

noncomputable section
open scoped Classical ENNReal

namespace HashCore.Game

variable (X : Bytes → List Dig)

/-- Places grow: what is Good at more places is Good at fewer. -/
theorem good_of_sub {P Q : Bytes → List Dig} (h : ∀ x, ∀ d ∈ P x, d ∈ Q x) : ∀ {L : Log}, Good Q L → Good P L := by
  have hp : ∀ x d, d ∈ places P x → d ∈ places Q x := by
    intro x d m
    have := h x d
    simp only [places, List.mem_cons, List.mem_append] at m ⊢
    tauto
  have hs : ∀ (L : Log) (d : Dig), d ∈ seen P L → d ∈ seen Q L := by
    intro L
    induction L with
    | nil => exact fun _ m => m
    | cons e L ih =>
      intro d m
      simp only [seen, Finset.mem_insert, Finset.mem_union, List.mem_toFinset] at m ⊢
      rcases m with m | m | m
      · exact .inl m
      · exact .inr (.inl (hp _ _ m))
      · exact .inr (.inr (ih _ m))
  intro L
  induction L with
  | nil => exact fun _ => trivial
  | cons e L ih =>
    intro c
    refine ⟨c.1, fun m => c.2.1 ?_, ih c.2.2⟩
    simp only [Finset.mem_union, List.mem_toFinset] at m ⊢
    exact m.elim (fun q => .inl (hp _ _ q)) (fun q => .inr (hs _ _ q))

end HashCore.Game
