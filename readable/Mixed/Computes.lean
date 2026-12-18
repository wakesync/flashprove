-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the function of a batch with all kinds declares is what its rules say. After Floats/Computes. -/
import Floats.Computes
import Mixed.Scheduled
noncomputable section
namespace Readable.Direct.Dy.Mixed
open KL KL.Spec List Readable.Bfloat Bfloat KL.Bf16
attribute [local instance] used
variable [Setting] [Unclassed] [M : Readable.Mixed] [S : Blends]
variable (b : Branch) (met kept : Spec.World → Prop) (G : Model.Output.V → Prop) (T : Said)
/-- With the weights of Θ, under the number first, the plans are met just if the rules hold. -/
structure Renders (first : ℕ) (s : Sites.V) (plans : List Plan.V) (w g : Tensors) (Θ : Tabs F) : Prop where
  grids : Grids first s.all Θ
  sound : (∀ y ∈ s.all, ∃ x ∈ plans, y ∈ x.sites) → (∀ x ∈ plans, x.Met Θ false) → ServesIf met b w g (T.All plans Θ)
  honest : ∀ S a, S a → ServesIf kept b w g S → ∃ Θ', Tame Θ' ∧ (∀ i ∉ ids (closings plans), Θ' i = Θ i) ∧
    (∀ y ∈ closings plans, ∃ P, Θ' y.id = y.toGrid.fill P) ∧ (∀ x ∈ plans, x.Met Θ' true) ∧ (∀ a ∈ s.named, a.carried → a.Short Θ') ∧
    (∀ a, S a → T.All plans Θ' a) ∧ Homes s.all w Θ'
/-- Behind the declarations of all weights. -/
def Computes (m : XV (List Table.V × List Plan.V)) : Prop := ∀ filed named r n, Filed filed ⟨[], #[], [], [], []⟩ r n → named ⊆ r.weights →
  Gives (m ⟨#[], [], [], [⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩], [], [], [], named⟩ r) n fun y n' => Scheduled n y.1.1.2 y.1.2 y.2 n' ∧ n ≤ n' ∧
    (∃ more, y.1.2.named = more ++ named ∧ ∀ a ∈ more, a.carried ∧ ¬a.kind matches .weight ..) ∧
    (∀ t ∈ y.1.1.2.flatMap fun x => x.ahead ++ x.behind, t.paged = none) ∧ (∀ o ∈ outputs y.1.1.2, G o) ∧
    ∀ w g Θ, Tame Θ → Stocks filed Θ w g → mix.Format (Readable.Mixed.weightsIn w) →
      Renders b met kept T n y.1.2 y.1.1.2 (Readable.Mixed.weightsIn w) (guardIn g) Θ
def function.V : XV (List Table.V × List Plan.V) := StateT.lift (StateT.lift seatings.V) >>= fun y => schedule.V y.1 (layer.V y.2)
omit [Unclassed] in
theorem den_function {ω} : den ω (function (@Readable.Mixed.layer _)) function.V := by unfold function function.V; twinD
theorem blend_late : Readable.Mixed.blend.late = mix.late ∧ Readable.Mixed.blend.more = mix.more := by
  rw [Readable.Mixed.blend, Mix.Sizes.laid, if_pos S.mix]; exact ⟨rfl, rfl⟩
/-- **The function's stages are the rules of all kinds.** -/
theorem computes (fit : Readable.Mixed.Fit ∧ guardFits) (even : Readable.Mixed.Even) (data : Coherent mix.late.data)
    (all : M.unshown = [] ∧ M.terms.prompted = none) : Computes mix.late.toBranch (mix.exact.Met mix.late.longData)
    (Roll.Beyond mix.late mix.more) (·.Good [Model.card]) (·.True [Model.card]) function.V := fun filed named r n f m => by
  have short : Roll.Plainly Roll.short mix.late.toBranch.rules := Roll.Float.short_rules (X := whole)
  refine (makes_seatings (L := alone') (by simp [S.flat]) n).bind ?_
  rintro ⟨_, U⟩ _ le ⟨⟨P, A⟩, q⟩; rw [if_neg (by simp [S.flat])] at q; cases q
  refine (gives_schedule data all P A f (f.shapes fit even) (by rw [f.plain]; exact ⟨rfl, rfl⟩) le (by exact fun _ => nofun) ⟨rfl, rfl, rfl, m⟩).mono fun _ _ le' h => ?_
  obtain ⟨a, ⟨more, e, o⟩, u, v⟩ := h.scheduled
  refine ⟨a, le.trans le', ⟨more, e, fun a i => (o a i).imp_right fun ⟨_, k⟩ => by simp [k]⟩, u, v, fun w g Θ t s F => ?_⟩
  have k := f.lodged fit even s F
  refine ⟨h.grids data k, (h.serves data k short · t), fun _ _ some v => ?_⟩
  obtain ⟨Θ', off, on, met, small, said, homed⟩ := h.fulfils data k short v some
  have t' := t.filled off fun y i => ⟨(a.tables y i).1, on y i, let ⟨x, j, l⟩ := mem_flatMap.1 i; (met x j).1 y l⟩
  refine ⟨Θ', t', off, on, met, fun y i j => Slight.short (small y i fun l => ?_), said, homed t'⟩
  obtain ⟨_, -, _, _, -, s⟩ := f.each y (m l); simp [s.plain] at j
end Readable.Direct.Dy.Mixed
