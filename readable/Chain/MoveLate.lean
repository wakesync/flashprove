-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sum-checks ahead of a late descent. -/
import Modular.Lead
import Modular.FloorMove
import Protocol.Chain.Carry
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod
twinM Chain.checksSoFar Chain.moveLate
variable [Setting] {G : List F} {E E' : List (ℕ × Rider)} {θ : Tabs F} {c : F}
theorem aged_append : aged G (E ++ E') θ = aged G E θ + aged G E' θ := by simp [aged]
variable [Walk] {R : List ℕ} {J : List F → Order} {first r r' : Rider} {d : Descent.V} {w : W} {lucky : Prop}
/-- With riders E by age, and r from after the last sum-check. -/
def Ahead (R : List ℕ) (J : List F → Order) (first : Rider) (G : List F) (E : List (ℕ × Rider)) (d : Descent.V) (w : W) (r : Rider) : Prop :=
  (∀ e ∈ E, e.1 ≤ G.length) ∧ d.Aged R G ∧ StandsOn (J G) d w fun θ => d.aged G first θ + aged G E θ + r θ
namespace Ahead
theorem congr (h : Ahead R J first G E d w r) (e : ∀ θ, r θ = r' θ) : Ahead R J first G E d w r' := funext e ▸ h
theorem bank (h : Ahead R J first G E d w fun θ => r θ + r' θ) : Ahead R J first G (E ++ [(G.length, r)]) d w r' :=
  ⟨List.forall_mem_append.2 ⟨h.1, by simp⟩, h.2.1, h.2.2.congr fun θ => by simp [aged, add_assoc]⟩
theorem make {β} {m : V β} {P Q} (A : Aging R J lucky) (h : Ahead R J first G E d w r) (k : Makes m P)
    (g : ∀ b w', P b → Ahead R J first G E d w' r → Q b d w') : Goes (StateT.lift (fromP m)) d w Q :=
  (A.floor G).make k h.2.2 fun b w' p s => g b w' p ⟨h.1, h.2.1, s⟩
/-- A step that takes x. -/
theorem adds {m x} (k : Adds (J G) m x) (h : Ahead R J first G E d w fun θ => r θ + x θ) :
    Goes m d w fun _ d' w' => (d'.sources = d.sources ∧ d'.vectors = d.vectors) ∧ Ahead R J first G E d' w' r :=
  (k d w _ (h.2.2.congr fun _ => (add_assoc ..).symm)).mono <| by
    rintro _ _ _ ⟨⟨_, _, _, _, rfl⟩, s⟩; exact ⟨⟨rfl, rfl⟩, h.1, ⟨h.2.1.1, h.2.1.2, h.2.1.3⟩, s⟩
theorem count {Q} (A : Aging R J lucky) (h : Ahead R J first G E d w r) (g : ∀ w', Ahead R J first G E d w' r → Q G.length d w') :
    Goes (StateT.lift (fromP Chain.checksSoFar.V)) d w Q := by
  refine .lift (Walk.bind (m := fromP V.lateFactors) (f := fun x => pure (x.elim 0 List.length)) (Walk.mono (A.ages h.2.2.2.2) ?_))
  rintro _ w' ⟨⟨l, rfl, rfl⟩, s⟩; exact Walk.pure (by simpa using g w' ⟨h.1, h.2.1, h.2.2.1, trivial, s⟩)
/-- The hint, and the sum-check. -/
theorem move {ss : List Summand.V} {y : ℕ → Operands} (A : Aging R J lucky) (plain : ∀ s ∈ ss, s.veilsAll = false)
    (reads : ∀ n i θ θ', (∀ j ∈ R, θ j = θ' j) → y n i θ = y n i θ') (h : Ahead R J first G E d w (totals ss y)) :
    Goes (StateT.lift (fromP (V.operands y))) d w fun _ d₁ w₁ => Goes (Chain.moveLate.V ss) d₁ w₁ fun left d' w' =>
      (d'.sources = d.sources ∧ d'.vectors = d.vectors) ∧ (∃ D n, List.Forall₂ (Leaves' D n) ss left) ∧
      ∃ c, Ahead R J first (gained G c) E d' w' (rests ss left y) := by
  obtain ⟨le, old, s⟩ := h
  have := A.move (N := Unit) (r := fun θ => d.aged G first θ + d.owed θ + aged G E θ) [] 0 plain reads
    (same_rider s.2.2 fun θ => by simp only [totals]; ring)
  refine .lift (Walk.mono this fun _ w q => .bind (.lift (Walk.mono q ?_)))
  rintro x w ⟨D, left, -, c, s'⟩
  refine (goes_age (r := fun θ => aged (gained G c) E θ + rests ss x.left y θ) A old s.1
    (same_rider s' fun θ => by simp only [aged_gained le, rests]; ring)).then fun _ _ _ ⟨e, a, s⟩ => .pure
      ⟨e.symm, ⟨D, _, left⟩, c, fun z m => (le z m).trans (by simp [gained]), a, s.congr fun _ => (add_assoc ..).symm⟩
end Ahead
end Readable.Direct.Mod
