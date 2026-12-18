-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Behind root A, with a number that rides beside the descent's terms. -/
import Direct.RunStage
noncomputable section
namespace Readable.Direct
open Stand List
attribute [local instance] strictWalk
variable [Setting] {A B : Prop} {d d₁ : Descent.V} {w w₁ : All} {γ : Ghost} {β : Type} {r : F}
structure Astride (r : F) (γ : Ghost) (w₁ : All) (d₁ : Descent.V) (A : Prop) (d : Descent.V) (w : All) : Prop where
  (near : d₁.Near d) (fine : d.Fine) (serving : ∀ n, ∀ q ∈ d.commitments n, Serves' (γ.θ n) q γ.μ γ.Ω w₁.2)
  firm : Ground γ w₁ A d.readings w fun θ => d.owed θ + r
theorem astride_zero : Astride 0 γ w₁ d₁ A d w ↔ Inside γ w₁ d₁ A d w :=
  ⟨fun h => { h with firm := h.firm.mono id (add_zero _).symm }, fun h => { h with firm := h.firm.mono id (add_zero _) }⟩
namespace Astride
variable (h : Astride r γ w₁ d₁ A d w)
include h
theorem mono (g : A → B) : Astride r γ w₁ d₁ B d w := { h with firm := h.firm.mono g rfl }
theorem stands : StandsOn (Ground γ w₁ A) d w (fun _ => r) ∧ ∀ B, Taking (Ground γ w₁ B) d :=
  have t B : Taking (Ground γ w₁ B) d := ⟨fun n q m => (h.serving n q m).takes, fun n q m => (h.serving n q m).tiles⟩
  ⟨⟨h.fine, t _, h.firm.mono id (add_comm ..)⟩, t⟩
theorem next {d' w'} (n : d.Near d') (s : StandsOn (Ground γ w₁ B) d' w' fun _ => r) : Astride r γ w₁ d₁ B d' w' :=
  ⟨h.near.trans n, s.1, (near_same n).1 ▸ h.serving, s.2.2.mono id (add_comm ..)⟩
theorem anew : ∃ γ' : Ghost, γ.Later w₁ γ' w ∧ γ'.Fine w ∧ Astride r γ' w d A d w := by
  obtain ⟨γ', l, f, a⟩ := h.firm; have e := l.same.1
  exact ⟨γ', l, f, .refl, h.fine, fun n q m => e ▸ (h.serving n q m).past l.low.past, γ', .refl, f, e ▸ a⟩
theorem liftO {m : OV β} {P : β → Oracles.V → State → Prop} (spec : ∀ μ, Spec m μ w.2.o w.2.s 0 0 fun b _ => P b) :
    Goes (StateT.lift (fromO m)) d w fun b d' w' => d' = d ∧ P b w'.2.o w'.2.s ∧ Astride r γ w₁ d₁ A d w' :=
  .lift (wp_mono (h.firm.step (G := fun _ => True) (r' := fun _ θ => d.owed θ + r) fun γ' _ f => wp_mono (f.spec (spec γ'.μ) (d.owed γ.θ + r))
    fun _ _ ⟨_, _, _, e, p, k⟩ => ⟨(e ▸ p : P _ _ _), _, by simpa using k⟩) fun _ _ q => ⟨rfl, q.1, { h with firm := q.2.mono And.left rfl }⟩)
theorem descend {rules ways} [Fact (KeepsValue ways)] (good : ∀ a ∈ rules, a.Sound) :
    Goes (descend.V rules [] #[] ways) d w fun _ d' w' => d'.shared = [] ∧ Astride r γ w₁ d₁ (A ∧ ∀ a ∈ rules, a.Zero γ.θ) d' w' := by
  by_cases all : ∀ a ∈ rules, a.Zero γ.θ
  · exact (goes_descend (Ground.floor nofun) good (forall_mem_nil _) (fun _ _ k => (k.ne rfl).elim) (fun _ _ _ _ => Ground.joins fun a _ => a) h.stands.1).mono
      fun _ _ _ q => ⟨q.2.2, (h.next q.1 q.2.1).mono (⟨·, all⟩)⟩
  exact (goes_descend_fails (I' := Ground γ w₁ False) (θ := γ.θ) (Ground.floor id) (Ground.floor nofun) (Ground.floor id) good (forall_mem_nil _)
    (fun _ _ k => (k.ne rfl).elim) (fun _ => ⟨Ground.joins fun a _ => a, Ground.joins fun a _ => a, fun ne => Ground.joins fun _ => ne⟩)
    (.inl (by simpa using all)) (h.stands.2 _) (h.mono fun _ => trivial).stands.1).mono fun _ _ _ q => ⟨q.2.2, (h.next q.1 q.2.1).mono False.elim⟩
theorem close {n} : Goes (closeRows.V n) d w fun _ d' w' => d = d' ∧ Astride r γ w₁ d₁ A d w' := by
  unfold closeRows.V; goes
  rcases m : d.commitments[n]? with _ | q | q | q <;>
    first | exact .fail | exact .lift (wp_mono ((h.serving n _ m).closes h.firm) fun _ _ u => ⟨rfl, { h with firm := u }⟩)
end Astride
end Readable.Direct
