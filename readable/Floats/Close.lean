-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The closing of a late claim, for soundness. -/
import Floats.Spell
import Floats.Astride
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset
variable [Setting]
local notation "c" => cardCount
open Stand
attribute [local instance] strictWalk
variable {γ γ₀ : Ghost} {w w₀ : All} {d d₀ : Descent.V} {A B : Prop}
theorem wp_lateRows (h : γ.Fine w) {t u} : wp (lateRows.V t u) w fun z w' => ∃ γ', (∀ r, γ.Step w r γ' w' r) ∧
    z.entry = id ∧ z.shape = [c, t.J1, t.J2, Table.rows.V t] ∧ γ'.μ z.key = t.slab.read c u γ.θ ∧
    w'.1.onU = w.1.onU ∧ (∀ id y, w'.1.Has id y → id = t.id ∨ w.1.Has id y) ∧ w'.2.s.Fixed z.key := by
  refine wp_bind (wp_fromP (wp_bind (wp_pure (wp_then (wp_newSecret h.low.o.state.1) fun z s ⟨g, shape, entry, odd, low, high⟩ => wp_pure ?_))))
  let μ := Function.update γ.μ z.key (t.slab.read c u γ.θ)
  have new : ¬w.2.s.Fixed z.key := fun m => m.1.not_ge low
  have k : Keeps γ.μ w.2.s μ s := (g.toKeeps _).update new _
  have step r := h.stepP (r := r) (a := 0) (b := 0) (P := True) g k (fun k e => Function.update_of_ne (by rw [Nat.even_iff] at e; omega) ..)
    fun e => ⟨by rwa [g.worth, h.low.o.state.1.worth k, Pi.zero_apply, add_zero] at e, trivial⟩
  have fixed : s.Fixed z.key := ⟨high, fun m => (h.low.o.pending _ (g.pending ▸ m)).2.not_ge low⟩
  refine wp_then (wp_keep (step 0).fine rfl ⟨⟨entry, odd, fixed, shape⟩, Function.update_self ..⟩
    fun id y m e => new (e ▸ (h.rows id y m).2.1.z.2.2.1)) fun _ w' ⟨a, e, has⟩ => wp_pure ⟨_, fun r =>
      ((step r).trans (a _)).cast (add_zero r).symm (add_zero r).symm fun _ => trivial, entry, shape, Function.update_self .., by rw [e]; rfl,
      fun id y m => ((has id y).1 m).symm.imp_left And.left, by rw [e]; exact fixed⟩
/-- Since (γ₀, w₀), with new row values on these tables. -/
def Vaulted (γ₀ : Ghost) (w₀ : All) (opens : ℕ → Prop) (P : Prop) (w : All) (r : Load) : Prop :=
  Ground γ₀ w₀ P [] w (r · γ₀.μ) ∧ w.1.onU = w₀.1.onU ∧ ∀ i y, w.1.Has i y → opens i ∨ w₀.1.Has i y
theorem Vaulted.spec {β opens} {m : OV β} {r taken : Load} {left : β → Load} {Q : β → Prop} (h : Vaulted γ₀ w₀ opens A w fun θ μ => r θ μ + taken θ μ)
    (a : ∀ γ, γ₀.Later w₀ γ w → Spec m γ.μ w.2.o w.2.s (taken γ₀.θ γ₀.μ) (fun b _ => left b γ₀.θ γ₀.μ) fun b _ _ _ => Q b) :
    wp (fromO m) w fun b w' => Q b ∧ Vaulted γ₀ w₀ opens A w' fun θ μ => r θ μ + left b θ μ :=
  let ⟨⟨γ, g⟩, z⟩ := h; wp_mono (g.2.1.spec (a γ g.1) _) fun _ _ ⟨_, _, _, e, q, k⟩ => ⟨q, .next g k, e ▸ z⟩
def Vault.sound (γ₀ : Ghost) (w₀ : All) (opens : ℕ → Prop) : Vault where
  I := Vaulted γ₀ w₀ opens
  θ := γ₀.θ
  μ := γ₀.μ
  Old := w₀.2.s.Fixed
  Opens := opens
  Given _ := True
  mono h g := ⟨h.1.mono (g strictly) rfl, h.2⟩
  hence _ _ := trivial
  swap _ e h := ⟨h.1.imp fun _ q => ⟨q.1, q.2.1, fun x y => q.2.2.1 (by simpa only [e _ _ y] using x), q.2.2.2⟩, h.2⟩
  gains δ m e h := wp_fromP (wp_mono (m _ h.1.state) fun b _ q => ⟨q.1, h.1.gains q.2 fun _ l _ => by
    rw [e b _ _ fun k f => (l.low.keeps k f).2, sub_add_cancel], h.2⟩)
  joins := fun {_ w r R} _ ⟨⟨γ, h⟩, z⟩ =>
    wp_fromP (wp_batch_one (fun _ : Unit => w.2.s.worth γ.μ + (w.2.o.worth γ.μ + γ.rider w (r γ₀.θ γ₀.μ) + 0)) (fun _ => R γ₀.θ γ₀.μ)
      fun k u v one _ luck => have g := (Gains.refl h.2.1.low.o.state.1).to_at u v
        ⟨.next h (by simpa only [add_zero] using h.2.1.stepP g (g.toKeeps _) (fun _ _ => rfl) fun x => luck (fun _ => by
          rw [State.worth_at] at x; linear_combination x) ()) And.intro, z⟩)
  rows := fun {_ w t m u f r} e o lin ⟨⟨γ, h⟩, z⟩ => by
    refine wp_mono (e.elim (· ▸ wp_lateRows h.2.1) fun ⟨_, _, a, b⟩ => a ▸ b ▸ wp_rowValues h.2.1) fun x w' ⟨γ', k, a, _, b, d, n, fx⟩ => ?_
    have g : Ground γ₀ w₀ _ [] w' fun θ => r θ γ₀.μ + f (t.slab.read c u θ) := ⟨γ', h.1.trans (k 0).later, (k 0).fine,
      fun x => h.2.2.1 ((k _).holds x).1, nofun⟩
    refine wp_fromP (wp_mono (wp_claim g.state (by rwa [a])) fun _ _ v => ⟨.next h (((k _).trans ((k 0).fine.gains v.1 _)).cast ?_ rfl fun _ => trivial),
      d.trans z.1, fun i y m => (n i y m).elim (.inl <| · ▸ o) (z.2 i y)⟩)
    simp only [SecretV.at, a, b, pow_one, id, h.1.same]
  get h := wp_get (h _)
  move _ h := wp_fromP (wp_ghost (Vaulted.spec h fun _ _ => (Sumcheck.spec_move _).mono fun _ _ _ _ _ _ q => q.2.2))
theorem Vault.takes_sound {opens} (h : ∀ n, ∀ q ∈ d.commitments n, Serves' (γ.θ n) q γ.μ γ.Ω w.2) : (Vault.sound γ w opens).Takes d := by
  intro n q m _ _ _ _ _ _ _ _ r a b g; dsimp only [Vault.sound] at g ⊢
  have := g.spec (r := r) (left := 0) fun _ l => (h n q m).take _ _ _ l.low.past _ _ _ _ _ a b
  exact Walk.mono this fun _ _ k => ⟨k.2.1.mono id (add_zero _).symm, k.2.2⟩
/-- **The closing.** -/
theorem wp_close {x : LateSum.V} {lasting meanwhile r} (fine : x.Fine) (h : Astride r γ₀ w₀ d₀ A d w)
    (step : ∀ w, Astride r γ₀ w₀ d₀ A d w → Goes meanwhile d w fun _ d' w' => d'.shared = [] ∧ Astride r γ₀ w₀ d₀ B d' w') :
    Goes (LateSum.close.V x lasting meanwhile) d w fun y d' w' => ∃ γ ids, γ₀.Later w₀ γ w' ∧ γ.Fine w' ∧ d₀.Near d' ∧ d'.Fine ∧ d'.shared = [] ∧
      (∀ z ∈ x.named, w'.2.s.Fixed (Number.words.V z c).key) ∧ x.Left ids y ∧ (w₀.2.s.count ≤ ids.1 ∧ ids.1 < ids.2 ∧ ids.2 < w'.2.s.count) ∧
      (γ.Holds w' (d'.owed γ₀.θ + r + (riding y.2.1 γ₀.θ γ.μ + x.pending y.2.2 γ₀.θ)) → B ∧ x.Closed γ₀.θ γ.μ) := by
  refine .bind (.liftPure (.bind (.lift (wp_mono (Ground.spec (r := (d.owed · + r)) (taken := 0) (left := 0) (h.firm.mono id (add_zero _))
    fun _ _ _ => spec_room) fun p w₁ ⟨room, firm⟩ => ?_))))
  refine (step _ { h with firm := firm.mono And.left (add_zero _).symm }).then fun _ d₂ w₂ ⟨alone, h₂⟩ => ?_
  obtain ⟨γ₂, l₂, f₂, a₂, -⟩ := h₂.firm
  refine .bind (.lift (wp_mono (f₂.spec (spec_identity fine room γ₀.θ) (d₂.owed γ₀.θ + r)) ?_))
  rintro u _ ⟨μ, o, s, rfl, ⟨powers, fixed⟩, k⟩
  have l₃ := l₂.trans k.later; have e := l₃.same.1; have f := k.fine.low.o.state.1
  refine .bind (.lift (wp_fromP (wp_fresh fun i a => .bind (.lift (wp_fromP (wp_fresh fun j b => ?_))))))
  have g := k.fine.gains (f.more (n := j + 1) (by dsimp only [All.withO] at a b ⊢; omega))
  refine (turns_advise (Φ := .sound { γ₂ with μ } _ fun _ => True) fine powers (Vault.takes_sound fun n q m => e ▸ (h₂.serving n q m).past
    (l₃.trans (g 0).later).low.past) (fun _ _ => trivial) (B ∧ x.Closed γ₀.θ μ) _ (fun θ _ => d₂.owed θ + r) ⟨.start (g 0).fine fun z => ?_, rfl,
      fun _ _ _ => .inl trivial⟩).mono ?_
  · exact (k.holds (by have := ((g _).holds z).1; dsimp only at this e; rwa [e, Pi.zero_apply, add_zero] at this)).imp_left fun y => a₂ (by simpa using y)
  rintro y _ w' ⟨rfl, left, ⟨γ, l, f', t, -⟩, -⟩
  have l' := (g 0).later.trans l; have kept z m := l'.low.keeps _ (fixed z m)
  have same z (m : z ∈ x.named) : z.at γ.μ = z.at μ := by simp only [Number.at, SecretV.at, (kept z m).2]
  refine ⟨γ, _, l₃.trans l', f', h₂.near, h₂.fine, alone, fun z m => (kept z m).1, left, ⟨l₃.low.count.trans a, b, l.low.count⟩, fun z => ?_⟩
  rw [riding, List.map_congr_left fun r m => by rw [Ride.value, (left.2.2.1 r m).reads _ _ μ fun z m _ _ _ _ => by rw [same z m]]] at z
  refine (t (e ▸ z)).imp_right fun q => ⟨fun y m => ?_, fun z words u => q.2 z words { u with numbers := fun y m => ?_ }⟩
  · rw [Number.Ranged, same y (List.mem_append_right _ m)]; exact q.1 y m
  · rw [← same y.2 (List.mem_append_left _ (List.mem_map_of_mem m))]; exact u.numbers y m
end Readable.Direct
