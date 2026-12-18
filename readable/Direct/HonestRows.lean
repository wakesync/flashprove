-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Claims on commitments, with the honest prover. -/
import Direct.HonestFloor
import Direct.HonestBits
import Direct.Take
noncomputable section
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset
variable [Setting] {A : Aim} {a : Spot'} {T : Hid → Values} {o : Oracles.V} {s : State} {L : Ledger}
local notation "c" => cardCount
theorem Serves.recast {m : OV Unit} {taken : [Decoding] → _} {facts : _ → _ → _ → Prop} {t : Hid → F} (h : Serves A m o s L @taken 0 fun b o' s' L' => L' = L ∧ o.Light s L o' s' L' ∧ facts b o' s')
    (e : ∀ b o' s', facts b o' s' → ∀ g (D : Decoding) μ, L.Allows g D μ → taken g μ = t g) : Serves A m o s L (fun g _ => t g) 0 fun _ => o.Light s L :=
  letI := A.judge; fun u => hp_mono (h u) <| by
    rintro _ _ _ ⟨p, q, f, ⟨l, v, w⟩, k⟩; exact ⟨p, q, f, v, fun g D μ x y r z => k g D μ x y r (e _ _ _ w g D μ (l ▸ x) ▸ z)⟩
/-- A kept oracle's tensors. -/
theorem supplies_kept {k : Kept} {shapes : List Model.Shape} (some : shapes ≠ []) (limbs : 0 < a.o.stack[k.stack]!.limbs) (e : let z := a.o.stack[k.stack]!
    ∀ g (D : Decoding) μ, a.L.Allows g D μ → (∀ part < shapes.length, ∀ i, T g [part, i] = stackLimbs z k shapes part i 0) ∧
      (z.limbs = 4 → Units shapes.length (T g) (stackLimbs z k shapes))) :
    Supplies A T (takeRows.V (.inl (k.plain, shapes))) (Kept.close.V k.plain) a := by
  refine ⟨fun o s L since part u v n m w hu hv sure => ?_, fun o s L _ => Serves.recast (Exact.serves (exact_close rfl) fun _ _ _ q => ⟨by rw [q.2], by rw [q.1]⟩) (t := 0) fun _ _ _ _ _ _ _ _ => rfl, nofun⟩
  obtain ⟨g, p⟩ := sure.some; have := congrArg (·[k.stack]?) (since _ _ _ (L.allows p)).2.stack
  have same : o.stack[k.stack]!.oracle = a.o.stack[k.stack]!.oracle ∧ o.stack[k.stack]!.limbs = a.o.stack[k.stack]!.limbs := by
    simp only [Array.getElem?_map, getElem!_def] at this ⊢
    cases h : o.stack[k.stack]? <;> cases h' : a.o.stack[k.stack]? <;> simp_all
  refine Serves.recast (Exact.serves (exact_takeRows hu hv (same.2 ▸ limbs) some) fun _ _ _ q => ⟨by rw [q.2.1], by rw [q.2.2]⟩) (fun _ _ _ q g D μ x => ?_) sure
  have e := e g D μ (since g D μ x).1
  simp only [← limbed_held e.1 (q.1.imp (e.2 <| same.2 ▸ ·) fun q => ⟨q.1, q.2.2⟩), stackLimbs_congr same.1]
/-- Committed words, which the caller closes. -/
theorem supplies_words {words : List Words} (e : ∀ g (D : Decoding) μ, a.L.Allows g D μ → ∀ part < words.length, let w := words[part]!
    ∀ card < c, ∀ p < w.places, ∀ j < w.width, T g [part, w.width * (w.places * card + p) + j] = μ w.key [card, p, j]) :
    Supplies A T (takeRows.V (.inr (.inl words))) (pure ()) a := by
  let _ := A.judge
  refine ⟨fun o s L since part u v n m w hu hv sure => ?_, fun o s L _ sure => hp_pure ⟨sure, after_refl.1, after_refl.2.1, after_refl.2.2, fun _ _ _ _ _ _ => id⟩, nofun⟩
  unfold takeRows.V; dsimp only [Sum.elim_inr, Sum.elim_inl]; hp_step; rename_i fit x sx hx y sy hy
  obtain ⟨lt, places, width, none⟩ := of_decide_eq_true fit; cases Option.isNone_iff_eq_none.1 none
  simp only [hu, hv, Arr.size.V, List.getElem!_cons_succ, List.getElem!_cons_zero, List.prod_singleton] at places width sx sy hx hy
  refine Serves.recast (Exact.serves (exact_claimWords (by simp [sx]) (by simp) (by simp [sy])) fun _ _ _ q => ⟨by rw [q.2.2], by rw [q.1]⟩) (fun _ _ _ _ g D μ z => ?_) sure
  subst places width; simp only [sx, limbed_none]
  refine sum_congr rfl fun card h => sum_congr rfl fun p h' => sum_congr rfl fun j h'' => ?_
  rw [mem_range] at h h' h''; rw [e g D μ (since g D μ z).1 part lt card h p h' j h'', ← hx _ (.cons h (.cons h' .nil)), ← hy _ (.cons h'' .nil)]; simp
end Readable.Direct
