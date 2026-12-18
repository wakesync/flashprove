-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A tree as a registered commitment: it takes claims on its tensors, and closes. -/
import Direct.Serving
import Direct.HonestRows
import Direct.TilesServes
noncomputable section
namespace Readable.Direct
variable [Setting] {T : Readable.Tree}
theorem _root_.Readable.Tree.Fine.tame (h : T.Fine) (padded : ∀ x ∈ T.areas, x.Padded) : (Tree.kept.V T).Tame := ⟨h.fits, padded⟩
theorem ClaimOn.number {n x} (h : ClaimOn n x) {p : ℕ → Prop} (g : p n) (m part rows line) (e : x.factors.head!.1.kind = .weight m part rows line) : p m := by
  obtain ⟨-, ⟨_, _, _, k⟩, -⟩ := h; cases k.symm.trans e; exact g
theorem rows_same [Decoding] {μ μ' s s'} {o o' : Oracles.V} (l : o.Later μ s μ' o' s') (i : ℕ) : stackRows o'.stack[i]! = stackRows o.stack[i]! := by
  unfold stackRows; rw [(stack_same l.stack i).1]
variable (f : T.Fine) (h : (Tree.kept.V T).Tame)
include f h
theorem serving_tree {μ Ω} {u : Low} :
    Serving (T.tensor (stackRows u.o.stack[0]!)) (takeRows.V (.inr (.inr T))) (Kept.close.V (Tree.kept.V T)) μ Ω u T :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => wp_lift wp_fail, fun μ _ _ _ => (Exact.spec μ fun [_] => exact_closeTame h).mono fun _ _ _ _ _ _ _ => trivial, by
    rintro _ ⟨⟩ _ _ _ l θ n x e on
    exact ⟨_, spec_claim f on.1 on.2.2.2.2 (on.number (p := (θ · = _)) (e.trans (by unfold stackRows; rw [(stack_same l.choose_spec.1.stack 0).1])))⟩⟩
theorem supplies_tree {A v} {a : Spot'} (e : ∀ g (D : Decoding) μ, a.L.Allows g D μ → v g = T.tensor (stackRows a.o.stack[0]!)) :
    Supplies A v (takeRows.V (.inr (.inr T))) (Kept.close.V (Tree.kept.V T)) a T :=
  letI := A.judge; ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ => hp_wp (wp_lift wp_fail), fun _ _ _ _ => Serves.recast
    (Exact.serves (exact_closeTame h) fun _ _ _ q => ⟨by rw [q.2], by rw [q.1]⟩) (t := 0) fun _ _ _ _ _ _ _ _ => rfl, by
    rintro _ ⟨⟩ _ _ _ l θ n x rfl on
    exact serves_claim f on.1 on.2.2.2.2 θ fun g D μ u => on.number (p := (θ g · = _)) ((e g D μ (l g D μ u).1).trans (by rw [rows_same (l g D μ u).2]))⟩
end Readable.Direct
