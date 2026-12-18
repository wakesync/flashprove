-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The commitments of a batch in bf16 serve claims. -/
import Floats.Booking
import Direct.Serving
import Direct.HonestRows
noncomputable section
namespace Readable.Direct
open Finset _root_.Readable.Bfloat
variable [Setting]
local notation "c" => cardCount
variable {q : List Model.Shape × Kept} (some : q.1 ≠ [])
include some
/-- A claim reads nothing behind the tensor's last entry. -/
theorem takes_within (part l) {n m} {a b : ArrV} (ha : a.shape = [c, n]) (hb : b.shape = [m]) :
    (∀ [Judge] (s : Oracles.V × State) Q, wp (takeRows.V (.inl (q.2.plain, q.1)) part a b l) s Q) ∨
    ∀ x, ∀ card ∈ range c, ∀ i ∈ range n, ∀ j ∈ range m, let e := m * (n * card + i) + j
      limbed l (held q.1.length (cutOff q c x)) part e = limbed l (held q.1.length x) part e := by
  have k part : (∀ [Judge] l (s : Oracles.V × State) Q, wp (Kept.take.V q.2.plain q.1 part a b l) s Q) ∨ ∀ x, ∀ card ∈ range c,
      ∀ i ∈ range n, ∀ j ∈ range m, let e := m * (n * card + i) + j; cutOff q c x part e = x part e := by
    refine (em' (n * m = q.2.tensors[part]!.rows * volume q.1[part]!.columns)).imp
      (fun e _ _ _ _ => wp_bind (wp_lift (wp_require fun h => (e ?_).elim))) fun e x card u i v j z => funext fun _ => if_pos ?_
    · rw [← e, ← mul_assoc]; exact below (below (mem_range.1 u) (mem_range.1 v)) (mem_range.1 z)
    · simpa [ha, hb, Arr.size.V] using! (of_decide_eq_true h).1
  simp only [takeRows.V, Sum.elim_inl, List.isEmpty_iff, some, if_false]
  split <;> rename_i u
  · refine (k part).imp (fun h _ => h l) fun h x card u' i v j z => ?_
    cases l
    · simp only [limbed_none, held_first (u.resolve_right nofun), h x card u' i v j z]
    · simp only [limbed, Option.elim, held_units.1, h x card u' i v j z]
  obtain ⟨le, rfl⟩ : q.1.length ≤ part ∧ l = none := by simpa using u
  exact (k (part % 2 ^ 32)).imp (fun h _ _ _ => wp_bind (wp_lift (wp_given fun _ _ _ => h _ _ _))) fun h x card u' i v j z => by
    simp only [limbed_none, held_units.2 _ le, h x card u' i v j z]
theorem serving_cutOff {μ Ω} {u : Low} : let z := u.o.stack[q.2.stack]!; 0 < z.limbs →
    Serving (held q.1.length (cutOff q c (stackLimbs z q.2 q.1))) (takeRows.V (.inl (q.2.plain, q.1)))
      (Kept.close.V q.2.plain) μ Ω u := fun limbs =>
  have h := serving_kept (μ := μ) (Ω := Ω) some limbs (fun _ => held_first) fun _ => held_units
  ⟨fun μ' Ω' v p part a b n m l ha hb => (takes_within some part l ha hb).elim (fun f _ _ => f _ _) fun e => by
    simp +contextual only [e]; exact h.take μ' Ω' v p part a b n m ha hb, h.close, nofun⟩
attribute [-instance] decoded in
theorem supplies_cutOff {A a} {x : Hid → _} (limbs : 0 < a.o.stack[q.2.stack]!.limbs)
    (e : ∀ g (D : Decoding) μ, a.L.Allows g D μ → x g = stackLimbs a.o.stack[q.2.stack]! q.2 q.1) :
    Supplies A (fun g => held q.1.length (cutOff q c (x g))) (takeRows.V (.inl (q.2.plain, q.1))) (Kept.close.V q.2.plain) a :=
  have h := supplies_kept (A := A) (T := fun g => held q.1.length (x g)) some limbs fun g D μ u =>
    e g D μ u ▸ ⟨fun _ => held_first, fun _ => held_units⟩
  ⟨fun o s L p part a b n m l ha hb => letI := A.judge
    (takes_within some part l ha hb).elim (fun f _ => hp_wp (f _ _)) fun e => by
    simp +contextual only [e]; exact h.take o s L p part a b n m ha hb, h.close, nofun⟩
end Readable.Direct
