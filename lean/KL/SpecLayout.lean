-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecLayout.lean: requests that share slots, and what a body and a branch owe under any layout (functions/ends/layout.py). -/
import KL.SpecBranch
import KL.SpecKit
import KL.SpecReach
import KL.RequestPacked
namespace KL.Spec
open Ends
/-- The spans at which a request begins, by card and slot. -/
abbrev Starts := ℕ → ℕ → ℕ → Bool
/-- A span's request begins no earlier. Slots of 48 spans have two triangles of scores; in those of 64 the third quarter sees back across the middle. -/
def least [Reach] (span : ℕ) : ℕ := if span < Reach.spans then 0 else if span < 48 then 24 else 32
namespace Batch
variable (B : Batch) (L : Starts)
/-- The sizes of ok, or slots that are longer than a request. -/
def wide : Prop := 0 < B.cards ∧ B.cards ≤ 8 ∧ 0 < B.slots ∧ 0 < B.spans ∧ (B.spans ≤ 32 ∨ B.packed ∧ (B.spans = 48 ∨ B.spans = 64))
/-- Also long slots, which a request may fill. -/
def broad : Prop := 0 < B.cards ∧ B.cards ≤ 8 ∧ 0 < B.slots ∧ 0 < B.spans ∧ (B.spans ≤ 32 ∨ B.packed ∧ (B.spans = 48 ∨ B.spans = 64) ∨ 64 ≤ B.spans ∧ B.spans ≤ 256)
/-- The slots that a function's triangle of scores suits. -/
def tiled [Reach] : Prop := cond Reach.long (B.broad ∧ B.spans ≠ 48 ∧ ¬(B.packed ∧ B.spans = 64)) B.wide
def longest : ℕ := if 48 < B.spans ∧ ¬(B.packed ∧ B.spans = 64) then B.spans else min B.spans 32
/-- The form of the triangle that suits the batch's longest request. -/
@[reducible] def reach : Reach := ⟨32 < B.longest⟩
def own : Var := ⟨B.longest - 1, 36⟩
def first (a s j : ℕ) : ℕ := if B.packed then Nat.findGreatest (L a s ·) j else 0
def start (a s t : ℕ) : ℕ := 32 * B.first L a s (t / 32)
def admits : Prop := ∀ a s, ∀ j < B.spans, B.longest ≤ 32 → least j ≤ B.first L a s j
def listed (name : ℕ := 35) : Var := ⟨B.spans - 1, name⟩
/-- The two maps from (card, slot, span): to the first span, and to the depth. -/
def layout : Data := let f i := B.first L (i / B.spans / B.slots) (i / B.spans % B.slots) (i % B.spans); let shape := [B.cards * B.slots * B.spans - 1, B.spans - 1]
  if B.packed then [(⟨.data, 0, "layout/first"⟩, shape, fun l => if l.getD 1 0 = f (l.headD 0) then 1 else 0),
    (⟨.data, 0, "layout/depth"⟩, shape, fun l => if l.getD 1 0 = l.headD 0 % B.spans - f (l.headD 0) then 1 else 0)] else []
def reads (key : String) (span target : Var) : Ex := .leaf ⟨.data, 0, key⟩ [.on [B.card, B.slot, span], .on [target]]
variable {B L} {a s j k : ℕ}
theorem ok.wide (h : B.ok) : B.wide := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, .inl h.2.2.2.2⟩
theorem wide.broad (h : B.wide) : B.broad := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.imp_right .inl⟩
theorem longest_is : B.longest = B.spans ∧ (B.spans ≤ 32 ∨ 48 < B.spans) ∨ B.longest = 32 ∧ (32 < B.spans ∧ B.spans ≤ 48 ∨ B.spans = 64) := by
  unfold longest; cases B.packed <;> simp <;> split_ifs <;> omega
theorem longest_flat (h : B.packed = false) : B.longest = if 48 < B.spans then B.spans else min B.spans 32 := by simp [longest, h]
theorem wide.longest (h : B.wide) : B.longest = min B.spans 32 := if_neg fun k => h.2.2.2.2.elim (by omega) fun p => k.2 ⟨p.1, by omega⟩
instance : CoeOut B.wide B.broad := ⟨wide.broad⟩
unif_hint (R : Reach) (B C : Batch) where
  R =?= Reach.short
  B =?= C
  ⊢ B.wide =?= @tiled C R
theorem tiled.broad [R : Reach] (h : B.tiled) : B.broad := by obtain ⟨_ | _⟩ := R; exacts [wide.broad h, And.left h]
instance [Reach] : CoeOut B.tiled B.broad := ⟨tiled.broad⟩
theorem tiled.sizes [R : Reach] (h : B.tiled) : 0 < B.spans ∧ (B.spans ≤ Reach.spans ∧ B.longest = B.spans ∧ (B.spans ≤ 32 ∨ 48 < B.spans) ∨ Reach.spans = 32 ∧ (B.spans = 48 ∨ B.spans = 64) ∧ B.longest = 32) := by
  obtain ⟨_ | _⟩ := R
  · have h : B.wide := h; have := h.2.2.2; show _ ∧ (_ ≤ 32 ∧ _ ∨ 32 = 32 ∧ _); have := h.longest; omega
  · have h : B.broad ∧ B.spans ≠ 48 ∧ ¬(B.packed ∧ B.spans = 64) := h; have := h.1.2.2.2; show _ ∧ (_ ≤ 256 ∧ _ ∨ 256 = 32 ∧ _)
    have : B.longest = if 48 < B.spans then B.spans else min B.spans 32 := by simp only [longest, h.2.2, not_false_eq_true, and_true]
    split at this <;> omega
theorem broad.wide (h : B.broad) (short : B.longest ≤ 32) : B.wide := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.imp_right fun k => k.elim id fun k => by
  unfold longest at short; split at short; · omega
  rename_i n; have := not_not.1 (not_and.1 n (by omega)); exact ⟨this.1, .inr this.2⟩⟩
theorem broad.tiled (h : B.broad) : @tiled B B.reach := by
  unfold Batch.tiled reach; by_cases k : 32 < B.longest <;> simp only [k, decide_true, decide_false, cond_true, cond_false]; swap; · exact h.wide (not_lt.1 k)
  unfold longest at k; split at k; swap; · omega
  rename_i n; exact ⟨h, by omega, n.2⟩
theorem broad.admits (h : B.broad) (flat : B.packed = false) (L) : B.admits L := fun _ _ _ m k => by
  have := (h.wide k).2.2.2.2; rw [flat] at this; exact (if_pos (m.trans_le (this.resolve_right (by simp)))).trans_le (Nat.zero_le _)
theorem broad.whole (h : B.broad) (flat : B.packed = false) : B.longest = B.spans := by have := h.2.2.2.2; rw [longest_flat flat]; simp only [flat] at this; split <;> simp at this <;> omega
theorem ok.admits (h : B.ok) (L) : B.admits L := fun _ _ _ m _ => (if_pos (m.trans_le h.2.2.2.2)).trans_le (Nat.zero_le _)
theorem first_le : B.first L a s j ≤ j := by unfold first; split; exacts [Nat.findGreatest_le _, j.zero_le]
theorem first_mono (h : j ≤ k) : B.first L a s j ≤ B.first L a s k := by unfold first; split; exacts [Nat.findGreatest_mono_right _ h, le_rfl]
theorem first_between (h : B.first L a s k ≤ j) (h' : j ≤ k) : B.first L a s j = B.first L a s k := by
  refine (first_mono h').antisymm ?_
  unfold first at *; split_ifs at * with p; swap; · rfl
  by_cases z : Nat.findGreatest (L a s ·) k = 0; · omega
  exact Nat.le_findGreatest h (Nat.findGreatest_of_ne_zero rfl z)
theorem val_reads {W e} (hB : B.broad) (p : B.packed) (D : Based (B.layout L) W) (he : Ok e) {u v : Var} (hu : u.top = B.spans - 1) (hv : v.top ≤ B.spans - 1) :
    ((B.reads "layout/first" u v).val W e = if e v = B.first L (e B.card) (e B.slot) (e u) then 1 else 0) ∧
    (B.reads "layout/depth" u v).val W e = if e v = e u - B.first L (e B.card) (e B.slot) (e u) then 1 else 0 := by
  obtain ⟨c0, -, s0, p0, -⟩ := hB
  have a := he B.card; have b := he B.slot; have c := he u; have d := he v; have lt := radix_lt he [B.card, B.slot, u]
  have i : (Ix.on [B.card, B.slot, u]).val e = B.spans * (B.slots * e B.card + e B.slot) + e u := by
    simp [Ix.val_on, hu, slot, Nat.sub_add_cancel s0, Nat.sub_add_cancel p0]; ring
  simp only [card, slot] at a b
  have m (q) (h : q ∈ B.layout L) (s : q.2.1 = [B.cards * B.slots * B.spans - 1, B.spans - 1]) := D.data q h [(Ix.on [B.card, B.slot, u]).val e, e v] (s ▸ .cons (Nat.le_sub_one_of_lt
    (by simpa [card, slot, hu, Nat.sub_add_cancel c0, Nat.sub_add_cancel s0, Nat.sub_add_cancel p0, mul_assoc, Ix.val, -val_radix_cons] using lt)) (.cons (d.trans hv) .nil))
  simp only [layout, p, if_true, List.forall_mem_cons, forall_const] at m
  have x : e u < B.spans := by omega
  have y : e B.slot < B.slots := by simp only [slot]; omega
  simpa [reads, i, Nat.mul_add_div p0, Nat.mul_add_div s0, Nat.div_eq_of_lt x, Nat.div_eq_of_lt y, Nat.mod_eq_of_lt x, Nat.mod_eq_of_lt y] using And.intro m.1 m.2.1
end Batch
/-- **What a body owes under any layout.** A row's values are those of its own request. -/
structure Body.Packs (M : Body) (B : Batch) : Prop where
  format : ∀ W, Based M.onceData W → M.once.Hold W → M.Format W.weights
  one : ∀ L, B.admits L → ∀ t ∈ M.tabs B, t.One (M.data B ++ B.layout L) M.Format
  forces : ∀ L W (u : ℕ → ℕ → ℤ) e n, B.admits L → Ok e → Based (M.data B ++ B.layout L) W → M.Format W.weights → (M.rules B).Hold W → n ≤ 32 * B.spans →
    (∀ t < n, ∀ c ≤ M.channel.top, W embedded [e B.card, e B.slot, t, c] = u t c ∧ |u t c| ≤ (M.most : ℤ)) →
    let t := (radix [B.span, pos]).val e; let o := B.start L (e B.card) (e B.slot) t; let v r := u (o + r); t < n → (∀ c ≤ M.inputs.top,
      W M.outName [e B.card, e B.slot, t, c] = M.out W.weights v (t - o) c ∧ |M.out W.weights v (t - o) c| ≤ 2 ^ 15 + 7) ∧
      ∀ c ≤ M.channel.top, ∀ i < M.probes, W (M.probedName i) [e B.card, e B.slot, t, c] = M.probed W.weights v i (t - o) c ∧ |M.probed W.weights v i (t - o) c| ≤ 2 ^ 15 + 7 ∧
        (M.cappedEx B i).val W e = M.capped W.weights v i (t - o) ∧ 0 ≤ M.capped W.weights v i (t - o) ∧ M.capped W.weights v i (t - o) < 2 ^ 7
theorem Body.Packs.flat {M : Body} {B : Batch} (h : M.Packs B) (hB : ∀ L, B.admits L) (flat : B.packed = false) : M.Forced B :=
  ⟨h.format, by simpa [Batch.layout, flat] using h.one (fun _ _ _ => false) (hB _), fun W u e n => by simpa only [Batch.layout, Batch.start, Batch.first, flat, Bool.false_eq_true, if_false, List.append_nil, mul_zero, zero_add, Nat.sub_zero] using h.forces (fun _ _ _ => false) W u e n (hB _)⟩
theorem Body.Packs.forced {M : Body} {B : Batch} (h : M.Packs B) (hB : B.ok) (flat : B.packed = false) : M.Forced B := h.flat hB.admits flat
/-- **What a branch owes under any layout.** Number i begins at span i mod spans of its slot. -/
structure Branch.Packs (b : Branch) (B : Batch) (Z : Terms) (verdicts : ℕ) : Prop where
  format : ∀ W, Based b.onceData W → b.once.Hold W → b.Format W.weights
  one : ∀ L, B.admits L → ∀ t ∈ b.tabs, t.One (b.data ++ B.layout L) b.Format
  claim : ∀ L W i prompt reply, B.admits L → i < B.cards * B.slots * B.spans → (request prompt reply).Valid Z → Owns Z W ((request prompt reply).ownAt Z B.spans i) →
    Based (b.data ++ B.layout L) W → b.Format W.weights → b.rules.Hold W → b.claim W.weights prompt reply
  right : ∀ L W W' i prompt reply verdict, B.admits L → i < B.cards * B.slots * B.spans → verdict < verdicts → (request prompt reply).Valid Z → Owns Z W ((request prompt reply).ownAt Z B.spans i) →
    Owns Z W' (unveilOwn i verdict) → (∀ n, n.kind ≠ .own → W' n = W n) → Based (b.data ++ B.layout L) W → Based (b.data ++ B.layout L) W' → b.Format W.weights →
    b.rules.Hold W → b.rules.Hold W' → b.IsRight W.weights W.guard prompt reply verdict
end KL.Spec
