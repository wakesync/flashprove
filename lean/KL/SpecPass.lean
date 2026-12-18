-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecPass.lean: weights for which the one-time rules have advice. -/
import KL.SpecRoom
namespace KL.Spec
open Finset Function Nemotron
/-- Some advice meets the rules. -/
def Rules.Passes (R : Rules) (D : Data) (w : Tensors) : Prop := ∃ W, Based D W ∧ W.weights = w ∧ R.Hold W
/-- Shapes and sizes of tensors. -/
abbrev Known := Nm → Option (List ℕ × ℕ)
def Known.Holds (K : Known) (W : World) : Prop := ∀ n q, K n = some q → ∀ l, List.Forall₂ (· ≤ ·) l q.1 → |W n l| ≤ q.2
def Ex.under (K : Known) : Ex → Option ℕ
  | .num c => c.natAbs
  | .leaf n ixs => (K n).bind fun q => if List.Forall₂ (· ≤ ·) (ixs.map Ix.top) q.1 then q.2 else none
  | .tie .. => some 1
  | .add a b => (a.under K).bind fun x => (b.under K).map (x + ·)
  | .mul a b => (a.under K).bind fun x => (b.under K).map (x * ·)
  | .sum v a => (a.under K).map ((v.top + 1) * ·)
variable {K : Known} {W W' : World} {e : Env} {D : Data} {keys : List String}
theorem vals_le (he : Ok e) : ∀ {ixs l}, List.Forall₂ (· ≤ ·) (ixs.map Ix.top) l → List.Forall₂ (· ≤ ·) (vals e ixs) l
  | [], _, t => t
  | x :: _, _, .cons a b => .cons (le_trans (by cases x; exacts [Nat.le_sub_one_of_lt (radix_lt he _), le_rfl]) a) (vals_le he b)
theorem Ex.abs_under (h : K.Holds W) : ∀ (a : Ex) {x e}, a.under K = some x → Ok e → |a.val W e| ≤ x
  | .num _, _, _, s, _ => by cases s; simp [val]
  | .leaf n ixs, _, e, s, he => by
    obtain ⟨q, f, s⟩ := Option.bind_eq_some_iff.1 s
    split_ifs at s with t; cases s; exact h n q f _ (vals_le he t)
  | .tie .., _, _, s, _ => by cases s; simp only [val]; split <;> simp
  | .add a b, _, _, s, he | .mul a b, _, _, s, he => by
    obtain ⟨_, p, s⟩ := Option.bind_eq_some_iff.1 s; obtain ⟨_, q, rfl⟩ := Option.map_eq_some_iff.1 s
    have p := a.abs_under h p he; have q := b.abs_under h q he
    push_cast; first | exact abs_add_le' p q | exact abs_mul_le p q
  | .sum v a, _, _, s, he => by
    obtain ⟨_, p, rfl⟩ := Option.map_eq_some_iff.1 s
    exact (abs_sum_le fun i m => a.abs_under h p (he.update (Nat.le_of_lt_succ m))).trans_eq (by push_cast; rfl)
def Ex.tame (K : Known) (a : Ex) : Bool := ∃ x ∈ a.under K, x < 2 ^ 126
theorem Ex.eq_zero {a : Ex} (h : K.Holds W) (t : a.tame K) (he : Ok e) (z : prime ∣ a.val W e) : a.val W e = 0 := by
  obtain ⟨x, s, c⟩ := of_decide_eq_true t
  have := a.abs_under h s he
  exact zero_of_small z (by rw [prime_val]; omega)
def Room.tame (K : Known) (q : Room) : Bool := (∀ v ∈ q.axes, v.name ≠ 26) ∧ q.limbs ≤ 17 ∧ q.a.tame K
theorem Room.nonneg {q : Room} {i} (h : K.Holds W) (t : q.tame K) (H : (q.rules i).Hold W) (he : Ok e) : 0 ≤ q.a.val W e := by
  obtain ⟨a, b, t⟩ := of_decide_eq_true t
  obtain ⟨x, s, c⟩ := of_decide_eq_true t
  have := q.a.abs_under h s he
  exact room_nonneg H a b he (by omega)
/-- Only weights, these cells, and data within their shapes are read. -/
def seen (keys : List String) (D : Data) (n : Nm) (ixs : List Ix) : Bool := n.kind = .weight ∨ n.kind = .cell ∧ n.key ∈ keys ∨ ∃ q ∈ D, q.1 = n ∧ List.Forall₂ (· ≤ ·) (ixs.map Ix.top) q.2.1
def Ex.reads (keys : List String) (D : Data) : Ex → Bool
  | .leaf n ixs => seen keys D n ixs
  | .add a b | .mul a b => a.reads keys D && b.reads keys D
  | .sum _ a => a.reads keys D
  | _ => true
def Rules.reads (keys : List String) (D : Data) (R : Rules) : Bool := R.zero.all (·.reads keys D) ∧ R.bits = [] ∧ R.within.all fun q => seen keys D q.1 q.2.1
section
variable (h : Based D W) (h' : Based D W') (w : W'.weights = W.weights) (c : ∀ n, Keyed keys n → W' n = W n)
include h h' w c
theorem seen_eq {n ixs} (s : seen keys D n ixs) (he : Ok e) : W' n (vals e ixs) = W n (vals e ixs) := by
  obtain s | s | ⟨q, m, rfl, t⟩ := of_decide_eq_true s
  · obtain ⟨k, i, key⟩ := n; cases s; exact congrFun (congrFun₂ w i key) _
  · rw [c n s]
  · rw [h.data q m _ (vals_le he t), h'.data q m _ (vals_le he t)]
theorem Ex.reads_eq : ∀ (a : Ex) {e}, a.reads keys D → Ok e → a.val W' e = a.val W e
  | .num _, _, _, _ | .tie .., _, _, _ => rfl
  | .leaf .., _, s, he => seen_eq h h' w c s he
  | .add a b, _, s, he | .mul a b, _, s, he => by
    rw [reads, Bool.and_eq_true] at s; simp only [val, a.reads_eq s.1 he, b.reads_eq s.2 he]
  | .sum v a, _, s, he => sum_congr rfl fun _ m => a.reads_eq s (he.update (Nat.le_of_lt_succ (mem_range.1 m)))
end
theorem Rules.Passes.fills {R : Rules} {w} (h : R.Passes D w) (r : R.reads keys D) : Fills (Keyed keys) fun W => Based D W → W.weights = w → R.Hold W := by
  obtain ⟨V, b, rfl, H⟩ := h
  simp only [Rules.reads, decide_eq_true_eq, List.all_eq_true] at r
  exact ⟨V, b.small, fun W c b' w e he => ⟨fun a m => Ex.reads_eq b b' w c a (r.1 a m) he ▸ (H e he).zero a m, by simp [r.2.1], fun q m => seen_eq b b' w c (r.2.2 q m) he ▸ (H e he).within q m⟩⟩
def Rules.names (R : Rules) : List Nm := R.zero.flatMap (·.names) ++ R.within.map (·.1)
theorem Rules.Hold.congr {R : Rules} (h : R.Hold W) (b : R.bits = []) (c : ∀ n ∈ R.names, W' n = W n) : R.Hold W' := fun e he =>
  ⟨fun a m => a.val_congr e (fun n x => c n (List.mem_append_left _ (List.mem_flatMap.2 ⟨a, m, x⟩))) ▸ (h e he).zero a m, by simp [b], fun q m => c _ (List.mem_append_right _ (List.mem_map_of_mem m)) ▸ (h e he).within q m⟩
/-- Rooms that fit their limbs in a world have advice beside it. -/
theorem more_rooms {qs : ℕ → List Room} {n} (b : Based D W) (hD : ∀ q ∈ D, q.1.kind ≠ .cell) (ok : ∀ i < n, ((qs i).map (·.key)).Nodup ∧ (qs i).map (·.key) ⊆ keys ∧ ∀ q ∈ qs i, q.a.free ⊆ q.axes ∧ ∀ x ∈ q.a.names, ¬(x.kind = .cell ∧ x.key ∈ keys))
    (fit : ∀ i < n, ∀ q ∈ qs i, ∀ e, Ok e → 0 ≤ q.a.val W e ∧ q.a.val W e < 128 ^ q.limbs) : ∃ W', Based D W' ∧ (∀ x, ¬Keyed keys x → W' x = W x) ∧ ∀ i < n, ∀ q ∈ qs i, (q.rules i).Hold W' := by
  obtain ⟨f, h⟩ := (Fills.layers (k := keys) (Q := fun i V => i < n → ∀ q ∈ qs i, (∀ e, Ok e → q.a.val V e = q.a.val W e) → (q.rules i).Hold V) fun i => if c : i < n then
    ((Fills.list (k := fun q : Room => [q.key]) (fun q m => (fill_room q.key q.axes q.limbs (q.a.val W) (fun _ _ k => q.a.val_free fun v p => k v (((ok i c).2.2 q m).1 p)) (fit i c q m)).imp fun _ p => p q.a)
      (by simpa only [← List.map_eq_flatMap] using (ok i c).1)).more (by simpa only [← List.map_eq_flatMap] using (ok i c).2.1)).imp fun _ p _ => p else .none fun _ x => absurd x c).world fun q m k => hD q m k.1
  obtain ⟨b', h, same, -⟩ := h W b
  exact ⟨_, b', same, fun i c q m => h i c q m fun e _ => q.a.val_congr e fun x p => same x (((ok i c).2.2 q m).2 x p)⟩
theorem Tab.One.mono {t : Tab} {F F' : Tensors → Prop} (h : t.One D F) (f : ∀ w, F' w → F w) : t.One D F' := fun W W' e a b c d => h W W' e a b c (f _ d)
end KL.Spec
