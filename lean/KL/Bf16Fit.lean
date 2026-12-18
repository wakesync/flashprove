-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Fit.lean: planes that name a sum's cell extend to a strict setting. -/
import KL.MixFacts
import KL.SpecTotal
namespace KL.Bf16
open Spec Lin
variable {b c : ℕ → ℤ} {E : Entry} {S x y : ℚ} {first n j p q : ℕ} {u v : ℤ}

/-- A multiple of 2 ^ -p. -/
def Grid (p : ℕ) (x : ℚ) : Prop := ∃ n : ℤ, x = n / 2 ^ p
theorem Grid.int (n : ℤ) : Grid 0 n := ⟨n, by simp⟩
theorem Grid.mono (h : Grid p x) (l : p ≤ q := by omega) : Grid q x := by
  obtain ⟨n, rfl⟩ := h; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l; exact ⟨n * 2 ^ k, by push_cast; rw [pow_add]; field_simp⟩
theorem Grid.add (h : Grid p x) (h' : Grid p y) : Grid p (x + y) := by obtain ⟨n, rfl⟩ := h; obtain ⟨m, rfl⟩ := h'; exact ⟨n + m, by push_cast; ring⟩
theorem Grid.sub (h : Grid p x) (h' : Grid p y) : Grid p (x - y) := by obtain ⟨n, rfl⟩ := h; obtain ⟨m, rfl⟩ := h'; exact ⟨n - m, by push_cast; ring⟩
theorem Grid.mul (h : Grid p x) (h' : Grid q y) : Grid (p + q) (x * y) := by obtain ⟨n, rfl⟩ := h; obtain ⟨m, rfl⟩ := h'; exact ⟨n * m, by push_cast; rw [pow_add]; field_simp⟩
theorem Grid.two (k : ℤ) : Grid (-k).toNat (2 ^ k) := ⟨_, (Dy.val_two (L := 0) (e := 0) k).symm⟩
theorem Grid.floor (h : Grid p x) : ⌊x * 2 ^ p⌋ / 2 ^ p = x := by obtain ⟨n, rfl⟩ := h; rw [div_mul_cancel₀ _ (by positivity), Int.floor_intCast]
def Within (x : ℚ) (u : ℤ) : Prop := -2 ^ u ≤ x ∧ x < 2 ^ u
theorem Within.mono (h : Within x u) (l : u ≤ v) : Within x v := have := zpow_le_zpow_right₀ (one_le_two (α := ℚ)) l; ⟨by linarith [h.1], h.2.trans_le this⟩
theorem Within.lt (h : Within x v) (h' : ¬Within x u) : u < v := not_le.1 fun l => h' (h.mono l)
theorem within_floor (k : ℕ) : Within x (u + k) ↔ -2 ^ k ≤ ⌊x / 2 ^ u⌋ ∧ ⌊x / 2 ^ u⌋ < 2 ^ k := by
  have : (0 : ℚ) < 2 ^ u := by positivity
  rw [Within, Int.le_floor, Int.floor_lt, le_div_iff₀ this, div_lt_iff₀ this, zpow_add₀ two_ne_zero, zpow_natCast, mul_comm]; push_cast; rw [neg_mul]
theorem exists_level (x : ℚ) (u : ℤ) : ∃ k : ℕ, Within x (u + 4 * k + 4) ∧ (k = 0 ∨ ¬Within x (u + 4 * k)) := by
  classical
  have : ∃ k : ℕ, Within x (u + 4 * k + 4) := by
    obtain ⟨k, h⟩ := pow_unbounded_of_one_lt |x| one_lt_two
    exact ⟨k + u.natAbs, .mono (u := k) (by rw [abs_lt] at h; exact ⟨by simpa using h.1.le, by simpa using h.2⟩) (by omega)⟩
  refine ⟨Nat.find this, Nat.find_spec this, ?_⟩
  rcases h : Nat.find this with _ | k; exacts [.inl rfl, .inr fun z => Nat.find_min this (m := k) (by omega) (z.mono (by omega))]
/-- The sum lies in half cell n of width 2 ^ u, and its boundary is the even end. -/
theorem in_half {n side : ℤ} (h : ⌊x / 2 ^ u⌋ = n) (s : side = n % 2) : let δ := x - (n + side : ℤ) * 2 ^ u; (side = 0 ∧ 0 ≤ δ ∨ side = 1 ∧ δ < 0) ∧ Within δ u := by
  have : (0 : ℚ) < 2 ^ u := by positivity
  rw [Int.floor_eq_iff, le_div_iff₀ this, div_lt_iff₀ this] at h
  rcases (by omega : side = 0 ∨ side = 1) with rfl | rfl <;> simp only [Within] <;> push_cast
  exacts [⟨.inl ⟨trivial, by linarith⟩, by linarith, by linarith⟩, ⟨.inr ⟨trivial, by linarith⟩, by linarith, by linarith⟩]

theorem under_of (h : State b first n j) {a flag : Lin} {rows bound} {i : ℕ} (ha : a.val b = i) (hr : ∀ k, ∀ x ∈ rows[k]?, x.val b = if k = i then 1 else 0) (hi : i < rows.length ∨ bound ≤ i)
    (z : flag.val b = if i + j < bound then 1 else 0) : (under a rows first n bound flag).val b = 0 := by
  have : ∀ (l : List Lin) (f : ℕ → ℕ → ℤ) (i), (∀ k, ∀ x ∈ l[k]?, x.val b = if k = i then 1 else 0) → Never.val b (l.mapIdx fun k x => (x, pick first n (f k))) = if i < l.length then f i j else 0 := by
    intro l; induction l using List.reverseRecOn with
    | nil => simp [Never.val]
    | append_singleton l x ih =>
      intro f i k
      have := ih f i fun m y hy => k m y (by rw [Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1]; exact hy)
      simp only [Never.val] at this
      simp only [List.mapIdx_concat, Never.val, List.map_append, List.sum_append, this, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h.pick, k l.length x (by simp), List.length_append, List.length_singleton]
      split_ifs <;> first | omega | simp_all
  have := this (rows.take bound) (fun i j => max (2 * (bound - i - j : ℤ) - 1) 0) i fun k x m => hr k x (by rw [Option.mem_def, List.getElem?_take] at m; split_ifs at m; exact m)
  simp only [Never.val] at this
  simp only [under, Never.val, List.map_cons, List.sum_cons, this, val_add, val_mul, val_sub, ha, State.state h, val_const, Lin.val_one, List.length_take, z]
  split_ifs <;> omega
theorem Shape.inside (s : Shape) : let R := s.reading; (∀ r ∈ R.rules, ∀ q ∈ r, ∀ x ∈ q.1.ks ++ q.2.ks, x.1 < R.width) ∧ ∀ f ∈ [R.side, R.outer, R.level, R.E1, R.E2, R.edge, R.line, R.masked], ∀ x ∈ f.ks, x.1 < R.width := by
  cases s <;> decide +kernel

namespace Entry
/-- The planes name the cell of S, and its end that is nearest. -/
structure Named (E : Entry) (c : ℕ → ℤ) (S : ℚ) : Prop where
  bits : Bits c E.cell.width
  rules : ∀ r ∈ E.cell.rules, r.val c = 0
  side : E.cell.side.val c = 0 ∧ 0 ≤ S - E.boundary c ∨ E.cell.side.val c = 1 ∧ S - E.boundary c < 0
  near : let l := E.cell.level.val c; E.cell.outer.val c = 0 ∧ (0 ≤ l ∧ l ≤ min 66 E.high) ∧ Within (S - E.boundary c) (4 * l - E.cell.unit - 1) ∨
    E.cell.outer.val c = 1 ∧ (l = 63 ∨ E.cell.unit < 100) ∧ Within (S - E.boundary c) (9 - E.first)
theorem Named.congr (h : E.Named c S) (a : ∀ k < E.cell.width, b k = c k) : E.Named b S ∧ E.boundary b = E.boundary c ∧ E.cell.masked.val b = E.cell.masked.val c := by
  have f (g) (m) : val b g = val c g := val_congr fun x k => a _ (E.shape.inside.2 g m x k)
  simp only [List.forall_mem_cons] at f
  have β : E.boundary b = E.boundary c := by simp only [boundary, scale, f]
  exact ⟨⟨fun k m => a k m ▸ h.bits k m, fun r m => (never_congr fun q k x y => a _ (E.shape.inside.1 r m q k x y)).trans (h.rules r m), by simpa only [f, β] using h.side, by simpa only [f, β] using h.near⟩, β, f.2.2.2.2.2.2.2.1⟩
def fine (E : Entry) : Bool := E.ok ∧ E.high ≤ E.last ∧ E.cell.point ≤ E.point ∧ E.cell.lineUnit ≤ E.point ∧ 0 < E.point
theorem distance {δ} (ok : E.fine) (g : Grid E.point δ) (h : Within δ (9 - E.first)) : ∃ k ≤ E.last, (∀ l : ℤ, 0 ≤ l → Within δ (4 * l - E.cell.unit - 1) → E.high ≤ k + l) ∧
    let D := ⌊δ / 2 ^ (-E.first - 4 * k)⌋; δ = 0 ∧ k = E.last ∧ D = 0 ∨ k < E.last ∧ (0 ≤ δ → 32 ≤ D ∧ D < 512) ∧ (δ < 0 → -512 ≤ D ∧ D < -32) := by
  obtain ⟨ok, l, -⟩ := of_decide_eq_true ok; have f := (of_decide_eq_true ok).1
  by_cases z : δ = 0; · exact ⟨_, le_rfl, by omega, .inl (by simp [z])⟩
  obtain ⟨k, a, a'⟩ := exists_level δ (5 - E.first - 4 * E.last)
  have w : ¬Within δ (-E.point - 1) := fun w => by
    have := (within_floor (u := -E.point - 1) 0).1 (by simpa using w)
    obtain ⟨n, rfl⟩ := g
    rw [show (n / 2 ^ E.point : ℚ) / 2 ^ (-E.point - 1 : ℤ) = (2 * n : ℤ) by rw [zpow_sub_one₀ two_ne_zero, zpow_neg, zpow_natCast]; push_cast; field_simp, Int.floor_intCast] at this
    exact z (by simp [show n = 0 by omega])
  have := a.lt w; replace a' := a'.resolve_left (by omega); have := h.lt a'
  refine ⟨E.last - k, by omega, fun l _ w => by have := w.lt a'; unfold first at *; omega, .inr ⟨by omega, ?_⟩⟩
  have p := (within_floor (u := -E.first - 4 * (E.last - k : ℕ)) 9).1 (a.mono (by omega)); have q := mt (within_floor (u := -E.first - 4 * (E.last - k : ℕ)) 5).2 fun w => a' (w.mono (by omega))
  have := (Int.floor_nonneg (a := δ / 2 ^ (-E.first - 4 * (E.last - k : ℕ)))).trans (le_div_iff₀ (by positivity)); rw [zero_mul, ← not_lt (a := δ)] at this
  exact ⟨fun s => by have := this.2 s.not_gt; omega, fun s => by have := mt this.1 (not_not.2 s); omega⟩
theorem Named.rooms (h : E.Named c S) (ok : E.ok) {k1 k2 : ℕ} (l : ∀ l : ℤ, 0 ≤ l → Within (S - E.boundary c) (4 * l - E.cell.unit - 1) → E.high ≤ 8 * k1 + k2 + l) : ∃ r : ℤ, ∀ b, (∀ k < E.cell.width, b k = c k) →
    State b E.k1 E.tops k1 → State b E.k2 7 k2 → (∀ k < E.cell.room, b (E.room + k) = bit r k) → ∀ r ∈ E.rooms, r.val b = 0 := by
  have f {b} (a : ∀ k < E.cell.width, b k = c k) : E.cell.level.val b = E.cell.level.val c ∧ E.cell.outer.val b = E.cell.outer.val c :=
    ⟨val_congr fun x k => a _ (E.shape.inside.2 _ (by simp) x k), val_congr fun x k => a _ (E.shape.inside.2 _ (by simp) x k)⟩
  have n := h.near.imp (fun n => And.intro (And.intro n.1 n.2.1) (l _ n.2.1.1 n.2.2)) fun n => And.intro n.1 n.2.1
  obtain ⟨-, -, ⟨-, o3, o4, -, o5⟩, -, o1, o2, -⟩ := of_decide_eq_true ok
  obtain ⟨bits, rules, -, -⟩ := h
  unfold Entry.rooms; split
  next s =>
    have is : E.cell = Store.reading := by rw [cell, s]; rfl
    rw [is] at bits rules n; replace o1 := o1 s
    obtain ⟨j, hj⟩ := hot_state bits (by decide) (rules (hot 30 7) (by simp [Store.reading]))
    obtain ⟨i, hi⟩ := hot_state bits (by decide) (rules (hot 37 7) (by simp [Store.reading]))
    rw [show Store.reading.level.val c = 8 * j + i by simp [Store.reading, Store.level, State.state hj, State.state hi], show Store.reading.unit = 134 from rfl, ← is] at n
    obtain ⟨m, e, hm⟩ : ∃ m : ℕ, j + ((E.high / 8 : ℕ) + 1) * E.cell.outer.val c = m ∧ (E.cell.outer.val c = 0 ∧ m = j ∨ E.cell.outer.val c = 1 ∧ m = E.high / 8 + 8) := by
      have := hj.1; have := hi.1; rcases n with n | n; exacts [⟨j, by simp [n.1.1], .inl ⟨n.1.1, rfl⟩⟩, ⟨_, by rw [n.1]; omega, .inr ⟨n.1, rfl⟩⟩]
    refine ⟨(if m + k1 < E.high / 8 + 1 then 1 else 0) + 2 * if i + k2 < 7 then 1 else 0, fun b a a1 a2 r => ?_⟩
    have w (k) (m : k < 44) := a k (is ▸ m)
    replace hj : State b 30 7 j := ⟨hj.1, fun k m => (w _ (by omega)).trans (hj.2 k m)⟩
    replace hi : State b 37 7 i := ⟨hi.1, fun k m => (w _ (by omega)).trans (hi.2 k m)⟩
    have := hj.1; have := hi.1; have := a2.1; have r0 := r 0 (by rw [is]; decide); have r1 := r 1 (by rw [is]; decide)
    have rows : ∀ k, ∀ x ∈ ((List.range 7).map (fun i => among 30 7 (· = i)) ++ [plane 36 - E.cell.outer])[k]?, x.val b = if k = m then 1 else 0 := fun k x y => by
      have : k < 8 := by simpa using (List.getElem?_eq_some_iff.1 y).1
      have : b 36 = _ := hj.2 6 (by omega)
      interval_cases k <;> cases y <;> simp only [State.among hj, val_sub, val_plane, (f a).2, decide_eq_true_eq] <;> omega
    have a0 : (state 30 7 + ((E.high / 8 : ℕ) + 1 : ℤ) * E.cell.outer).val b = m := by simp only [val_add, val_mul, State.state hj, (f a).2, e]
    simp only [List.forall_mem_cons, val_never, val_plane, bit, add_zero, mul_eq_zero] at r0 r1 ⊢
    exact ⟨under_of a1 a0 rows (by simp; omega) (by simp; omega), under_of a1 a0 rows (by simp; omega) (by rw [val_plane]; omega), under_of a2 (State.state hi) (fun k x m => by
      obtain ⟨m, rfl⟩ := List.getElem?_eq_some_iff.1 m; simp [State.among hi, eq_comm]) (by simp; omega) (by rw [val_plane]; omega), by omega, nofun⟩
  next s =>
    have is : E.cell.room = 6 := by rw [cell, s]; rfl
    have : E.cell.unit = 144 := by rw [cell, s]; rfl
    refine ⟨(E.cell.level.val c + 40 * E.cell.outer.val c + max (-87) (min (8 * k1 - E.high : ℤ) 0) + k2) / 2, fun b a a1 a2 r => ?_⟩
    have := a2.1
    simp only [List.forall_mem_singleton, val_bitRule, val_add, val_sub, val_mul, val_number, a1.pick, State.state a2, f a, mul_eq_zero, (spell_congr (first' := 0) fun k m => (r k (is ▸ m)).trans (by rw [zero_add])).trans (spell_bit _ 6)]
    omega
  next s =>
    refine ⟨0, fun b a a1 a2 _ => ?_⟩
    have := a2.1; have := o2 s; have : E.cell.level.val c = 0 := by rw [cell, s]; rfl
    simp only [List.forall_mem_singleton, val_never, val_sub, Lin.val_one, f a, State.among a1, mul_eq_zero, decide_eq_true_eq]; omega
  next s =>
    refine ⟨0, fun b a a1 a2 _ => ?_⟩
    have := a2.1; have := o4 s; have : E.cell.level.val c = 0 := by rw [cell, s]; rfl
    simp only [List.forall_mem_singleton, val_never, val_sub, Lin.val_one, f a, State.among a1, mul_eq_zero, decide_eq_true_eq]; omega
  next s =>
    have is : E.cell = Square.reading := by rw [cell, s]; rfl
    rw [is] at bits rules n ⊢; replace o3 := o3 s
    obtain ⟨i, F⟩ := Square.facts bits rules
    simp only [Square.reading, val_add, val_plane, State.state F.lower] at n
    refine ⟨if (if c 14 + c 15 = 0 then i else 8) + k2 < 8 then 1 else 0, fun b a a1 a2 r => ?_⟩
    have w (k) (m : k < 22) : b k = c k := a k m
    have G : Square.Facts b i := ⟨⟨F.lower.1, fun k m => (w _ (by omega)).trans (F.lower.2 k m)⟩,
      by simpa only [w, Nat.reduceLT, spell_congr fun k (m : k < 11) => w (1 + k) (by omega)] using F.kind, by simpa only [w, Nat.reduceLT] using F.many⟩
    have := F.lower.1; have := a2.1; have r0 := r 0 (by decide); have p := G.rows
    simp only [w, Nat.reduceLT] at p
    generalize hm : (if c 14 + c 15 = 0 then i else 8) = m at p r0
    replace hm : c 14 + c 15 = 0 ∧ m = i ∨ c 14 + c 15 ≠ 0 ∧ m = 8 := by split_ifs at hm <;> omega
    simp only [List.forall_mem_cons, val_never, val_plane, bit, add_zero, mul_eq_zero, State.among a1, Square.reading, val_add, val_sub, Lin.val_one, w, Nat.reduceLT, decide_eq_true_eq] at r0 ⊢
    exact ⟨by omega, under_of a2 p.1 p.2 (show m < 7 ∨ _ by omega) (by rw [val_plane]; omega), by omega, nofun⟩
  next s =>
    have is : E.cell = Floor.reading := by rw [cell, s]; rfl
    rw [is] at bits rules n; replace o5 := o5 s
    obtain ⟨j, hj⟩ := hot_state bits (by decide) (rules (hot 30 7) (by simp [Floor.reading, Store.reading]))
    obtain ⟨i, hi⟩ := hot_state bits (by decide) (rules (hot 37 7) (by simp [Floor.reading, Store.reading]))
    rw [show Floor.reading.level.val c = 8 * j + i by simp [Floor.reading, Store.reading, Store.level, State.state hj, State.state hi], show Floor.reading.unit = 134 from rfl, ← is] at n
    obtain ⟨m, e, hm⟩ : ∃ m : ℕ, j + ((E.high / 8 : ℕ) + 1) * E.cell.outer.val c = m ∧ (E.cell.outer.val c = 0 ∧ m = j ∨ E.cell.outer.val c = 1 ∧ m = E.high / 8 + 8) := by
      have := hj.1; have := hi.1; rcases n with n | n; exacts [⟨j, by simp [n.1.1], .inl ⟨n.1.1, rfl⟩⟩, ⟨_, by rw [n.1]; omega, .inr ⟨n.1, rfl⟩⟩]
    refine ⟨(if m + k1 < E.high / 8 + 1 then 1 else 0) + 2 * if i + k2 < 7 then 1 else 0, fun b a a1 a2 r => ?_⟩
    have w (k) (m : k < 44) := a k (is ▸ m)
    replace hj : State b 30 7 j := ⟨hj.1, fun k m => (w _ (by omega)).trans (hj.2 k m)⟩
    replace hi : State b 37 7 i := ⟨hi.1, fun k m => (w _ (by omega)).trans (hi.2 k m)⟩
    have := hj.1; have := hi.1; have := a2.1; have r0 := r 0 (by rw [is]; decide); have r1 := r 1 (by rw [is]; decide)
    have rows : ∀ k, ∀ x ∈ ((List.range 7).map (fun i => among 30 7 (· = i)) ++ [plane 36 - E.cell.outer])[k]?, x.val b = if k = m then 1 else 0 := fun k x y => by
      have : k < 8 := by simpa using (List.getElem?_eq_some_iff.1 y).1
      have : b 36 = _ := hj.2 6 (by omega)
      interval_cases k <;> cases y <;> simp only [State.among hj, val_sub, val_plane, (f a).2, decide_eq_true_eq] <;> omega
    have a0 : (state 30 7 + ((E.high / 8 : ℕ) + 1 : ℤ) * E.cell.outer).val b = m := by simp only [val_add, val_mul, State.state hj, (f a).2, e]
    simp only [List.forall_mem_cons, val_never, val_plane, bit, add_zero, mul_eq_zero] at r0 r1 ⊢
    exact ⟨under_of a1 a0 rows (by simp; omega) (by simp; omega), under_of a1 a0 rows (by simp; omega) (by rw [val_plane]; omega), under_of a2 (State.state hi) (fun k x m => by
      obtain ⟨m, rfl⟩ := List.getElem?_eq_some_iff.1 m; simp [State.among hi, eq_comm]) (by simp; omega) (by rw [val_plane]; omega), by omega, nofun⟩
  next => exact ⟨0, nofun⟩
theorem Named.strict (h : E.Named c S) (ok : E.fine) (g : Grid E.point S) (tail : ℕ → ℤ) : ∃ b, (∀ k < E.cell.width, b k = c k) ∧ (fun k => b (E.width + k)) = tail ∧ E.Strict b S := by
  obtain ⟨o, -, o1, o2, -⟩ := of_decide_eq_true (id ok); obtain ⟨-, ⟨t, last⟩, -⟩ := of_decide_eq_true (id o)
  have grid : Grid E.point (S - E.boundary c) := g.sub (.add (.mono ⟨_, rfl⟩ o2) (.mono ⟨E.cell.E1.val c * E.cell.E2.val c * E.cell.edge.val c * 2 ^ E.cell.edgeUnit, by rw [scale]; push_cast; ring⟩ o1))
  obtain ⟨k, hk, l, d⟩ := distance ok grid (h.near.elim (fun n => n.2.2.mono (by have := n.2.1; unfold first; omega)) (·.2.2))
  obtain ⟨r, hr⟩ := h.rooms o (k1 := k / 8) (k2 := k % 8) fun x y z => by have := l x y z; omega
  have fl := Int.floor_le ((S - E.boundary c) / 2 ^ (-E.first - 4 * k)); have fl' := Int.lt_floor_add_one ((S - E.boundary c) / 2 ^ (-E.first - 4 * k))
  generalize ⌊(S - E.boundary c) / 2 ^ (-E.first - 4 * k)⌋ = y at *
  obtain ⟨m, e, m0, m1⟩ : ∃ m : ℕ, let s := E.cell.side.val c; y = m + 32 * (1 - if k / 8 = E.tops then 1 else 0) - 576 * s ∧ (s = 0 ∧ m < 480 ∨ s = 1 ∧ 32 ≤ m ∧ m < 512) ∧ (k / 8 = E.tops → s + k % 8 + m = 0) := by
    refine ⟨(y - 32 + 576 * E.cell.side.val c).toNat, ?_⟩
    rcases d with d | d <;> rcases h.side with s | s <;> unfold tops
    exacts [by omega, absurd d.1 s.2.ne, by have := d.2.1 s.2; omega, by have := d.2.2 s.2; omega]
  let b i := if i < E.d then c i else if i < E.k2 then bit m (i - E.d) else if i < E.room then (if i + 1 = E.k2 + k % 8 then 1 else 0) else if i < E.k1 then bit r (i - E.room) else if i < E.width then (if i + 1 = E.k1 + k / 8 then 1 else 0) else tail (i - E.width)
  have p : E.k2 = E.d + 9 ∧ E.room = E.d + 16 ∧ E.k1 = E.room + E.cell.room ∧ E.width = E.k1 + E.tops := ⟨rfl, rfl, rfl, rfl⟩
  have a (i) (x : i < E.cell.width) : b i = c i := if_pos x
  have a1 : State b E.k1 E.tops (k / 8) := ⟨by unfold tops; omega, fun i _ => by simp only [b]; split_ifs <;> omega⟩
  have a2 : State b E.k2 7 (k % 8) := ⟨by omega, fun i _ => by simp only [b]; split_ifs <;> omega⟩
  have a3 (i) (x : i < 9) : b (E.d + i) = bit m i := by simp only [b]; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have a4 : spell b E.d 9 = m := (spell_congr (first' := 0) fun k m => (a3 k m).trans (by rw [zero_add])).trans ((spell_bit _ 9).trans (by omega))
  have sd : E.cell.side.val b = E.cell.side.val c := val_congr fun x y => a _ (E.shape.inside.2 _ (.head _) x y)
  have φ : E.phi b S = (S - E.boundary c) / 2 ^ (-E.first - 4 * k) - y := by
    simp only [phi, D, B1, B2, zero, val_add, val_sub, val_mul, val_number, Lin.val_one, State.among a1, a1.pick, a2.pick, decide_eq_true_eq, (h.congr a).2.1, a4, sd, ← e]; push_cast
    rw [show (16 : ℚ) = 2 ^ 4 by norm_num, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero, div_eq_mul_inv, ← zpow_neg]; congr 3; omega
  refine ⟨b, a, funext fun i => by simp only [b, Nat.add_sub_cancel_left]; split_ifs <;> omega, ⟨⟨fun i _ => ?_, ?_⟩, (h.congr a).2.1 ▸ grid, by rw [φ, abs_le]; constructor <;> linarith⟩, by rw [φ]; constructor <;> linarith, ?_⟩
  · simp only [b]; split_ifs with x <;> first | exact h.bits i x | exact bit_bits _ _ _ (Nat.lt_succ_self _) | simp
  · simp only [Entry.rules, List.forall_mem_append, List.forall_mem_cons, State.hot a1, State.hot a2, val_never, zero, State.among a1, val_add, sd, number, a2.weighed, decide_eq_true_eq, mul_eq_zero]
    exact ⟨⟨(h.congr a).1.rules, trivial, trivial, by rw [← number, val_number, a4]; split_ifs <;> omega, nofun⟩,
      hr b a a1 a2 fun i x => by simp only [b]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]⟩
  simp only [short, val_sub, val_weighed, sd, Finset.sum_range_succ, Finset.sum_range_zero, add_assoc, Nat.reduceAdd, a3 5, a3 6, a3 7, a3 8, Nat.reduceLT, Pi.one_apply]
  have := (show ∀ m < 512, let s := bit (m : ℕ) 5 + bit m 6 + bit m 7 + bit m 8; (if 32 ≤ m then 1 else 0) ≤ s ∧ s ≤ if m < 480 then 3 else 4 by decide +kernel) m (by omega); omega
theorem sign_named (s : E.shape = .sign) (h : 0 ≤ S) (w : Within S (9 - E.first)) : E.Named 0 S := by
  have : E.boundary 0 = 0 := by simp [boundary, cell, s, Shape.reading]
  exact ⟨fun _ _ => .inl rfl, by simp [cell, s, Shape.reading], by simpa [this, cell, s, Shape.reading], by simpa [this, cell, s, Shape.reading]⟩
theorem fraction_named (s : E.shape = .fraction) (h : 0 ≤ S ∧ S < 1) (r : ℤ) : E.Named (pack [(2, r), (1, ⌊2 * S⌋)]) S := by
  have f : ⌊S / 2 ^ (-1 : ℤ)⌋ = ⌊2 * S⌋ := by congr 1; ring
  have l : 0 ≤ ⌊2 * S⌋ ∧ ⌊2 * S⌋ < 2 := ⟨Int.floor_nonneg.2 (by linarith), Int.floor_lt.2 (by push_cast; linarith)⟩
  have p : pack [(2, r), (1, ⌊2 * S⌋)] 2 = ⌊2 * S⌋ := by simp [pack, bit]; omega
  have := in_half f (side := ⌊2 * S⌋) (by omega)
  rw [show (⌊2 * S⌋ + ⌊2 * S⌋ : ℤ) * (2 : ℚ) ^ (-1 : ℤ) = E.boundary (pack [(2, r), (1, ⌊2 * S⌋)]) by simp [boundary, cell, s, Shape.reading, p]; ring] at this
  exact ⟨fun k _ => pack_bit _ k, by simp [cell, s, Shape.reading], by simpa [cell, s, Shape.reading, p] using this.1, .inl (by simpa [cell, s, Shape.reading] using this.2)⟩
end Entry
theorem entries_fine : ∀ E ∈ entries, E.fine ∧ E.second.fine := by decide +kernel
end KL.Bf16
