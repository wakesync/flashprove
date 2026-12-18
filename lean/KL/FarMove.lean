-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarMove.lean: a request's chunks keep the rules of one long slot. -/
import KL.FarEnds
import KL.ModelAlone
namespace KL.Far
open Finset Function Spec Ends
open Model (planes rowTables sum_one placeAt)
namespace Seats.ok
variable {B : Seats} (h : B.ok)
include h
theorem number_inj {c s a b} (hs : s < B.slots) (hb : b < B.slots) : B.number c s = B.number a b ↔ c = a ∧ s = b :=
  ⟨fun e => ⟨(h.seat_number hs).1.symm.trans (e ▸ (h.seat_number hb).1), (h.seat_number hs).2.symm.trans (e ▸ (h.seat_number hb).2)⟩, fun e => e.1 ▸ e.2 ▸ rfl⟩
theorem sum_seats (F : ℕ → ℤ) : ∑ c ∈ range B.cards, ∑ s ∈ range B.slots, F (B.number c s) = ∑ n ∈ range B.count, F n := by
  rw [← sum_product']
  exact sum_nbij' (fun q => B.number q.1 q.2) (fun n => (B.cardOf n, B.slotOf n)) (by simp +contextual [h.number_lt]) (by simp +contextual [h.seat_lt]) (by simp +contextual [h.seat_number])
    (by simp [h.number_seat]) fun _ _ => rfl
end Seats.ok
theorem next_chunk {u v x y n lag : ℕ} (z : u ≠ v) (hy : y < n) (hx : x < n) (hl : lag ≤ n) : v * n + x + lag = u * n + y ↔ u = v + 1 ∧ x + lag = n + y := by
  refine ⟨fun g => ?_, fun g => by rw [g.1, add_mul]; omega⟩
  rcases Nat.lt_or_gt_of_ne z with l | l
  · have := Nat.mul_le_mul_right n (show u + 1 ≤ v from l); rw [add_mul] at this; omega
  · rcases (show v + 1 ≤ u from l).eq_or_lt with rfl | l; · rw [add_mul] at g; omega
    have := Nat.mul_le_mul_right n (show v + 2 ≤ u from l); rw [add_mul] at this; omega
namespace Whole
/-- A request of k chunks in one slot. -/
abbrev lone (X : Whole) (k : ℕ) : Model := { X.ends with cards := 1, slots := 1, spans := k * X.B.spans, rows := 32 * (k * X.B.spans), atOnce := 1 }
theorem crossing_nil {S : Model} (h : S.spread = false ∧ S.test.more = [] ∧ S.test.window = 1 := by exact ⟨rfl, rfl, rfl⟩) : S.crossing = [] := by
  have : (S.hitting 0).1 = 1 := by unfold Model.hitting; by_cases z : S.pool = 3 <;> simp [Model.many, Model.probeAt, h, z]
  simp [Model.crossing, Model.windows, Model.firsts, Model.many, h, this]
/-- A world with a layout. -/
structure Laid (X : Whole) (P : Plan) (W : World) : Prop where
  (ok : X.ok) (admits : X.B.admits P) (data : Based (X.data ++ X.layout P) W)
section
variable (X : Whole) (W V : World) (f k : ℕ)
abbrev cardAt (t : ℕ) : ℕ := X.B.cardOf (f + t / X.B.rows)
abbrev slotAt (t : ℕ) : ℕ := X.B.slotOf (f + t / X.B.rows)
/-- The row's place among those of its card. -/
def placeOf (t : ℕ) : ℕ := X.slotAt f t * X.B.rows + t % X.B.rows
def scored (t i : ℕ) : ℤ := let a := planes W (Model.cell "score" (X.placeOf f t / X.piece)) [X.cardAt f t, X.placeOf f t % X.piece]; let b := planes W (Model.cell "pads") [X.cardAt f t, X.slotAt f t, t % X.B.rows]
  if i < 24 then a i else if i < 36 then b (i - 24) else if i < 39 then a (i - 12) else if i = 39 then b 12 else a (i - 13)
/-- V is the world as the request of chunks f to f + k sees it. -/
structure Sees : Prop where
  based : Based (X.lone k).data V
  fixed : ∀ i key l, V ⟨.weight, i, key⟩ l = W ⟨.weight, i, key⟩ l ∧ V ⟨.guard, i, key⟩ l = W ⟨.guard, i, key⟩ l
  tables : ∀ key ∈ rowTables, ∀ i x y t l, t < k * X.B.rows → planes V (Model.cell key i) (x :: y :: t :: l) = planes W (Model.cell key i) (X.cardAt f t :: X.slotAt f t :: t % X.B.rows :: l)
  steps : ∀ x y t l, t < k * X.B.rows → V (Model.cell "safeguard/steps") (x :: y :: t :: l) = W (Model.cell "safeguard/steps") (X.cardAt f t :: X.slotAt f t :: t % X.B.rows :: l)
  words : ∀ l, planes V (Model.cell "safeguard/words") l = planes W (Model.cell "safeguard/words") l
  score : ∀ x y t, t < k * X.B.rows → ∀ i < 55, planes V (Model.cell "score") [x, y, t] i = X.scored W f t i
  noise : ∀ x y t v, t < k * X.B.rows → planes V (Model.cell "noise") [x, y, t, v] = planes W (Model.cell "noise" (X.placeOf f t / X.piece)) [X.cardAt f t, X.placeOf f t % X.piece, v] ∧
    V (Model.cell "noise#stored") [x, y, t, v] = W (Model.cell "noise#stored" (X.placeOf f t / X.piece)) [X.cardAt f t, X.placeOf f t % X.piece, v]
  own : (∀ l, V ⟨.own, 0, "number"⟩ l = if l.headD 0 = 0 then W ⟨.own, 0, "number"⟩ [X.holder f] else 0) ∧ ∀ key, key ≠ "number" → V ⟨.own, 0, key⟩ = W ⟨.own, 0, key⟩
def Still (v : Var) : Prop := v.name < 60 ∧ v.name ∉ [0, 1, 40, 41, 42, 43]
/-- Row p of the long slot is spot n, and the other axes agree. -/
structure Link (p n : ℕ) (e e' : Env) : Prop where
  (ok : Ok e) (ok' : Ok e') (still : ∀ v, Still v → e' v = e v)
  (card : e' (X.card n) = X.cardAt f (e ((X.lone k).row p))) (slot : e' (X.slot n) = X.slotAt f (e ((X.lone k).row p))) (row : e' (X.row n) = e ((X.lone k).row p) % X.B.rows)
def Same (p n : ℕ) (a b : Ex) : Prop := ∀ e e', X.Link f k p n e e' → a.val V e = b.val W e'
end
/-- Chunks f to f + k are those of the request. -/
structure Run (X : Whole) (P : Plan) (W V : World) (f k : ℕ) : Prop extends Laid X P W, Sees X W V f k where
  room : (0 < k ∧ k ≤ X.B.parts) ∧ f + k ≤ X.B.count
  run : ∀ n < X.B.count, X.B.owner P n = f ↔ f ≤ n ∧ n < f + k
variable {X : Whole} {P : Plan} {W V : World} {e e' : Env} {f k p n t : ℕ} {a a' b b' : Ex}
local notation "T" => lone X k
theorem sizes : X.S.cards = X.B.cards ∧ X.S.slots = X.B.slots ∧ X.S.rows = X.B.rows ∧ (T).rows = k * X.B.rows := ⟨rfl, rfl, rfl, by simp only [Seats.rows]; ring⟩
namespace Laid
variable (A : Laid X P W)
include A
theorem seats : X.B.ok := A.ok.2.2.1
theorem known : Based X.S.data W := A.data.mono fun _ m => List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ m))
theorem spot (he : Ok e) (n) : e (X.card n) < X.B.cards ∧ e (X.slot n) < X.B.slots ∧ e (X.row n) < X.B.rows :=
  ⟨Nat.lt_of_le_sub_one A.seats.1 (he _), Nat.lt_of_le_sub_one A.seats.2.2.1 (he _), Nat.lt_of_le_sub_one A.seats.rows_pos (he _)⟩
theorem pairs {c s c' s'} (h : c < X.B.cards ∧ s < X.B.slots) (h' : c' < X.B.cards ∧ s' < X.B.slots) :
    (W (Model.datum "ends/follows") [c, s, c', s'] = if X.B.request P c s = X.B.request P c' s' ∧ X.B.number c s = X.B.number c' s' + 1 then 1 else 0) ∧
    (W (Model.datum "ends/same") [c, s, c', s'] = if X.B.request P c s = X.B.request P c' s' then 1 else 0) ∧ W (Model.datum "ends/starts") [c, s] = if X.B.part P c s = 0 then 1 else 0 := by
  have m (i) {q} (g : (X.layout P).drop (seatData X.K X.B P).length = q) (x) (z : q[i]? = some x) := A.data.data x (List.mem_append_right _ (List.mem_of_mem_drop (g ▸ List.mem_of_getElem? z)))
  have g := List.drop_left (l₁ := seatData X.K X.B P) (l₂ := (X.layout P).drop (seatData X.K X.B P).length)
  have l : List.Forall₂ (· ≤ ·) [c, s, c', s'] [X.B.cards - 1, X.B.slots - 1, X.B.cards - 1, X.B.slots - 1] := by simp; omega
  exact ⟨by simpa using m 0 List.drop_left _ rfl _ l, by simpa using m 1 List.drop_left _ rfl _ l, by simpa using m 2 List.drop_left _ rfl [c, s] (by simp; omega)⟩
theorem across {lag m} (hl : lag = 1 ∨ lag = 2) (he : Ok e) (hn : n = 0 ∨ n = 70) (hm : m = n + 74) :
    (Ex.sums [placeAt 60, placeAt 61] (.tie (var (X.row n)) (var (placeAt 60)) * .tie (var (X.row m)) (shift (X.S.rows - 32) (placeAt 61)) * .leaf (Model.datum "ends/across" lag) (Nemotron.each [placeAt 60, placeAt 61]))).val W e =
      if e (X.row m) + lag = X.B.rows + e (X.row n) then 1 else 0 := by
  have r := (A.spot he n).2.2; have r' := (A.spot he m).2.2
  have m3 (i j) (hi : i ≤ 31) (hj : j ≤ 31) := A.data.data (Model.datum "ends/across" lag, [31, 31], fun l => if 32 + l.headD 0 = l.getD 1 0 + lag then 1 else 0)
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem (by simpa using hl))))) [i, j] (.cons hi (.cons hj .nil))
  have big : 32 ≤ X.B.rows := Nat.le_mul_of_pos_right _ A.seats.2.2.2.1
  have ne : (X.row n).name ≠ 60 ∧ (X.row n).name ≠ 61 ∧ (X.row m).name ≠ 60 ∧ (X.row m).name ≠ 61 := by rcases hn with rfl | rfl <;> simp [hm]
  generalize X.row n = u at *; generalize X.row m = v at *
  rw [Ex.sums_cons, Ex.val_sum, sum_congr rfl (g := fun i => if i = e u ∧ e v + lag = X.B.rows + e u then 1 else 0) fun i hi => ?_]
  · split_ifs with z; · simp [z]; omega
    simp [z]
  rw [Ex.sums_cons, Ex.val_sum, sum_congr rfl (g := fun j => if j = e v - (X.B.rows - 32) ∧ i = e u ∧ e v + lag = X.B.rows + e u then 1 else 0) fun j hj => ?_]
  · split_ifs with z; · simp [z]; omega
    simp [z]
  have := mem_range.1 hi; have := mem_range.1 hj
  simp only at m3
  simp [ne, m3 i j (by simp at *; omega) (by simp at *; omega), sizes (k := 0)]; split_ifs <;> first | rfl | omega
theorem behind {lag m} (hl : lag = 1 ∨ lag = 2) (he : Ok e) (hn : n = 0 ∨ n = 70) (hm : m = n + 74) : (X.behind lag n m).val W e =
    if X.B.request P (e (X.card n)) (e (X.slot n)) = X.B.request P (e (X.card m)) (e (X.slot m)) ∧
      X.B.number (e (X.card m)) (e (X.slot m)) * X.B.rows + e (X.row m) + lag = X.B.number (e (X.card n)) (e (X.slot n)) * X.B.rows + e (X.row n) then 1 else 0 := by
  obtain ⟨c, s, r⟩ := A.spot he n; obtain ⟨c', s', r'⟩ := A.spot he m
  have m1 := A.known.data (Model.datum "ends/back" lag, [X.S.held - 1, X.S.held - 1], fun l => if l.getD 1 0 = l.headD 0 - lag then 1 else 0)
    (by rcases hl with rfl | rfl <;> simp only [Model.data, List.mem_append, List.flatMap_cons, List.mem_cons, true_or, or_true]) [e (X.row n), e (X.row m)] (.cons (he _) (.cons (he _) .nil))
  have m2 := A.known.data (Model.datum "ends/inside" lag, [X.S.held - 1], fun l => if lag ≤ l.headD 0 then 1 else 0)
    (by rcases hl with rfl | rfl <;> simp only [Model.data, List.mem_append, List.flatMap_cons, List.mem_cons, true_or, or_true]) [e (X.row n)] (.cons (he _) .nil)
  have big : lag ≤ X.B.rows := le_trans (by omega) (Nat.le_mul_of_pos_right 32 A.seats.2.2.2.1)
  have inj := A.seats.number_inj (c := e (X.card n)) (a := e (X.card m)) s s'
  simp only at m1 m2
  simp only [Whole.behind, Ex.val_add, Ex.val_mul, A.across hl he hn hm, Ex.val_tie, val_var, Ex.val_leaf, Nemotron.vals_each, List.map, m1, m2, datum, (A.pairs ⟨c, s⟩ ⟨c', s'⟩).1, List.getD_cons_succ, List.getD_cons_zero, List.headD_cons]
  clear m1 m2 hn hm c s c' s' he
  generalize e (X.row n) = y at *; generalize e (X.row m) = x at *; generalize e (X.card n) = c at *; generalize e (X.card m) = c' at *; generalize e (X.slot n) = s at *; generalize e (X.slot m) = s' at *
  by_cases z : X.B.number c s = X.B.number c' s'
  · obtain ⟨rfl, rfl⟩ := inj.1 z; simp only [if_true, true_and]; split_ifs <;> first | rfl | omega
  rw [show ((if c = c' then 1 else 0) * if s = s' then 1 else 0 : ℤ) = 0 by rw [ite_mul, one_mul, zero_mul, ← ite_and, if_neg (mt inj.2 z)]]
  simp only [next_chunk z r r' big, zero_mul, zero_add, ite_mul, one_mul, ← ite_and, and_assoc]
theorem chunk (he : Ok e) : let c := e X.S.card; let s := e X.S.slot; X.holder (X.B.request P c s) < X.requests ∧ ∀ holder a, (X.held holder a).val W e =
    W ⟨.own, 0, holder⟩ [X.holder (X.B.request P c s)] * a.val W (update (update e X.client (X.holder (X.B.request P c s))) X.part (X.B.part P c s)) := by
  intro c s
  obtain ⟨hc, hs, -⟩ : c < X.B.cards ∧ s < X.B.slots ∧ _ := A.spot he 0
  have p := A.seats.part_lt A.admits hc hs; have n := A.seats.number_lt hc hs; have o := (Seats.owner_le A.admits n).1; have all := A.ok.2.2.2.1.2.1
  have lt : X.holder (X.B.request P c s) < X.requests := by
    unfold holder Seats.request; split_ifs at all ⊢; · omega
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
  refine ⟨lt, fun holder a => ?_⟩
  have m (i j) (hi : i < X.requests) (hj : j < X.B.parts) : W (Model.datum "ends/chunks") [X.B.slots * c + s, X.B.parts * i + j] = if i = X.holder (X.B.request P c s) ∧ j = X.B.part P c s then 1 else 0 := by
    have := A.data.data _ (List.mem_append_right _ (List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.head _)))))) [X.B.slots * c + s, X.B.parts * i + j]
      (.cons (Nat.le_sub_one_of_lt (by nlinarith)) (.cons (Nat.le_sub_one_of_lt (by nlinarith)) .nil))
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.mul_add_div A.seats.2.2.1, Nat.mul_add_mod, Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hs, add_zero] at this
    rw [this]; exact if_congr (digit_eq hj p) rfl rfl
  refine sum_one (v := X.client) (g := fun i => W ⟨.own, 0, holder⟩ [i] * a.val W (update (update e X.client i) X.part (X.B.part P c s))) (Nat.le_sub_one_of_lt lt) fun i hi =>
    sum_one (v := X.part) (g := fun j => _ * (W ⟨.own, 0, holder⟩ [i] * a.val W (update (update e X.client i) X.part j))) (Nat.le_sub_one_of_lt p) fun j hj => ?_
  simp only at hi hj
  simp [Model.size_eq hs, Model.size_eq p, sizes (k := 0), c, s, m i j (by omega) (by omega), ite_and]
theorem inPiece {j} (he : Ok e) (hj : j < X.turns) : let u := j * X.piece + e X.line; u / X.B.rows < X.B.slots ∧ u % X.B.rows < X.B.rows ∧ e X.line < X.piece ∧
    ∀ W a, (X.picked j a).val W e = a.val W (update (update e X.S.slot (u / X.B.rows)) X.S.row (u % X.B.rows)) := by
  intro u
  have l : e X.line < X.piece := Nat.lt_of_le_sub_one A.ok.2.2.2.2.1 (he _)
  have r := A.seats.rows_pos
  have s : u / X.B.rows < X.B.slots := Nat.div_lt_of_lt_mul (by have := Nat.div_mul_le_self (X.B.slots * X.B.rows) X.piece
                                                                have := Nat.mul_le_mul_right X.piece (show j + 1 ≤ X.B.slots * X.B.rows / X.piece from hj); rw [add_mul] at this; rw [mul_comm]; omega)
  refine ⟨s, Nat.mod_lt _ r, l, fun W a => sum_one (v := X.S.slot) (g := fun i => a.val W (update (update e X.S.slot i) X.S.row (u % X.B.rows))) (Nat.le_sub_one_of_lt s) fun i hi =>
    sum_one (v := X.S.row) (g := fun t => _ * a.val W (update (update e X.S.slot i) X.S.row t)) (Nat.le_sub_one_of_lt (Nat.mod_lt _ r)) fun t ht => ?_⟩
  have ht : t < X.B.rows := Nat.lt_of_le_sub_one r ht
  have : u = X.B.rows * i + t ↔ i = u / X.B.rows ∧ t = u % X.B.rows := by rw [← digit_eq ht (Nat.mod_lt u r), Nat.div_add_mod, eq_comm]
  simp [Model.size_eq r, sizes (k := 0), u, this]; simp [ite_and]
end Laid
theorem Same.add (h : X.Same W V f k p n a b) (h' : X.Same W V f k p n a' b') : X.Same W V f k p n (a + a') (b + b') := fun e e' o => congrArg₂ (· + ·) (h e e' o) (h' e e' o)
theorem Same.mul (h : X.Same W V f k p n a b) (h' : X.Same W V f k p n a' b') : X.Same W V f k p n (a * a') (b * b') := fun e e' o => congrArg₂ (· * ·) (h e e' o) (h' e e' o)
theorem Same.sub (h : X.Same W V f k p n a b) (h' : X.Same W V f k p n a' b') : X.Same W V f k p n (a - a') (b - b') := h.add (Same.mul (fun _ _ _ => rfl) h')
theorem Link.set (o : X.Link f k p n e e') {v : Var} {i} (hi : i ≤ v.top) (hv : Still v) (hp : p ∈ [40, 41, 42] ∧ (n = 0 ∨ 60 ≤ n)) : X.Link f k p n (update e v i) (update e' v i) := by
  have ne : v.name ≠ p ∧ v.name ≠ n ∧ v.name ≠ n + 1 ∧ v.name ≠ if n = 0 then 40 else n + 2 := by simp [Still] at hv hp; split_ifs <;> omega
  refine ⟨o.ok.update hi, o.ok'.update hi, fun u m => by simp only [update_apply, o.still u m], ?_, ?_, ?_⟩ <;> simp [ne.1.symm, ne.2.1.symm, ne.2.2.1.symm, ne.2.2.2.symm, o.card, o.slot, o.row]
theorem Same.sum {v : Var} (h : X.Same W V f k p n a b) (hv : Still v := by simp [Still]) (hp : p ∈ [40, 41, 42] ∧ (n = 0 ∨ 60 ≤ n) := by simp) : X.Same W V f k p n (.sum v a) (.sum v b) :=
  fun _ _ o => sum_congr rfl fun _ m => h _ _ (o.set (Nat.le_of_lt_succ (mem_range.1 m)) hv hp)
namespace Run
variable (A : Run X P W V f k)
include A
theorem fine : (T).ok := by
  obtain ⟨⟨-, -, -, -, l, o, -⟩, -, g⟩ := A.ok.1
  have := A.ok.2.2.2.1.1; have := Nat.mul_le_mul_right X.B.spans A.room.1.2; have := Nat.mul_pos A.room.1.1 A.seats.2.2.2.1
  have e : X.B.parts * X.B.spans = X.spans := by simp only [Seats.length, Seats.rows] at *; nlinarith
  exact ⟨⟨one_pos, by simp, one_pos, this, by simp only [ends] at l ⊢; nlinarith, o, nofun⟩, rfl, g.1, ⟨g.2.1.1, g.2.1.2.1, one_pos⟩, g.2.2⟩
theorem lt (he : Ok e) (p) : e ((T).row p) < k * X.B.rows := (Nat.lt_of_le_sub_one (Nat.mul_pos (by omega) (Nat.mul_pos A.room.1.1 A.seats.2.2.2.1)) (he _)).trans_eq sizes.2.2.2
/-- Row t of the request, and its seat. -/
theorem seat (ht : t < k * X.B.rows) : let c := X.cardAt f t; let s := X.slotAt f t
    (c < X.B.cards ∧ s < X.B.slots ∧ t % X.B.rows < X.B.rows) ∧ X.B.number c s = f + t / X.B.rows ∧ X.B.request P c s = f ∧ X.B.part P c s = t / X.B.rows := by
  have l : t / X.B.rows < k := Nat.div_lt_of_lt_mul (mul_comm k _ ▸ ht); have n : f + t / X.B.rows < X.B.count := by have := A.room; omega
  have r : X.B.request P (X.cardAt f t) (X.slotAt f t) = f := by rw [Seats.request, A.seats.number_seat]; exact (A.run _ n).2 ⟨Nat.le_add_right .., Nat.add_lt_add_left l _⟩
  exact ⟨⟨(A.seats.seat_lt n).1, (A.seats.seat_lt n).2, Nat.mod_lt _ A.seats.rows_pos⟩, A.seats.number_seat _, r, by rw [Seats.part, r, A.seats.number_seat, Nat.add_sub_cancel_left]⟩
/-- A row of a slot that the request holds. -/
theorem row {c s} (h : c < X.B.cards ∧ s < X.B.slots ∧ t < X.B.rows) (r : X.B.request P c s = f) : let u := X.B.part P c s * X.B.rows + t
    u < k * X.B.rows ∧ c = X.cardAt f u ∧ s = X.slotAt f u ∧ t = u % X.B.rows := by
  have a := A.seats.request_add A.admits h.1 h.2.1; have := (A.run _ (A.seats.number_lt h.1 h.2.1)).1 r
  have l := Nat.mul_le_mul_right X.B.rows (show X.B.part P c s + 1 ≤ k by omega); rw [add_mul] at l
  have := A.seats.at_row A.admits h.1 h.2.1 h.2.2
  simp only [Seats.at', r, List.cons.injEq, and_true] at this
  exact ⟨by omega, this.1.symm, this.2.1.symm, this.2.2.symm⟩
theorem link {q m} (o : X.Link f k p n e e') (ht : t < k * X.B.rows) (hq : q = 41 ∨ q = 42) (hm : 60 ≤ m) :
    X.Link f k q m (update e ((T).row q) t) (update (update (update e' (X.card m) (X.cardAt f t)) (X.slot m) (X.slotAt f t)) (X.row m) (t % X.B.rows)) := by
  obtain ⟨⟨a, b, c⟩, -⟩ := A.seat ht
  have z : m ≠ 0 := by omega
  refine ⟨o.ok.update (Nat.le_sub_one_of_lt (ht.trans_eq sizes.2.2.2.symm)), ((o.ok'.update (Nat.le_sub_one_of_lt a)).update (Nat.le_sub_one_of_lt b)).update (Nat.le_sub_one_of_lt c), fun v s => ?_, by simp [z], by simp [z], by simp⟩
  simp [Still] at s
  rw [Nemotron.update_other (by simp [z]; omega), Nemotron.update_other (by simp; omega), Nemotron.update_other (by simp; omega), Nemotron.update_other (by simp; omega), o.still v (by simpa [Still])]
theorem back {lag} {a b : ℕ → Ex} (h : X.Same W V f k 41 (n + 74) (a 41) (b (n + 74))) (hl : lag = 1 ∨ lag = 2 := by simp) (hp : p = 40 ∧ n = 0 ∨ p = 42 ∧ n = 70 := by simp) :
    X.Same W V f k p n ((T).back lag a p) (X.back lag b n) := fun e e' o => by
  have ht := A.lt o.ok p; generalize u : e ((T).row p) = t at ht
  obtain ⟨-, n1, r1, -⟩ := A.seat ht; have ht' := (Nat.sub_le t lag).trans_lt ht; obtain ⟨⟨c2, s2, t2⟩, n2, r2, -⟩ := A.seat ht'
  rw [Model.back_val A.based A.fine hl (by omega) (by rw [u]; exact ht.trans_eq sizes.2.2.2.symm), u, h _ _ (A.link o ht' (.inl rfl) (by omega))]
  let F (c s r : ℕ) := (if lag ≤ t then 1 else 0) * (b (n + 74)).val W (update (update (update e' (X.card (n + 74)) c) (X.slot (n + 74)) s) (X.row (n + 74)) r)
  refine .trans (by simp [F]) (sum_one (v := X.card (n + 74)) (g := fun c => F c (X.slotAt f (t - lag)) ((t - lag) % X.B.rows)) (Nat.le_sub_one_of_lt c2) fun c hc =>
    sum_one (v := X.slot (n + 74)) (g := fun s => _ * F c s ((t - lag) % X.B.rows)) (Nat.le_sub_one_of_lt s2) fun s hs => sum_one (v := X.row (n + 74)) (g := fun r => _ * (_ * F c s r)) (Nat.le_sub_one_of_lt t2) fun r hr => ?_).symm
  have g := ((o.ok'.update hc).update hs).update hr
  have q := A.spot g (n + 74)
  rw [List.foldr_nil, Ex.val_mul, A.behind hl g (by omega) rfl]
  simp only [F, ← mul_assoc, ite_mul, one_mul, zero_mul, ← ite_and]
  refine if_congr ?_ rfl rfl
  have : n ≠ n + 74 + 1 ∧ n ≠ n + 74 + 2 ∧ n + 1 ≠ n + 74 + 2 ∧ (if n = 0 then 40 else n + 2) ≠ n + 74 ∧ (if n = 0 then 40 else n + 2) ≠ n + 74 + 1 ∧ (if n = 0 then 40 else n + 2) ≠ n + 74 + 2 := by split_ifs <;> omega
  simp [this, o.card, o.slot, o.row, u, n1, r1] at q ⊢
  have d := Nat.div_add_mod' t X.B.rows; have d' := Nat.div_add_mod' (t - lag) X.B.rows
  refine ⟨fun ⟨x, y⟩ => ?_, fun ⟨x, y, z, w⟩ => by rw [x, y, z, r2, n2, add_mul, add_mul]; omega⟩
  obtain ⟨-, y1, y2, y3⟩ := A.row q x.symm
  have := A.seats.request_add A.admits q.1 q.2.1
  rw [← this, ← x, add_mul, add_mul] at y
  rw [show t - lag = X.B.part P c s * X.B.rows + r by omega]; exact ⟨y3, y2, y1, by omega⟩
/-- Sums over the request's slots. -/
theorem inSlots (F : ℕ → ℤ) : ∑ c ∈ range X.B.cards, ∑ s ∈ range X.B.slots, (if X.B.request P c s = f then F (X.B.part P c s) else 0) = ∑ i ∈ range k, F i := by
  refine (A.seats.sum_seats fun n => if X.B.owner P n = f then F (n - X.B.owner P n) else 0).trans ?_
  rw [← sum_filter, show {n ∈ range X.B.count | X.B.owner P n = f} = Ico f (f + k) from ?_, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  · exact sum_congr rfl fun i m => by rw [(A.run _ (by have := mem_range.1 m; have := A.room; omega)).2 (by have := mem_range.1 m; omega), Nat.add_sub_cancel_left]
  ext n; have := A.room; simp only [mem_filter, mem_range, mem_Ico]
  exact ⟨fun g => (A.run _ g.1).1 g.2, fun g => ⟨by omega, (A.run _ (by omega)).2 g⟩⟩
theorem whole {a b : ℕ → Ex} (h : X.Same W V f k 42 70 (a 42) (b 70)) : X.Same W V f k 40 0 ((T).overRows a) (X.overRows b) := fun e e' o => by
  obtain ⟨⟨c0, s0, -⟩, -, r0, -⟩ := A.seat (A.lt o.ok 40)
  rw [Model.overRows_flat A.fine, Ex.val_sum, show ((T).row 42).top + 1 = k * X.B.rows from (Model.size_eq ((A.lt o.ok 40).trans_eq sizes.2.2.2.symm)).trans sizes.2.2.2, ← sum_rows, ← A.inSlots]
  refine sum_congr (by simp [Model.size_eq c0, sizes (k := 0)]) fun c hc => sum_congr (by simp [Model.size_eq s0, sizes (k := 0)]) fun s hs => ?_
  simp only [mem_range, Model.size_eq (show _ < X.S.cards from c0), Model.size_eq (show _ < X.S.slots from s0)] at hc hs
  simp [datum, o.card, o.slot, (A.pairs ⟨c0, s0⟩ ⟨hc, hs⟩).2.1, r0, Model.size_eq A.seats.rows_pos, sizes (k := 0), eq_comm (a := f)]
  split_ifs with z; swap; · rfl
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨y0, y1, y2, y3⟩ := A.row ⟨hc, hs, mem_range.1 hr⟩ z
  have := h _ _ (A.link o y0 (.inr rfl) (by omega))
  rwa [← y1, ← y2, ← y3] at this
end Run
end Whole
end KL.Far
