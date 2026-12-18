-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachDeal.lean: requests of several chunks in the room of 8K: which chunk a slot holds, and what a far piece joins (functions/menu/deal.py). -/
import KL.IntsNorm
namespace KL.Reach
open Finset Function Spec Nemotron
/-- A request has n chunks of 8,192 rows, two on a card. -/
class Deal where
  n : ℕ
/-- The slots that hold the chunks. -/
@[reducible] def room : Batch := ⟨8, 2, 256, false⟩
@[simps] def other : Var := ⟨7, 200⟩
@[simps] def otherSlot : Var := ⟨1, 201⟩
@[simps] def fold : Var := ⟨63, 202⟩
@[simps] def portion : Var := ⟨1, 209⟩
@[simps] def seg : Var := ⟨3, 214⟩
@[simps] def heat : Var := ⟨31, 203⟩
namespace Deal
variable [Deal]
def ok : Prop := n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16
instance : Decidable ok := by unfold ok; infer_instance
def half : ℕ := n / 2
def request (a : ℕ) : ℕ := a / half
def early (a : ℕ) : ℕ := a % half
def chunk (a s : ℕ) : ℕ := if s = 0 then early a else n - 1 - early a
/-- The row of the request at row r of the slot. -/
def time (a s r : ℕ) : ℕ := 8192 * chunk a s + r
def slotOf (j : ℕ) : ℕ := if j < half then 0 else 1
def cardOf (ρ j : ℕ) : ℕ := half * ρ + if j < half then j else n - 1 - j
/-- A piece has half a chunk of keys. Of piece l on card a: the slot of its queries and the chunk of its keys. -/
def pieces : ℕ := 2 * (n - 1)
def asks (l a : ℕ) : ℕ := if l / 2 < early a then 0 else 1
def keys (l a : ℕ) : ℕ := l / 2 - asks l a * early a
/-- The segment of a span in its own chunk. -/
def cutAt (a s j : ℕ) : ℕ := if chunk a s = 0 then 0 else j / 64
def data : Data := [(⟨.data, 0, "deal/first"⟩, [7, 1, 8191], fun l => if time (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) = 0 then 1 else 0),
  (⟨.data, 0, "deal/late"⟩, [7, 1], fun l => if chunk (l.getD 0 0) (l.getD 1 0) = 0 then 0 else 1),
  (⟨.data, 0, "deal/number"⟩, [7, 1, 31], fun l => if l.getD 2 0 = chunk (l.getD 0 0) (l.getD 1 0) then 1 else 0),
  (⟨.data, 0, "deal/coarser"⟩, [7, 1], fun l => if chunk (l.getD 0 0) (l.getD 1 0) = 0 then 32 else 1),
  (⟨.data, 0, "deal/part"⟩, [7, 1, 255, 3], fun l => if cutAt (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) = l.getD 3 0 then 1 else 0),
  (⟨.data, 0, "deal/seen"⟩, [7, 1, 255, 3], fun l => if l.getD 3 0 ≤ cutAt (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) then 1 else 0),
  (⟨.data, 0, "deal/beyond"⟩, [7, 1, 255], fun l => if 0 < cutAt (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) then 1 else 0),
  (⟨.data, 0, "deal/next"⟩, [7, 1, 31], fun l => if l.getD 2 0 = chunk (l.getD 0 0) (l.getD 1 0) + 1 then 1 else 0)] ++ (List.range pieces).flatMap fun k =>
  [(⟨.data, k, "deal/asks"⟩, [7, 1], fun l => if l.getD 1 0 = asks k (l.getD 0 0) then 1 else 0),
    (⟨.data, k, "deal/holds"⟩, [7, 7, 1], fun l => let j := keys k (l.getD 0 0); if l.getD 1 0 = cardOf (request (l.getD 0 0)) j ∧ l.getD 2 0 = slotOf j then 1 else 0)]
end Deal
/-- 1 at a request's first row, and on its later chunks. -/
def opening : Ex := .leaf ⟨.data, 0, "deal/first"⟩ room.token
def late : Ex := datum "deal/late" [room.card, room.slot]
/-- 32 on a request's first chunk, and else 1. -/
def coarser : Ex := datum "deal/coarser" [room.card, room.slot]
/-- A key's segment in the own chunk, those that a row sees, and the rows that see several. -/
def keyPart : Ex := datum "deal/part" [room.card, room.slot, Axis.keyspan room, seg]
def rowSees : Ex := datum "deal/seen" [room.card, room.slot, room.span, seg]
def rowBeyond : Ex := datum "deal/beyond" [room.card, room.slot, room.span]
/-- A tensor on heat, at the slot's chunk. -/
def byChunk (x : Ex) : Ex := .sum heat (datum "deal/number" [room.card, room.slot, heat] * x)
/-- The same, but a slot's last row takes the next chunk's. -/
def byNext (x : Ex) : Ex := let last : Ex := .tie (var room.span) (num 255) * .tie (var pos) (num 31)
  (1 - last) * byChunk x + last * .sum heat (datum "deal/next" [room.card, room.slot, heat] * x)
def asking (l : ℕ) : Ex := .leaf ⟨.data, l, "deal/asks"⟩ (each [room.card, room.slot])
/-- x on the slot of the piece's queries. -/
def asked (l : ℕ) (x : Ex) : Ex := .sum room.slot (asking l * x)
/-- The sum of x over the piece's two segments, put on that slot. -/
def given (l : ℕ) (x : Ex) : Ex := asking l * .sum room.slot x
/-- A token's tensor at the piece's keys. The slot counts the segment. -/
def fetched (l : ℕ) (n : Nm) (fs : List Var) : Ex := (Ex.leaf ⟨.data, l, "deal/holds"⟩ (each [room.card, other, otherSlot]) *
  .sum portion (.tie (var portion) (num (l % 2)) * .leaf n ([.on [other], .on [otherSlot], .on [portion, room.slot, fold, Axis.key]] ++ each fs))).sums [other, otherSlot]
/-- Pieces have layers of their own. -/
def farLayer (i l : ℕ) : ℕ := 1024 * (l + 1) + i

namespace Deal
variable [Deal] {a s l j ρ r : ℕ} {W : World} {e : Env} (ok : ok)
include ok
theorem sizes : 0 < half ∧ n = 2 * half ∧ half ≤ 8 ∧ early a < half := by
  have : 0 < half ∧ n = 2 * half ∧ half ≤ 8 := by unfold half; rcases ok with h | h | h | h <;> omega
  exact ⟨this.1, this.2.1, this.2.2, Nat.mod_lt _ this.1⟩
theorem chunk_lt : chunk a s < n ∧ n ≤ 16 := by have := sizes (a := a) ok; unfold chunk; split_ifs <;> omega
theorem seat (hs : s ≤ 1) : cardOf (request a) (chunk a s) = a ∧ slotOf (chunk a s) = s := by
  have := sizes (a := a) ok; have := Nat.div_add_mod a half; unfold cardOf slotOf chunk request early at *; split_ifs <;> omega
theorem seated (hj : j < n) : request (cardOf ρ j) = ρ ∧ chunk (cardOf ρ j) (slotOf j) = j ∧ slotOf j ≤ 1 ∧ (n * ρ < 16 → cardOf ρ j ≤ 7) := by
  have z := sizes (a := 0) ok
  have k : (if j < half then j else n - 1 - j) < half := by split_ifs <;> omega
  have u : early (cardOf ρ j) = if j < half then j else n - 1 - j := by rw [early, cardOf, Nat.mul_add_mod, Nat.mod_eq_of_lt k]
  refine ⟨by rw [request, cardOf, Nat.mul_add_div z.1, Nat.div_eq_of_lt k]; rfl, by unfold chunk slotOf; rw [u]; split_ifs <;> first | omega | simp_all, by unfold slotOf; split_ifs <;> omega, fun h => ?_⟩
  unfold cardOf half; clear u k z; rcases ok with q | q | q | q <;> rw [q] at h hj ⊢ <;> split_ifs <;> omega
theorem request_lt (ha : a ≤ 7) : n * request a < 16 := by unfold request half; rcases ok with h | h | h | h <;> rw [h] <;> omega
theorem keys_lt (hl : l < pieces) : asks l a ≤ 1 ∧ keys l a < chunk a (asks l a) := by have := sizes (a := a) ok; unfold pieces at hl; unfold keys chunk asks; split_ifs <;> first | omega | simp_all
/-- The pieces of a slot have each half of each earlier chunk once. -/
theorem sum_pieces (hs : s ≤ 1) (f : ℕ → ℕ → ℤ) : ∑ l ∈ range pieces, (if s = asks l a then f (keys l a) (l % 2) else 0) = ∑ j ∈ range (chunk a s), ∑ p ∈ range 2, f j p := by
  have z := sizes (a := a) ok
  have d (j p) (m : p ∈ range 2) : (2 * j + p) / 2 = j ∧ (2 * j + p) % 2 = p := by have := mem_range.1 m; omega
  rw [pieces, mul_comm, sum_range_mul, show n - 1 = early a + (n - 1 - early a) by omega, sum_range_add,
    sum_congr rfl (g := fun l => ∑ p ∈ range 2, if s = 0 then f l p else 0) fun l m => sum_congr rfl fun p m' => by simp [keys, asks, d _ p m', mem_range.1 m],
    sum_congr rfl (s₁ := range (n - 1 - early a)) (g := fun l => ∑ p ∈ range 2, if s = 1 then f l p else 0) fun l m => sum_congr rfl fun p m' => by simp only [keys, asks, d _ p m']; simp]
  unfold chunk; interval_cases s <;> simp
theorem piece_of (hs : s ≤ 1) (hj : j < chunk a s) {p} (hp : p < 2) : ∃ l < pieces, asks l a = s ∧ keys l a = j ∧ l % 2 = p := by
  have z := sizes (a := a) ok; unfold chunk at hj; unfold keys asks pieces
  have d (j) : (2 * j + p) / 2 = j ∧ (2 * j + p) % 2 = p := by omega
  interval_cases s
  exacts [⟨2 * j + p, by simp at hj; omega, by simp at hj; simp [d, hj]⟩, ⟨2 * (early a + j) + p, by simp at hj; omega, by simp only [d]; simp⟩]
omit ok
variable (hW : Based data W) (he : Ok e)
include hW he
theorem val_opening : opening.val W e = if time (e room.card) (e room.slot) (row room e) = 0 then 1 else 0 := by
  have a := he room.card; have b := he room.slot; have c := he room.span; have d := he pos
  exact (by simp [opening, Batch.token, row] : _ = _).trans (hW.data _ (.head _) [e room.card, e room.slot, row room e] (by simp [row, Batch.card, Batch.slot] at *; omega))
theorem val_late : late.val W e = if chunk (e room.card) (e room.slot) = 0 then 0 else 1 := hW.datum he (vs := [room.card, room.slot]) (.tail _ (.head _))
theorem val_coarser : coarser.val W e = if chunk (e room.card) (e room.slot) = 0 then 32 else 1 := hW.datum he (vs := [room.card, room.slot]) (.tail _ (.tail _ (.tail _ (.head _))))
theorem val_part : keyPart.val W e = if cutAt (e room.card) (e room.slot) (e (Axis.keyspan room)) = e seg then 1 else 0 := hW.datum he (vs := [room.card, room.slot, Axis.keyspan room, seg]) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem val_seen : rowSees.val W e = if e seg ≤ cutAt (e room.card) (e room.slot) (e room.span) then 1 else 0 := hW.datum he (vs := [room.card, room.slot, room.span, seg]) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
theorem val_beyond : rowBeyond.val W e = if 0 < cutAt (e room.card) (e room.slot) (e room.span) then 1 else 0 := hW.datum he (vs := [room.card, room.slot, room.span]) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
include ok
theorem val_byChunk (x : Ex) : (byChunk x).val W e = x.val W (update e heat (chunk (e room.card) (e room.slot))) := by
  have := chunk_lt (a := e room.card) (s := e room.slot) ok
  rw [byChunk, Ex.val_sum, sum_congr rfl fun k m => by rw [Ex.val_mul, hW.datum (he.update (Nat.le_of_lt_succ (mem_range.1 m))) (vs := [room.card, room.slot, heat]) (.tail _ (.tail _ (.head _)))]]
  simp; omega
theorem val_byNext (x : Ex) : (byNext x).val W e = x.val W (update e heat ((time (e room.card) (e room.slot) (row room e) + 1) / 8192 % 32)) := by
  have := chunk_lt (a := e room.card) (s := e room.slot) ok; have a : e room.span ≤ 255 := he _; have b : e pos ≤ 31 := he _
  have n : (Ex.sum heat (datum "deal/next" [room.card, room.slot, heat] * x)).val W e = x.val W (update e heat (chunk (e room.card) (e room.slot) + 1)) := by
    rw [Ex.val_sum, sum_congr rfl fun k m => by rw [Ex.val_mul, hW.datum (he.update (Nat.le_of_lt_succ (mem_range.1 m))) (vs := [room.card, room.slot, heat]) (List.mem_append_left _ (List.mem_of_getLast? rfl))]]
    simp; omega
  simp only [byNext, Ex.val_add, Ex.val_mul, Ex.val_sub, n, val_byChunk ok hW he, Ex.val_tie, val_var, val_num, Ex.val_ofNat, time, row]
  by_cases p : e room.span = 255 ∧ e pos = 31
  · rw [show (8192 * chunk (e room.card) (e room.slot) + (32 * e room.span + e pos) + 1) / 8192 % 32 = chunk (e room.card) (e room.slot) + 1 by omega]; simp [p]
  rw [show (8192 * chunk (e room.card) (e room.slot) + (32 * e room.span + e pos) + 1) / 8192 % 32 = chunk (e room.card) (e room.slot) by omega]
  rcases not_and_or.1 p with p | p <;> simp [p]
omit ok
variable (hl : l < pieces)
include hl
theorem val_asking : (asking l).val W e = if e room.slot = asks l (e room.card) then 1 else 0 := by
  simpa [asking] using hW.data _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨l, List.mem_range.2 hl, .head _⟩)) _ (Ok.tops he [room.card, room.slot])
theorem val_given (x : Ex) : (given l x).val W e = if e room.slot = asks l (e room.card) then ∑ y ∈ range 2, x.val W (update e room.slot y) else 0 := by
  rw [given, Ex.val_mul, val_asking hW he hl]; split_ifs; exacts [one_mul _, zero_mul _]
include ok
theorem val_asked (x : Ex) : (asked l x).val W e = x.val W (update e room.slot (asks l (e room.card))) := by
  have := (keys_lt (a := e room.card) ok hl).1
  rw [asked, Ex.val_sum, sum_congr rfl fun k m => by rw [Ex.val_mul, val_asking hW (he.update (Nat.le_of_lt_succ (mem_range.1 m))) hl]]
  simp [Batch.slot, Batch.card] at *; omega
theorem val_fetched (n : Nm) {fs : List Var} (h : ∀ v ∈ fs, v.name < 200) : let j := keys l (e room.card)
    (fetched l n fs).val W e = W n (cardOf (request (e room.card)) j :: slotOf j :: (4096 * (l % 2) + 2048 * e room.slot + (32 * e fold + e Axis.key)) :: fs.map e) := by
  intro j
  have k := keys_lt (a := e room.card) ok hl; have c := chunk_lt (a := e room.card) (s := asks l (e room.card)) ok
  have z := seated (ρ := request (e room.card)) (j := j) ok (by omega); have z' := z.2.2.2 (request_lt ok (he room.card))
  have d (x) (hx : x ∈ range 8) (y) (hy : y ∈ range 2) := hW.data _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨l, List.mem_range.2 hl, .tail _ (.head _)⟩)) [e room.card, x, y]
    (.cons (he room.card) (.cons (Nat.le_of_lt_succ (mem_range.1 hx)) (.cons (Nat.le_of_lt_succ (mem_range.1 hy)) .nil)))
  have u (x y p) : fs.map (update (update (update e other x) otherSlot y) portion p) = fs.map e := List.map_congr_left fun v m => by have := h v m; rw [update_other (by simp; omega), update_other (by simp; omega), update_other (by simp; omega)]
  simp only [fetched, Ex.sums_cons, Ex.sums_nil, Ex.val_sum, Ex.val_mul, Ex.val_leaf, vals_each, vals_append, vals_cons, vals_nil, Ix.val_one, u, List.map_cons, List.map_nil]
  rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => by rw [update_self, update_other (by simp), update_other (by simp), update_other (by simp), update_self, d x hx y hy]]
  have p : l % 2 < 2 := Nat.mod_lt _ two_pos
  simp [ite_and, j, Ix.val, p, add_assoc, show room.slot.top = 1 from rfl, show cardOf (request (e room.card)) (keys l (e room.card)) < 8 from Nat.lt_succ_of_le z', show slotOf (keys l (e room.card)) < 2 from Nat.lt_succ_of_le z.2.2.1]
end Deal
end KL.Reach
