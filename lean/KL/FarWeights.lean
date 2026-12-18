-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarWeights.lean: a pair's weight, and sums over a row's keys. -/
import KL.FarCells
set_option exponentiation.threshold 900
namespace KL.Far
open Finset Function Spec Nemotron Bf16 Dy
open Nemotron.Axis (keyspan)
variable {P : Setting} {Z : Frame} {B : Seats} {Y : Plan} {i j : ℕ} {W L : World} {e : Env} {Q R : List ℕ → States}

theorem unread_stored {s : Site} {S} (h : (unread s S).At L e) (k : s.entry = turnedEntry ∧ s.first + s.entry.width ≤ s.width := by exact ⟨rfl, le_rfl⟩) : s.entry.value (s.bits L e) = nearest (S.val L e) := by
  have ok : s.entry.ok := k.1 ▸ (entries_ok _ (.head _)).1
  have st : s.entry.shape = .store := by rw [k.1]; rfl
  have z := h.exact.zero; have n := h.exact.sized _ (.head _)
  simp only [unread, Site.rules, Site.parts, Site.scaled, st, List.cons_append, List.nil_append, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.forall_mem_cons, Site.is, val_sub, val_mul, val_whole, Dy.val_two, Site.val_form, sub_eq_zero] at z n
  obtain ⟨D, B1, B2, B, δ, ψ, ed, E1, E2, E, -⟩ := z
  have : s.entry.boundary (s.bits L e) = (s.part "E" s.entry.cell.point).val L e * (s.part "edge").val L e * 2 ^ (s.entry.cell.edgeUnit : ℤ) := by
    rw [ed, E, E1, E2]; simp [Entry.boundary, Entry.scale, Entry.cell, st, Shape.reading, div_eq_mul_inv, show Store.reading.line = 0 from rfl, show Store.reading.edgeUnit = 0 from rfl]
  exact Entry.Loose.store st ok ⟨Site.laid_at ok k.2 h.plain, ⟨_, by rw [this, ← δ]; rfl⟩, by rwa [ψ, δ, B, B1, B2, D, ← this, show ∀ x y : ℚ, x - y - 2 ^ (-1 : ℤ) = x - y - 1 / 2 by intros; norm_num, mul_comm _ ((2 : ℚ) ^ _)] at n⟩
/-- The first planes are those of a store's cell. -/
def Stores (s : Site) (L : World) (e : Env) : Prop := s.entry.cell = Store.reading ∧ Bits (s.bits L e) 44 ∧ ∀ r ∈ Store.reading.rules, r.val (s.bits L e) = 0
theorem stores {s : Site} (k : s.entry = turnedEntry ∧ s.first + s.entry.width ≤ s.width) (h : s.laid.At L e) : Stores s L e :=
  have is : s.entry.cell = Store.reading := by rw [k.1]; rfl
  ⟨is, by have c := (Site.laid_at (k.1 ▸ (entries_ok _ (.head _)).1) k.2 h).cell; rwa [is] at c⟩
/-- What the codes of a table say of the value v. -/
def Tied (P : Setting) (i : ℕ) (s : Site) (L : World) (e : Env) (v : ℚ) (least : ℕ) (lift : Ex) : Prop := ∀ x : States, Coded P ((codes i s).bits L e) x.h x.l x.p x.r → (P.total = true → v = x.number P * 2 ^ (-141 : ℤ)) ∧
  (P.total = false → |lift.val L e| ≤ 2 ^ 20 → let y := v * 2 ^ lift.val L e; (0 < x.r → y = x.number P * 2 ^ (-7 - least : ℤ)) ∧ |y| < 2 ^ (1 + x.r - least : ℤ))
theorem tied_by (small : ∀ i key l, 2 * |L ⟨.cell, i, key⟩ l| < prime) {s : Site} {size level lift : Ex} {least : ℕ} (H : (tiesBy P i s size level least lift).Hold L) (he : Ok e) (hl : least ≤ 28) {n : ℕ} (lv : n ≤ 63) (is : level.val L e = n)
    (sz : |size.val L e| ≤ 2 ^ 20) : Tied P i s L e (size.val L e * 2 ^ (4 * n - 134 : ℤ)) least lift := fun x c => by
  have H : Rules.Hold (tiesBy P i s size level least lift).plain L := fun e he => (H e he).plain
  have r : |P.code.raised.val ((codes i s).bits L e)| ≤ 2 ^ 126 := (Lin.abs_val _ c.bits (by unfold Setting.code; split_ifs <;> decide +kernel)).trans (by unfold Setting.code; split_ifs <;> decide +kernel)
  have m1 : (part i s "mantissa").val L e = _ := stored_is small H he (.head _) ((Lin.val_ex ..).trans (by simp only [zero_add])) (c.abs_mantissa.trans (by norm_num))
  have m2 : (part i s "power").val L e = _ := stored_is small H he (.tail _ (.head _)) ((Lin.val_ex ..).trans (by simp only [zero_add])) r
  have z {x} (m : x ∈ _) := (H e he).zero x (List.mem_append_right _ m)
  refine ⟨fun t => tied_total t c lv sz ?_ ?_, fun t l => tied_first t c ⟨lv, hl, l⟩ sz ?_ ?_⟩
  · simpa [-val_part, m1, m2] using z (mem_if t (.head _))
  · simpa [is] using z (mem_if t (.tail _ (.head _)))
  · simpa [-val_part, m1, m2] using z (mem_else (by simp [t]) (.head _))
  · simpa [is] using z (mem_else (by simp [t]) (.tail _ (.head _)))
abbrev worth (s : Site) (L : World) (e : Env) : ℚ := s.entry.value (s.bits L e)
theorem tie_of (small : ∀ i key l, 2 * |L ⟨.cell, i, key⟩ l| < prime) {s s' : Site} (T : s.table = s'.table) (h : Stores s L e) {least : ℕ} {lift} (H : (ties P i s least lift).Hold L) (he : Ok e) (hl : least ≤ 28 := by omega) : Tied P i s' L e (worth s L e) least lift := by
  obtain ⟨level, lv, is, sz, val⟩ := store_of h.1 h.2
  have := tied_by small H he hl lv ((Site.val_form _).trans is) (by rwa [Site.val_form])
  rw [Site.val_form, ← val] at this; simpa only [Tied, codes, T] using this
/-- The place of a row with this key. -/
def withKey (B : Seats) (e : Env) (a s t : ℕ) : Env := update (update (update (update e (keyCard B) a) (keySlot B) s) (keyspan B.toBatch) (t / 32)) Axis.key (t % 32)
@[simp] theorem withKey_other {a s t} {v : Var} (h : v.name ≠ 66) (h' : v.name ≠ 67) (k : v.name ≠ 4) (k' : v.name ≠ 5) : withKey B e a s t v = e v := by simp [withKey, *]
@[simp] theorem withKey_row {a s t} : row B.toBatch (withKey B e a s t) = row B.toBatch e := by simp [row]
theorem withKey_is {a s t} : let k := withKey B e a s t; k (keyCard B) = a ∧ k (keySlot B) = s ∧ keyRow B k = t ∧ vals k (keyIx B) = [a, s, t] := by simp [withKey, keyRow, keyIx, Nat.div_add_mod]
theorem withKey_ok (he : Ok e) {a s t} (ha : a < B.cards) (hs : s < B.slots) (ht : t < B.rows) : Ok (withKey B e a s t) :=
  (((he.update (Nat.le_sub_one_of_lt ha)).update (Nat.le_sub_one_of_lt hs)).update (by simp [Seats.rows] at *; omega)).update (by simp; omega)
variable (ok : P.ok Z B)
include ok
/-- A sum over all keys, of which only some rows of a request count. -/
theorem sum_keys (vs) (x : Dy) {f} {S : Finset ℕ} {g : ℕ → ℚ} (inside : ∀ t ∈ S, f + t / B.rows < B.count) (h : ∀ t ∈ S, (Dy.sums vs x).val L (withKey B e (B.cardOf (f + t / B.rows)) (B.slotOf (f + t / B.rows)) (t % B.rows)) = g t)
    (none : ∀ a < B.cards, ∀ s < B.slots, ∀ u < B.rows, (∀ t ∈ S, B.at' f t ≠ [a, s, u]) → (Dy.sums vs x).val L (withKey B e a s u) = 0) : (Dy.sums (keyAxes B ++ vs) x).val L e = ∑ t ∈ S, g t := by
  have o := ok.2.1
  have : (Dy.sums (keyAxes B ++ vs) x).val L e = ∑ q ∈ range B.cards ×ˢ range B.slots ×ˢ range B.rows, (Dy.sums vs x).val L (withKey B e q.1 q.2.1 q.2.2) := by
    simp only [keyAxes, List.cons_append, List.nil_append, sums_cons, val_sum, sum_product, keyCard_top, keySlot_top, Axis.keyspan_top, Axis.key_top, Nat.sub_add_cancel o.1, Nat.sub_add_cancel o.2.2.1, Nat.sub_add_cancel o.2.2.2.1, Seats.rows, mul_comm 32, sum_range_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun u _ => sum_congr rfl fun p m => by
      have := mem_range.1 m; rw [withKey, show (u * 32 + p) / 32 = u by omega, show (u * 32 + p) % 32 = p by omega]
  refine this.trans (sum_of_injOn (fun t => (B.cardOf (f + t / B.rows), B.slotOf (f + t / B.rows), t % B.rows)) (fun t _ t' _ q => ?_) (fun t m => ?_) (fun q m n => ?_) fun t m => (h t m).symm).symm
  · simp only [Prod.mk.injEq] at q
    have := o.number_seat (f + t / B.rows); rw [q.1, q.2.1, o.number_seat] at this
    rw [← Nat.div_add_mod t B.rows, ← Nat.div_add_mod t' B.rows, q.2.2, show t / B.rows = t' / B.rows by omega]
  · have := o.seat_lt (inside t m); simp [this, Nat.mod_lt _ o.rows_pos]
  · simp only [mem_product, mem_range] at m
    exact none _ m.1 _ m.2.1 _ m.2.2 fun t k c => n ⟨t, k, by simp only [Seats.at', List.cons.injEq] at c; simp only [c.1, c.2.1, c.2.2.1]⟩
variable (he : Ok e) (K : Known P B Y L) (N : (needs P Z B i).Hold L) (T : (tabled P Z B i).Hold L)
include he K N T
theorem low_none (G : ¬(Open P Z B Y L i e ∧ ¬Later P B e)) (k) (hk : k < P.octaves) : L ⟨.cell, i, "pairs/low"⟩ (vals e (pairIx Z B) ++ [k]) = 0 := by
  have o := he.update (v := octave P.octaves) (Nat.le_sub_one_of_lt hk)
  have g := (gates ok he K (N.of_all (.tail _ (.tail _ (.head _)))) (N.of_all (.tail _ (.tail _ (.tail _ (.head _)))))).2.2; rw [truth, if_neg G] at g
  simpa [pairIx, keyIx] using stored_is K.small T o (.head _) (z := 0) (sum_eq_zero fun k _ => by
    rw [Ex.val_mul, Ex.val_mul, show (gate Z B i "0").val L _ = 0 by simpa [gate, onPair, cell, pairIx, keyIx] using g]; simp) (by simp)
theorem low_val (a : B.admits Y) (hQ : Reads P L i (queries Z B i) Q) (hR : Reads P L i (keys Z B i) R) {g} (hg : g < Z.sources) (one : ∀ k < Z.sources, onAt L i (e B.card) (e Z.head) k = if k = g then 1 else 0)
    (G : Open P Z B Y L i e ∧ ¬Later P B e) : let cell := cellOf (referenceOf P ((rows Z B i).bits L e)) (fineOf P Q R (vals e (tok B.toBatch [Z.head])) (vals e (keyIx B) ++ [g]))
    ∃ x : ℕ, (decay x = decay cell ∧ again x = again cell) ∧ ∀ k < P.octaves, L ⟨.cell, i, "pairs/low"⟩ (vals e (pairIx Z B) ++ [k]) = if k = x / 256 then (curve.getD (x % 256) 0 : ℤ) else 0 := by
  have b : (bounding P Z B i).Hold L := N.of_all (.tail _ (.tail _ (.head _))); have d : (defined P Z B i).Hold L := N.of_all (.tail _ (.tail _ (.tail _ (.head _))))
  obtain ⟨g0, g1, g2⟩ := gates ok he K b d
  rw [truth, if_pos G.1] at g0; rw [truth, if_neg (G.2 ·.2)] at g1; rw [truth, if_pos G] at g2
  obtain ⟨o, p⟩ := exists_picks ok he K d
  have lab (j) (hj : j < P.pushes) : ∃ x ∈ o j, x < (P.push j).labels ∧ labelOf P ((rows Z B i).bits L e) (coarseOf P Q R (vals e (tok B.toBatch [Z.head])) (vals e (keyIx B) ++ [g])) (fineOf P Q R (vals e (tok B.toBatch [Z.head])) (vals e (keyIx B) ++ [g])) (truth (Later P B e)) o j = x := by
    have z := (T e he).zero _ (.tail _ (List.mem_map_of_mem (List.mem_range.2 hj))); have s := push_sizes ok hj
    have u : (inTable P Z B i j (P.push j).labels).val L e = _ := Eq.trans (by simp [inTable]) (p.sum hj s.2.1 s.2.2.2.1 (x := 1) (f := 1) fun _ _ => rfl)
    replace z : prime ∣ 1 - (inTable P Z B i j (P.push j).labels).val L e := by dsimp only at z; split_ifs at z <;> simpa [g0, g1, g2] using z
    rw [u] at z; have l := labels ok he K a N hQ hR p hg one G.1 hj
    rcases c : o j with _ | x <;> simp only [c, Option.elim] at z; · norm_num [prime] at z
    split_ifs at z with m; swap; · norm_num [prime] at z
    exact ⟨x, rfl, m, by rw [(p j hj).1 x c] at l; push_cast at l; linarith only [l]⟩
  have p0 : 0 < P.pushes := by unfold Setting.pushes; split_ifs <;> omega
  obtain ⟨x, ox, -, is⟩ := lab 0 p0
  have c := label_cell (tame ok he K b a hQ hR hg one G.1) fun j m _ => lab j m
  rw [is, truth, if_neg G.2, mul_zero, sub_zero] at c
  refine ⟨x, ?_, fun k hk => ?_⟩
  · rcases c with c | c | c; exacts [by rw [c]; simp, by simp only [decay, again]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp, by omega]
  have o' := he.update (v := octave P.octaves) (Nat.le_sub_one_of_lt hk); have cv := curve_in (x % 256) (by omega)
  simpa [pairIx, keyIx] using stored_is K.small T o' (.head _) (z := if k = x / 256 then (curve.getD (x % 256) 0 : ℤ) else 0) (by
    rw [Ex.val_sum, ← sum_cut (show 0 < 256 by omega) fun m => (curve.getD m 0 : ℤ)]
    refine sum_congr rfl fun m hm => ?_
    have hm : m < 256 := mem_range.1 hm
    rw [Ex.val_mul, Ex.val_mul, (p 0 p0).2 _ _ (by simp [pairIx, keyIx]) (by simp) (by unfold Setting.octaves at hk; simp only [Setting.push]; split_ifs at * <;> simp <;> omega),
      show (gate Z B i "0").val L _ = 1 by simpa [gate, onPair, cell, pairIx, keyIx] using g2, show o 0 = some x from ox]
    simp [datum, K.lo k (Nat.le_sub_one_of_lt hk) m hm, mul_comm]) (by rw [abs_le]; split_ifs <;> omega)
omit ok he K N T
/-- The sum over octaves. -/
theorem octaves_val {hi first n} (hn : 0 < n ∧ first + n ≤ P.octaves) {y : Dy} {v} (hy : ∀ k, y.val L (update e (listed n) k) = v) {f H : ℕ → ℤ} (h : ∀ k < P.octaves, L ⟨.cell, i, "pairs/low"⟩ (vals e (pairIx Z B) ++ [k]) = f k)
    (hH : ∀ k < n, L ⟨.long, 0, hi⟩ [k] = H k) : (Dy.sums [listed n] (readAt (octave P.octaves) (shift first (listed n)) (onPair Z B i "pairs/low" (each [octave P.octaves])) * long 0 hi (each [listed n]) 179 * y)).val L e =
      (∑ k ∈ range n, f (first + k) * H k : ℤ) / 2 ^ 179 * v := by
  rw [sums_cons, val_sum, listed_top, Nat.sub_add_cancel hn.1, Int.cast_sum, sum_div, sum_mul]
  refine sum_congr rfl fun k m => ?_
  have m := mem_range.1 m
  rw [sums_nil, val_mul, val_mul, hy, val_whole, val_readAt (f := f) (by simp) fun k m => by simpa [onPair, cell, pairIx, keyIx] using h k (by simp at m; omega)]
  simp [hH k m, show first + k ≤ P.octaves - 1 by omega, mul_div_assoc]
theorem octaves_decay (x : ℕ) : ((∑ k ∈ range 168, (if 0 + k = x / 256 then curve.getD (x % 256) 0 else 0 : ℤ) * 2 ^ (167 - k) : ℤ) / 2 ^ 179 : ℚ) = decay x ∧
    ((∑ k ∈ range 8, (if 168 + k = x / 256 then curve.getD (x % 256) 0 else 0 : ℤ) * 2 ^ (7 - k) : ℤ) / 2 ^ 179 : ℚ) = again x := by
  rw [decay, again, show ((x : ℤ) % 256).toNat = x % 256 by omega]
  generalize curve.getD _ 0 = m
  have pw (a b : ℕ) : (2 : ℚ) ^ a / 2 ^ b = 2 ^ (a - b : ℤ) := by rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
  constructor <;> split_ifs with c
  · rw [sum_eq_single (x / 256) (fun _ _ n => by rw [if_neg (by omega), zero_mul]) (by simp; omega), if_pos (zero_add _)]; push_cast; rw [mul_div_assoc, pw, show ((167 - x / 256 : ℕ) : ℤ) - (179 : ℕ) = -12 - x / 256 by omega]
  · rw [sum_eq_zero fun k m => by rw [if_neg (by have := mem_range.1 m; omega), zero_mul]]; simp
  · rw [sum_eq_single (x / 256 - 168) (fun _ _ n => by rw [if_neg (by omega), zero_mul]) (by simp; omega), if_pos (by omega)]; push_cast; rw [mul_div_assoc, pw, show ((7 - (x / 256 - 168) : ℕ) : ℤ) - (179 : ℕ) = -4 - x / 256 by omega]
  · rw [sum_eq_zero fun k m => by rw [if_neg (by have := mem_range.1 m; omega), zero_mul]]; simp
end KL.Far
