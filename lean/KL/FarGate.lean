-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarGate.lean: which pairs count, and what a one-hot of a label picks. -/
import KL.FarLink
namespace KL.Far
open Finset Function Spec Nemotron Bf16
open Nemotron.Axis (keyspan)
variable {P : Setting} {Z : Frame} {B : Seats} {Y : Plan} {i j : ℕ} {W : World} {e : Env}

theorem sum_cut {g t b : ℕ} (hg : 0 < g) (f : ℕ → ℤ) : ∑ m ∈ range g, (if t = g * b + m then f m else 0) = if b = t / g then f (t % g) else 0 := by
  have := Nat.div_add_mod t g; have := Nat.mod_lt t hg
  split_ifs with c
  · subst c; rw [sum_eq_single (t % g) (fun m _ n => if_neg (by omega)) (by simp [*]), if_pos (by omega)]
  · exact sum_eq_zero fun m k => if_neg fun q => c (by rw [q, Nat.mul_add_div hg, Nat.div_eq_of_lt (mem_range.1 k)]; rfl)
theorem truth_bit (p : Prop) [Decidable p] : truth p = 0 ∨ truth p = 1 := by unfold truth; split_ifs <;> simp
/-- The row of the key in its slot. -/
def keyRow (B : Seats) (e : Env) : ℕ := 32 * e (keyspan B.toBatch) + e Axis.key
def Same (B : Seats) (e : Env) : Prop := e B.card = e (keyCard B) ∧ e B.slot = e (keySlot B)
instance : Decidable (Same B e) := by unfold Same; infer_instance
def farAt (W : World) (i a : ℕ) : ℤ := W ⟨.cell, i, "copies"⟩ [1, a, 0, 0, 0]
def liveAt (Z : Frame) (W : World) (i a h : ℕ) : ℤ := ∑ g ∈ range Z.sources, onAt W i a h g
def Alive (P : Setting) (B : Seats) (Y : Plan) (e : Env) : Prop := B.packed = true → row B.toBatch e / P.g * P.g < B.alive Y (B.number (e B.card) (e B.slot))
instance : Decidable (Alive P B Y e) := by unfold Alive; infer_instance
def Earlier (B : Seats) (Y : Plan) (e : Env) : Prop := B.request Y (e (keyCard B)) (e (keySlot B)) = B.request Y (e B.card) (e B.slot) ∧ B.number (e (keyCard B)) (e (keySlot B)) < B.number (e B.card) (e B.slot)
instance : Decidable (Earlier B Y e) := by unfold Earlier; infer_instance
def Later (P : Setting) (B : Seats) (e : Env) : Prop := Same B e ∧ row B.toBatch e / P.g = keyRow B e / P.g ∧ row B.toBatch e < keyRow B e
instance : Decidable (Later P B e) := by unfold Later; infer_instance
def Open (P : Setting) (Z : Frame) (B : Seats) (Y : Plan) (W : World) (i : ℕ) (e : Env) : Prop :=
  Alive P B Y e ∧ liveAt Z W i (e B.card) (e Z.head) = 1 ∧ (Same B e ∧ keyRow B e / P.g ≤ row B.toBatch e / P.g ∨ Earlier B Y e ∧ farAt W i (e B.card) = 1)
instance : Decidable (Open P Z B Y W i e) := by unfold Open; infer_instance
theorem val_sameSlot : (sameSlot B).val W e = truth (Same B e) := by simp [sameSlot, truth, Same, ite_and]; split_ifs <;> rfl
theorem val_living (K : Known P B Y W) (he : Ok e) (p : B.packed = true) : (living P B).val W e = truth (Alive P B Y e) := by
  have : e pos ≤ 31 := he pos
  rw [K.living p e he, show (32 * e B.span + if 32 ∣ P.g then 0 else e pos) / P.g = row B.toBatch e / P.g from ?_]; · simp [Alive, p]
  split_ifs with c; swap; · rfl
  obtain ⟨k, c⟩ := c; rw [c, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, row]; congr 1; omega
variable (ok : P.ok Z B) (he : Ok e)
include ok he
theorem rows_lt : row B.toBatch e < B.rows ∧ keyRow B e < B.rows ∧ e B.card < B.cards ∧ e B.slot < B.slots ∧ e (keyCard B) < B.cards ∧ e (keySlot B) < B.slots ∧ e Z.head < Z.heads ∧ e Z.source < Z.sources := by
  have := he B.span; have := he pos; have := he (keyspan B.toBatch); have := he Axis.key; have : _ ≤ B.cards - 1 := he B.card; have : _ ≤ B.slots - 1 := he B.slot; have := he (keyCard B); have := he (keySlot B)
  have := he Z.head; have := he Z.source
  obtain ⟨⟨-, -, _, -, _, -⟩, ⟨_, -, _, _, -⟩, -⟩ := ok
  simp [row, keyRow, Seats.rows] at *; omega
omit he in
theorem bands (h : j < B.rows) : 0 < P.g ∧ j / P.g < B.rows / P.g := have g := ok.2.2.2.2.1; ⟨g, Nat.div_lt_div_of_lt_of_dvd ok.2.2.2.2.2.1 h⟩
variable (K : Known P B Y W)
include K
theorem val_later : (later P B).val W e = truth (Later P B e) := by
  have r := rows_lt ok he; have a := bands ok r.1; have b := bands ok r.2.1; have n : B.rows / P.g - 1 + 1 = B.rows / P.g := Nat.sub_add_cancel (Nat.zero_lt_of_lt a.2)
  simp only [later, Ex.sums_cons, Ex.sums_nil, Ex.val_sum, band_top, inBand_top, block_top, inBlock_top, n, Nat.sub_add_cancel a.1]
  rw [sum_congr rfl fun u _ => sum_congr rfl (g := fun m => if row B.toBatch e = P.g * u + m then truth (Same B e ∧ u = keyRow B e / P.g ∧ m < keyRow B e % P.g) else 0) fun m hm => by
    rw [sum_congr rfl fun k _ => (sum_congr rfl (g := fun l => if keyRow B e = P.g * k + l then if row B.toBatch e = P.g * u + m then truth (Same B e ∧ u = k ∧ m < l) else 0 else 0) fun l hl => by
      have := K.upper m (Nat.le_sub_one_of_lt (mem_range.1 hm)) l (Nat.le_sub_one_of_lt (mem_range.1 hl))
      simp [val_sameSlot, inSquare, datum, this, Nat.sub_add_cancel a.1, truth, Same, row, keyRow, ite_and, mul_comm]; split_ifs <;> simp_all).trans (sum_cut a.1 _)]
    simp [b.2]]
  have u := Nat.div_add_mod (row B.toBatch e) P.g; have v := Nat.div_add_mod (keyRow B e) P.g
  simp only [sum_cut a.1, sum_ite_eq', mem_range, a.2, if_true, Later]
  congr 1; exact propext (and_congr_right' (and_congr_right fun q => by rw [q] at u; generalize P.g * _ = z at u v; omega))
theorem val_near : (Ex.sums [band P B, block P B] (Ex.sums [inBand P, inBlock P] (inSquare P B) * datum "pairs/below" [band P B, block P B])).val W e = truth (keyRow B e / P.g ≤ row B.toBatch e / P.g) := by
  have r := rows_lt ok he; have a := bands ok r.1; have b := bands ok r.2.1; have n : B.rows / P.g - 1 + 1 = B.rows / P.g := Nat.sub_add_cancel (Nat.zero_lt_of_lt a.2)
  simp only [Ex.sums_cons, Ex.sums_nil, Ex.val_sum, Ex.val_mul, band_top, inBand_top, block_top, inBlock_top, n, Nat.sub_add_cancel a.1]
  rw [sum_congr rfl fun u hu => sum_congr rfl (g := fun k => if k = keyRow B e / P.g then if u = row B.toBatch e / P.g then truth (k ≤ u) else 0 else 0) fun k hk => by
    rw [sum_congr rfl (g := fun m => if row B.toBatch e = P.g * u + m then if k = keyRow B e / P.g then 1 else 0 else 0) fun m _ => (sum_congr rfl (g := fun l => if keyRow B e = P.g * k + l then if row B.toBatch e = P.g * u + m then 1 else 0 else 0) fun l _ => by
      simp [inSquare, Nat.sub_add_cancel a.1, row, keyRow, mul_comm]; split_ifs <;> rfl).trans ((sum_cut a.1 _).trans (by split_ifs <;> rfl)), sum_cut a.1]
    simp [datum, K.below u (Nat.le_sub_one_of_lt (mem_range.1 hu)) k (Nat.le_sub_one_of_lt (mem_range.1 hk))]; split_ifs <;> rfl]
  simp [a.2, b.2]
omit K
omit he in
theorem val_live : (live Z B i).val W e = liveAt Z W i (e B.card) (e Z.head) := by simp [live, liveAt, Nat.sub_add_cancel ok.1.2.2.2.2.1]
variable (N : (bounding P Z B i).Hold W)
include N
theorem on_bits : Bits (onAt W i (e B.card) (e Z.head)) Z.sources ∧ (farAt W i (e B.card) = 0 ∨ farAt W i (e B.card) = 1) ∧ (liveAt Z W i (e B.card) (e Z.head) = 0 ∨ liveAt Z W i (e B.card) (e Z.head) = 1) := by
  have b : Bits (onAt W i (e B.card) (e Z.head)) Z.sources := fun g m => by
    simpa [copies, Cell.bits, onAt] using (N _ ((he.update (v := Z.source) (Nat.le_sub_one_of_lt m)).update (v := spare) (Nat.zero_le _))).bits _ (.head _) 0 two_pos
  have z := (N e he).zero _ (.head _); have s := b.sum; have := ok.2.2.2.1
  rw [Ex.val_mul, Ex.val_sub, val_live ok, Ex.val_one] at z
  refine ⟨b, by simpa [copies, Cell.bits, farAt] using (N _ (((he.update (v := Z.head) (Nat.zero_le _)).update (v := Z.source) (Nat.zero_le _)).update (v := spare) (Nat.zero_le _))).bits _ (.head _) 1 one_lt_two, ?_⟩
  have := never (A := 256) (B := 256) z (by unfold liveAt; rw [abs_le]; omega) (by unfold liveAt; rw [abs_le]; omega); omega
include K
theorem val_open : (sameSlot B * Ex.sums [band P B, block P B] (Ex.sums [inBand P, inBlock P] (inSquare P B) * datum "pairs/below" [band P B, block P B]) * ifAlive P B (live Z B i) +
    datum "pairs/earlier" [B.card, B.slot, keyCard B, keySlot B] * ifAlive P B (live Z B i) * (copies Z B i (.on [B.card]) [.num 0, .num 0, .num 0]).plane 1).val W e = truth (Open P Z B Y W i e) := by
  have b := on_bits ok he N
  have al : (ifAlive P B (live Z B i)).val W e = liveAt Z W i (e B.card) (e Z.head) * truth (Alive P B Y e) := by
    unfold ifAlive; split_ifs with p; exacts [by rw [Ex.val_mul, val_living K he p, val_live ok], by simp [val_live ok, truth, Alive, p]]
  rw [Ex.val_add, Ex.val_mul, Ex.val_mul, Ex.val_mul, Ex.val_mul, al, val_near ok he K, val_sameSlot]
  have : Same B e → ¬Earlier B Y e := fun s q => by have := q.2; rw [s.1, s.2] at this; omega
  have k : (datum "pairs/earlier" [B.card, B.slot, keyCard B, keySlot B]).val W e = truth (Earlier B Y e) := by
    simpa [datum, truth, Earlier] using K.earlier _ (he B.card) _ (he B.slot) _ (he (keyCard B)) _ (he (keySlot B))
  rw [k, show Ex.val W _ e = farAt W i (e B.card) by simp [copies, Cell.bits, farAt]]
  clear k al; rcases b.2.1 with f | f <;> rcases b.2.2 with l | l <;> by_cases q : keyRow B e / P.g ≤ row B.toBatch e / P.g <;> by_cases q' : Same B e <;> by_cases q'' : Earlier B Y e <;> by_cases q''' : Alive P B Y e <;>
    first | exact absurd q'' (this q') | simp [truth, Open, f, l, q, q', q'', q''']
theorem gates (D : (defined P Z B i).Hold W) : (gate Z B i).val W e = truth (Open P Z B Y W i e) ∧ (gate Z B i "1").val W e = truth (Open P Z B Y W i e ∧ Later P B e) ∧ (gate Z B i "0").val W e = truth (Open P Z B Y W i e ∧ ¬Later P B e) := by
  have D := D.of_all (.head _)
  have small (p : Prop) [Decidable p] : |truth p| ≤ 2 ^ 126 := by rcases truth_bit p with k | k <;> simp [k]
  have g : (gate Z B i).val W e = truth (Open P Z B Y W i e) := stored_is K.small D he (List.mem_append_right _ (.head _)) (val_open ok he K N) (small _)
  have g1 : (gate Z B i "1").val W e = truth (Open P Z B Y W i e ∧ Later P B e) := stored_is K.small D he (List.mem_append_right _ (.tail _ (.head _))) (by
    rw [Ex.val_mul, g, val_later ok he K]; simp [truth, ite_and]; split_ifs <;> rfl) (small _)
  exact ⟨g, g1, stored_is K.small D he (List.mem_append_right _ (.tail _ (.tail _ (.head _)))) (by rw [Ex.val_sub, g, g1]; simp only [truth]; split_ifs <;> simp_all) (small _)⟩
omit N he K
theorem push_sizes (hj : j < P.pushes) : let x := P.push j; 0 < x.lift ∧ 0 < x.labels ∧ 0 < x.others ∧ x.lift - 1 + x.labels ≤ x.count ∧ x.lift - 1 + x.others ≤ x.count ∧ x.count ≤ 2 ^ 20 := by
  obtain ⟨-, -, -, -, -, -, _, _, _, _, _⟩ := ok
  rcases j with _ | _ | j <;> simp only [Setting.push, Setting.mid] <;> split_ifs <;> simp <;> omega
include he K in
/-- At most the label itself is hot. -/
theorem hot_at (D : (defined P Z B i).Hold W) (hj : j < P.pushes) : ∃ o : Option ℕ, (∀ x ∈ o, (ofPush Z B i j "pairs/b").val W e = ((P.push j).lift - 1 + x : ℕ)) ∧
    ∀ e' (a : Aff), vals e' (pairIx Z B) = vals e (pairIx Z B) → (∀ k, a.val (update e' (label P j) k) = a.val e') → (P.push j).lift - 1 + a.val e' < (P.push j).count → (hotAt P Z B i j a).val W e' = if o = some (a.val e') then 1 else 0 := by
  have D := D.of_all (.tail _ (List.mem_map_of_mem (List.mem_range.2 hj))); have s := push_sizes ok hj
  have free {e} (k) : vals (update e (label P j) k) (pairIx Z B) = vals e (pairIx Z B) := by simp [pairIx, keyIx]
  let H (x : ℕ) := W ⟨.cell, 128 * i + j, "pairs/H"⟩ (vals e (pairIx Z B) ++ [x])
  have is (x) (m : x < (P.push j).count) : H x = 0 ∨ H x = 1 ∧ (ofPush Z B i j "pairs/b").val W e = x := by
    have A := D _ (he.update (v := label P j) (Nat.le_sub_one_of_lt m)); have w := A.within _ (.head _); have z := A.zero _ (.tail _ (.tail _ (.tail _ (.head _))))
    simp only [ofPush, onPair, cell, Ex.val_sub, Ex.val_mul, Ex.val_leaf, vals_append, free, vals_cons, vals_nil, Ix.val_one, update_self, K.index j hj x (Nat.le_sub_one_of_lt m)] at w z ⊢
    by_cases c : H x = 0; · exact .inl c
    have c : H x = 1 := by simp only [H] at *; omega
    exact .inr ⟨c, eq_of_small (by simp only [H] at c; simpa [c] using z) (K.small ..) (by rw [abs_le]; omega)⟩
  have val (e') (a : Aff) (q : vals e' (pairIx Z B) = vals e (pairIx Z B)) (f : ∀ k, a.val (update e' (label P j) k) = a.val e') (m : (P.push j).lift - 1 + a.val e' < (P.push j).count) :
      (hotAt P Z B i j a).val W e' = H ((P.push j).lift - 1 + a.val e') := by
    rw [hotAt, val_readAt (f := H) (by simp [f]) fun k _ => by simp [ofPush, onPair, cell, free, q, H]]; simp [Nat.le_sub_one_of_lt m]
  by_cases c : ∃ x, (P.push j).lift - 1 + x < (P.push j).count ∧ H ((P.push j).lift - 1 + x) = 1
  · obtain ⟨x, m, c⟩ := c
    have u := ((is _ m).resolve_left (by omega)).2
    refine ⟨some x, by simpa using u, fun e' a q f m' => (val e' a q f m').trans ?_⟩
    rcases is _ m' with v | ⟨v, w⟩; exacts [by rw [v, if_neg fun k => by cases k; omega], by rw [v, if_pos (congrArg _ (by omega))]]
  · exact ⟨none, nofun, fun e' a q f m => (val e' a q f m).trans (((is _ m).resolve_right fun k => c ⟨_, m, k.1⟩).trans (by simp))⟩
end KL.Far
