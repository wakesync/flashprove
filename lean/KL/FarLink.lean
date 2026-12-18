-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarLink.lean: the public tensors, and the sums of rounded products from the codes. -/
import KL.FarCodes
namespace KL.Far
open Finset Function Spec Nemotron Bf16
variable {P : Setting} {Z : Frame} {B : Seats} {Y : Plan} {h l p r h' l' p' r' i key a : ℕ} {W : World} {e : Env}

/-- The link's ranks of queries (0) and keys (10). -/
def Setting.reach (P : Setting) (key : ℕ) : ℕ := if P.total then if key = 0 then 272 else 264 else 27
theorem volume_linked : volume (tops (linked P key)) = P.reach key := by unfold linked Setting.reach; cases t : P.total <;> simp [volume, tops, t]; split_ifs <;> rfl
structure Fixed (P : Setting) (B : Seats) (W : World) : Prop where
  small : ∀ i key l, 2 * |W ⟨.cell, i, key⟩ l| < prime
  rotation : ∀ k < 2, ∀ p < 2, ∀ j < 2, W ⟨.data, 0, "rotation"⟩ [k, p, j] = [1, 0, 0, 1, 0, -1, 1, 0].getD (4 * k + 2 * p + j) 0
  last : ∀ u ≤ B.spans - 1, ∀ p < 32, ∀ k < 2, W ⟨.data, 0, "is_last"⟩ [u, p, k] = truth (k = (32 * u + p + 1) / B.rows)
  upper : ∀ m ≤ P.g - 1, ∀ j ≤ P.g - 1, W ⟨.data, 0, "pairs/upper"⟩ [m, j] = truth (m < j)
  below : ∀ m ≤ B.rows / P.g - 1, ∀ j ≤ B.rows / P.g - 1, W ⟨.data, 0, "pairs/below"⟩ [m, j] = truth (j ≤ m)
  lo : ∀ o ≤ P.octaves - 1, ∀ s < 256, W ⟨.data, 0, "pairs/lo"⟩ [o, s] = curve.getD s 0
  shift : ∀ a < P.reach 0, ∀ b < P.reach 10, ∀ k ≤ (shifted P).top, let first := if P.total then 261 else 26
    W ⟨.data, 0, "link/shift"⟩ [P.reach 10 * a + b, k] = truth (k = if first ≤ a + b ∧ a + b < first + (shifted P).top then a + b - first else (shifted P).top)
  table : ∀ k ≤ (shifted P).top, ∀ x < 128, ∀ y < 128, W ⟨.data, 0, "link/table"⟩ [k, x, y] = if k = (shifted P).top then 0 else rounded x y k
  whole : P.total = true → ∀ a < 272, ∀ b < 264, ∀ k < 260, W ⟨.data, 0, "link/whole"⟩ [264 * a + b, k] = truth (k = a + b - 276)
  powers : P.total = true → ∀ k < 260, W ⟨.data, 0, "link/powers"⟩ [k] = if k = 0 then 0 else (2 ^ (k - 1) : ℤ).bmod prime.toNat
  size : P.total = true → ∀ k < 128, W ⟨.data, 0, "link/size"⟩ [k] = 128 + k
  quarter : P.total = true → ∀ p ≤ 12, ∀ x < 4, W ⟨.data, 0, "link/quarter"⟩ [p, x] = truth (x = p % 4)
  index : ∀ j < P.pushes, ∀ x ≤ (P.push j).count - 1, W ⟨.data, j, "pairs/index"⟩ [x] = x
  phi : ∀ j < P.pushes, ∀ x ≤ (P.push j).labels - 1, W ⟨.data, j, "pairs/phi"⟩ [x] = (P.push j).phi x
structure Known (P : Setting) (B : Seats) (Y : Plan) (W : World) : Prop extends Fixed P B W where
  heated : ∀ s < B.count, ∀ k < 2, ∀ x < 256, W ⟨.data, 0, "heated"⟩ [2 * s + k, x] = truth (x = B.part Y (s / B.slots) (s % B.slots) + k)
  first : ∀ s < B.count, ∀ x < B.count, W ⟨.data, 0, "to_first"⟩ [s, x] = truth (x = B.seat (B.request Y (s / B.slots) (s % B.slots)))
  earlier : ∀ a ≤ B.cards - 1, ∀ s ≤ B.slots - 1, ∀ a' ≤ B.cards - 1, ∀ s' ≤ B.slots - 1, W ⟨.data, 0, "pairs/earlier"⟩ [a, s, a', s'] = truth (B.request Y a' s' = B.request Y a s ∧ B.number a' s' < B.number a s)
  living : B.packed = true → ∀ e, Ok e → (living P B).val W e = truth ((32 * e B.span + if 32 ∣ P.g then 0 else e pos) / P.g * P.g < B.alive Y (B.number (e B.card) (e B.slot)))
theorem mem_if {α} {c : Prop} [Decidable c] {x : α} {l l' : List α} (h : c) (m : x ∈ l) : x ∈ if c then l else l' := by rwa [if_pos h]
theorem fixed (D : Based (bodyData P B) W) : Fixed P B W := by
  have b {q} (m : q ∈ bodyData P B) := D.data q m
  have k {q} (m : q ∈ linkData P) := b (List.mem_append_left _ (List.mem_append_right _ m))
  have f {q} (m : q ∈ _) := b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ m)))
  have t {q} (t : P.total = true) (m : q ∈ _) := k (List.mem_append_right _ (mem_if t m))
  have u {j} (hj : j < P.pushes) {q} (m : q ∈ _) := b (List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, m⟩))
  have pos : 0 < P.reach 10 := by unfold Setting.reach; split_ifs <;> omega
  refine ⟨fun _ _ => D.small _, fun _ _ _ _ _ _ => b (.head _) _ (by simp; omega), fun _ _ _ _ _ _ => f (.head _) _ (by simp [tops]; omega), fun _ _ _ _ => f (.tail _ (.head _)) _ (by simp [tops]; omega),
    fun _ _ _ _ => f (.tail _ (.tail _ (.head _))) _ (by simp [tops]; omega), fun _ _ _ _ => f (.tail _ (.tail _ (.tail _ (.head _)))) _ (by simp; omega), fun x hx y hy _ _ => ?_,
    fun _ _ _ _ _ _ => k (.tail _ (.head _)) _ (.cons ‹_› (by simp; omega)), fun c x _ y _ _ _ => ?_, fun c _ _ => t c (.tail _ (.head _)) _ (by simp; omega),
    fun c _ _ => t c (.tail _ (.tail _ (.head _))) _ (by simp; omega), fun c _ _ _ _ => t c (.tail _ (.tail _ (.tail _ (.head _)))) _ (by simp; omega), fun _ m _ _ => u m (.head _) _ (by simpa),
    fun _ m _ _ => u m (.tail _ (.head _)) _ (by simpa)⟩
  · refine (k (.head _) _ (.cons (by simp only [volume_linked]; exact Nat.le_sub_one_of_lt (by nlinarith)) (.cons ‹_› .nil))).trans ?_
    simp only [volume_linked, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, Nat.mul_add_div pos, Nat.mul_add_mod, Nat.div_eq_of_lt hy, Nat.mod_eq_of_lt hy, add_zero]
  · refine (t c (.head _) _ (by simp [volume_linked, Setting.reach, c]; omega)).trans ?_
    simp only [volume_linked, Setting.reach, c, if_true, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, OfNat.ofNat_ne_zero, if_false, show (264 * x + y) / 264 = x by omega, show (264 * x + y) % 264 = y by omega]
theorem known (D : Based (bodyData P B ++ seatData P B Y) W) : Known P B Y W := by
  have s {q} (m : q ∈ seatData P B Y) := D.data q (List.mem_append_right _ m)
  refine ⟨fixed (D.mono (List.subset_append_left ..)), fun x _ y _ _ _ => ?_, fun _ _ _ _ => s (.tail _ (.head _)) _ (by simp; omega), fun _ _ _ _ _ _ _ _ => s (.tail _ (.tail _ (.head _))) _ (by simp [tops, Batch.card, Batch.slot, *]), fun c e he => ?_⟩
  · refine (s (.head _) _ (by simp; omega)).trans ?_
    simp only [List.getD_cons_succ, List.getD_cons_zero, show (2 * x + y) / 2 = x by omega, show (2 * x + y) % 2 = y by omega]
  · refine Eq.trans (by simp [living, datum]) ((s (List.mem_append_right _ (mem_if c (.head _))) _ (Ok.tops he _)).trans ?_)
    split_ifs <;> simp
theorem Fixed.of {L} (K : Fixed P B W) (small : ∀ i key l, 2 * |L ⟨.cell, i, key⟩ l| < prime) (d : ∀ i key, L ⟨.data, i, key⟩ = W ⟨.data, i, key⟩) : Fixed P B L :=
  ⟨small, by simpa only [d] using K.rotation, by simpa only [d] using K.last, by simpa only [d] using K.upper, by simpa only [d] using K.below, by simpa only [d] using K.lo, by simpa only [d] using K.shift,
    by simpa only [d] using K.table, by simpa only [d] using K.whole, by simpa only [d] using K.powers, by simpa only [d] using K.size, by simpa only [d] using K.quarter, by simpa only [d] using K.index,
    by simpa only [d] using K.phi⟩
theorem Known.beside {L} (K : Known P B Y W) (same : ∀ n, n.kind ≠ .long → L n = W n) : Known P B Y L :=
  have d (i key) : L ⟨.data, i, key⟩ = W ⟨.data, i, key⟩ := same _ (by simp)
  ⟨K.toFixed.of (fun i key l => by rw [same ⟨.cell, i, key⟩ (by simp)]; exact K.small ..) d, by simpa only [d] using K.heated, by simpa only [d] using K.first, by simpa only [d] using K.earlier, fun p e he => (congrFun (d 0 "living") _).trans (K.living p e he)⟩
/-- The rounded product of two mantissas. -/
def product (x y : ℕ) (k : ℤ) : ℤ := near ((128 + x) * (128 + y) * 2 ^ k)
theorem product_small {x y : ℕ} {k : ℤ} (hx : x < 128) (hy : y < 128) (hk : k ≤ -17) : product x y k = 0 := by
  have : (2 : ℚ) ^ k ≤ 2 ^ (-17 : ℤ) := zpow_le_zpow_right₀ one_le_two hk
  have a : (x : ℚ) ≤ 127 := by exact_mod_cast (by omega)
  have b : (y : ℚ) ≤ 127 := by exact_mod_cast (by omega)
  refine near_small (lt_of_le_of_lt ((abs_of_nonneg (by positivity)).trans_le <| mul_le_mul (mul_le_mul (add_le_add_right a _) (add_le_add_right b _) (by positivity) (by norm_num)) this (by positivity) (by norm_num)) (by norm_num))
theorem product_whole (x y k : ℕ) : product x y k = (128 + x) * (128 + y) * 2 ^ k := by rw [← near_int (_ * _ * _), product]; push_cast; rfl
theorem rounded_eq (x y k : ℕ) : rounded x y k = product x y (k - 16) := by
  rw [product, near, if_pos (by positivity), rounded, show ((128 + x) * (128 + y) * 2 ^ (k - 16 : ℤ) + 1 / 2 : ℚ) = ((128 + x) * (128 + y) * 2 ^ (k + 1) + 2 ^ 16 : ℤ) / (2 ^ 17 : ℕ) by
    rw [zpow_sub₀ two_ne_zero, zpow_natCast]; push_cast; ring, Rat.floor_intCast_div_natCast]
  push_cast; omega
@[irreducible] def modulus : ℕ := prime.toNat
abbrev Residue := ZMod modulus
theorem residue_eq {x y : ℤ} : (x : Residue) = y ↔ prime ∣ x - y := by rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]; unfold modulus; rfl
theorem residue_sub {x y : Ex} (h : prime ∣ (x - y).val W e) : (x.val W e : Residue) = y.val W e := residue_eq.2 (Ex.val_sub x y ▸ h)
/-- The link's rank at an index, and back. -/
def rankOf (P : Setting) (key : ℕ) (e : Env) : ℕ := if P.total then 4 * e (up P key) + e (down key) else e (up P key)
def put (P : Setting) (key a : ℕ) (e : Env) : Env := if P.total then update (update e (up P key) (a / 4)) (down key) (a % 4) else update e (up P key) a
def spot (P : Setting) (a : ℕ) : List ℕ := if P.total then [a / 4, a % 4] else [a]
@[simp] theorem put_other {v : Var} (h : v.name ≠ 76 + key) (h' : v.name ≠ 77 + key) : put P key a e v = e v := by unfold put; split_ifs <;> simp [h, h']
@[simp] theorem rankOf_put : rankOf P key (put P key a e) = a := by unfold rankOf put; split_ifs <;> simp [Nat.div_add_mod]
@[simp] theorem rankOf_update {v : Var} {k} (h : 76 + key ≠ v.name) (h' : 77 + key ≠ v.name) : rankOf P key (update e v k) = rankOf P key e := by simp [rankOf, h, h']
@[simp] theorem rankOf_other : rankOf P 0 (put P 10 a e) = rankOf P 0 e := by simp [rankOf]
theorem map_linked (he : Ok e) : (linked P key).map e = spot P (rankOf P key e) := by
  have := he (down key); unfold linked spot rankOf; split_ifs <;> simp at *; omega
theorem put_ok (he : Ok e) (ha : a < P.reach key) : Ok (put P key a e) := by
  unfold put Setting.reach at *; split_ifs at * <;> first | exact (he.update (by simp [*]; omega)).update (by simp; omega) | exact he.update (by simp [*]; omega)
theorem rankOf_lt (he : Ok e) : rankOf P key e < P.reach key := by
  have := he (down key); have := he (up P key); unfold rankOf Setting.reach; split_ifs <;> simp [*] at * <;> omega
theorem Low.put {ixs} (lo : Low ixs) : vals (put P key a e) ixs = vals e ixs := by
  unfold Far.put; split_ifs
  exacts [by rw [lo _ _ _ (by simp; omega), lo _ _ _ (by simp; omega)], lo _ _ _ (by simp; omega)]
theorem sum_linked (vs) (x : Ex) : (Ex.sums (linked P key ++ vs) x).val W e = ∑ a ∈ range (P.reach key), (Ex.sums vs x).val W (put P key a e) := by
  unfold linked put Setting.reach; cases t : P.total; · simp [t]
  simp only [if_true, List.cons_append, List.nil_append, Ex.sums_cons, Ex.val_sum, up_top, down_top, t]
  split_ifs <;> [rw [show 272 = 68 * 4 from rfl]; rw [show 264 = 66 * 4 from rfl]]
  all_goals
    rw [sum_range_mul]
    exact sum_congr rfl fun u _ => sum_congr rfl fun d m => by have := mem_range.1 m; rw [show (4 * u + d) / 4 = u by omega, show (4 * u + d) % 4 = d by omega]
theorem val_linkTable (K : Fixed P B W) (he : Ok e) : ((linkTable P).val W e : Residue) =
    product (16 * e (high 0) + e (low 0)) (16 * e (high 10) + e (low 10)) (rankOf P 0 e + rankOf P 10 e - if P.total then 277 else 42) := by
  have := he (high 0); have := he (low 0); have := he (high 10); have := he (low 10); have ha := rankOf_lt (P := P) (key := 0) he; have hb := rankOf_lt (P := P) (key := 10) he
  simp only [high_top, low_top] at *
  have ix {v : Var} (hv : v.name = 78 ∨ v.name = 79) (k) : (Ix.on (linked P 0 ++ linked P 10)).val (update e v k) = P.reach 10 * rankOf P 0 e + rankOf P 10 e := by
    unfold linked rankOf Setting.reach; cases t : P.total <;> rcases hv with hv | hv <;> simp [Ix.val, volume, tops, t, hv] <;> ring
  have hx : 16 * e (high 0) + e (low 0) < 128 := by omega
  have hy : 16 * e (high 10) + e (low 10) < 128 := by omega
  simp only [linkTable, Ex.val_add, Ex.val_sum, Ex.val_mul, Ex.val_leaf, vals_cons, vals_nil, ix (v := shifted P) (.inl rfl), Ix.val_one, update_self, val_two, low_top]
  rw [sum_congr rfl fun k m => by have := Nat.le_of_lt_succ (mem_range.1 m); rw [K.shift _ ha _ hb k this, update_other (by simp), update_other (by simp), update_other (by simp), update_other (by simp), K.table k this _ hx _ hy]]
  generalize rankOf P 0 e = a at *; generalize rankOf P 10 e = b at *
  cases t : P.total <;> simp only [Setting.reach, t, shifted_top, truth, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, if_true, Bool.false_eq_true, if_false, OfNat.ofNat_ne_zero, Ex.val_zero, add_zero] at ha hb ix ⊢
  · by_cases c : 26 ≤ a + b
    · rw [if_pos (show 26 ≤ a + b ∧ _ by omega), if_pos (by omega), if_neg (by omega), rounded_eq]; congr 2; omega
    · rw [product_small hx hy (by omega)]; simp [c]
  simp only [Ex.val_sum, Ex.val_mul, Ex.val_leaf, vals_cons, vals_nil, ix (v := whole) (.inr rfl), Ix.val_one, update_self, val_two, low_top, datum, vals_each, List.map_cons, List.map_nil, whole_top, K.size t _ hx, K.size t _ hy]
  rw [sum_congr rfl fun k m => by rw [K.whole t a ha b hb k (mem_range.1 m), K.powers t k (mem_range.1 m)]]
  simp only [truth, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range]
  by_cases c : 277 ≤ a + b
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le c
    rw [show (a + b - 277 : ℤ) = k by omega, product_whole, if_neg (show ¬(261 ≤ a + b ∧ _) by omega), if_pos (show a + b - 276 < 260 by omega), if_neg (show ¬ a + b - 276 = 0 by omega), show a + b - 276 - 1 = k by omega]
    have : (((2 ^ k : ℤ).bmod prime.toNat : ℤ) : Residue) = (2 ^ k : ℤ) := residue_eq.2 Int.dvd_bmod_sub_self
    simp only [Nat.reduceAdd, Nat.reduceLT, if_true, zero_add, Int.cast_mul, this]; push_cast; ring
  by_cases d : 261 ≤ a + b
  · rw [if_pos (show 261 ≤ a + b ∧ _ by omega), if_pos (by omega), if_neg (by omega), rounded_eq, show a + b - 276 = 0 by omega, show ((a + b - 261 : ℕ) : ℤ) - 16 = a + b - 277 by omega]; simp only [Nat.reduceAdd, Nat.reduceLT, if_true, add_zero]
  · rw [product_small hx hy (by omega), show a + b - 276 = 0 by omega, if_neg (show ¬(261 ≤ a + b ∧ _) by omega)]; simp only [Nat.reduceAdd, Nat.reduceLT, if_true, add_zero]
@[simp] theorem val_part (s : Site) (role vs ixs) : (part i s role vs ixs).val W e = W ⟨.cell, i, s.table.table.key ++ "_codes/" ++ role⟩ (vals e ixs ++ vs.map e) := by simp [part, cell]
theorem sum_three {n U V} {G : ℕ → ℕ → ℕ → Residue} (hU : U < 8) (hV : V < 16) {F : ℕ → Residue} (h : ∀ b < n, ∀ u < 8, ∀ v < 16, G b u v = if u = U ∧ v = V then F b else 0) :
    ∑ b ∈ range n, ∑ u ∈ range 8, ∑ v ∈ range 16, G b u v = ∑ b ∈ range n, F b :=
  sum_congr rfl fun b m => by rw [sum_congr rfl fun u mu => sum_congr rfl fun v mv => h b (mem_range.1 m) u (mem_range.1 mu) v (mem_range.1 mv)]; simp [ite_and, hU, hV]
/-- The links of keys alone. -/
def keyLinks (P : Setting) (Z : Frame) (B : Seats) (i : ℕ) : Rules := { zero := (links P Z B i).take 1 ++ (links P Z B i).drop (if P.total then 4 else 3) }
theorem keyLinks_of (H : Rules.Hold { zero := links P Z B i } W) : (keyLinks P Z B i).Hold W := fun e he =>
  ⟨fun x m => (H e he).zero x ((List.mem_append.1 m).elim List.mem_of_mem_take List.mem_of_mem_drop), nofun, nofun⟩
section
variable (K : Fixed P B W) (H : (keyLinks P Z B i).Hold W) (he : Ok e)
include K H he
theorem key_ranks (c : Hots P W i (keys Z B i).table.table.key (vals e (keys Z B i).table.ixs) h l p r) (ha : a < P.reach 10) :
    W ⟨.cell, i, (keys Z B i).table.table.key ++ "_codes/" ++ "ranks"⟩ (vals e (keys Z B i).table.ixs ++ spot P a) = if a + (if P.total then 0 else 1) = P.order p r then 1 else 0 := by
  have lo : Low (keys Z B i).table.ixs := low_channel (by simp)
  have o := put_ok (key := 10) he ha; have z := c.sizes
  cases t : P.total
  · have := stored_is K.small H o (.tail _ (by simp only [links, t]; exact .head _)) (z := if a + 1 = r then 1 else 0) (by
      rw [val_readAt (f := fun k => if k = r then 1 else 0) (by simp) fun k m => by simpa [lo _ (states _), lo.put] using c.ranks k m]
      simp [put, t, add_comm]; omega) (by split_ifs <;> simp)
    simpa [lo.put, put, spot, Setting.order, t, lo _ (up P 10)] using this
  · have := stored_is K.small H o (.tail _ (by simp only [links, t]; exact .head _)) (z := if a = 4 * r + p % 4 then 1 else 0) (by
      simp only [Setting.reach, t, if_true, OfNat.ofNat_ne_zero, if_false] at ha
      simp [put, t, lo _ (up P 10), lo _ (down 10), c.ranks (a / 4) (by simp [Setting.code, t, Total.code]; omega), c.below t (a % 4) (by omega)]; split_ifs <;> omega) (by split_ifs <;> simp)
    simpa [lo.put, put, spot, Setting.order, t, lo _ (up P 10), lo _ (down 10)] using this
theorem looked_val (c : Hots P W i (keys Z B i).table.table.key (vals e (keys Z B i).table.ixs) h l p r) (ha : a < P.reach 0) {x y} (hx : x < 8) (hy : y < 16) :
    (W ⟨.cell, i, (keys Z B i).table.table.key ++ "_codes/" ++ "looked"⟩ (vals e (keys Z B i).table.ixs ++ (spot P a ++ [x, y])) : Residue) =
      P.sign h * product (16 * x + y) (16 * P.upper h + l) (a + P.order p r - if P.total then 277 else 43) := by
  have lo : Low (keys Z B i).table.ixs := low_channel (by simp)
  have o := ((put_ok (key := 0) he ha).update (v := high 0) (i := x) (by simp; omega)).update (v := low 0) (i := y) (by simp; omega)
  have z := residue_sub ((H _ o).zero _ (.head _)); have s := c.sizes; dsimp only at z
  rw [val_part, List.map_append, map_linked o, sum_linked] at z
  simp only [lo _ (low 0) _ (by simp), lo _ (high 0) _ (by simp), lo.put, Ex.sums_cons, Ex.sums_nil, Ex.val_sum, Ex.val_mul, high_top, low_top] at z
  push_cast at z
  rw [sum_three s.1 s.2.1 (F := fun b => if b + (if P.total then 0 else 1) = P.order p r then ((P.sign h * product (16 * x + y) (16 * P.upper h + l) (a + b - if P.total then 277 else 42) : ℤ) : Residue) else 0) fun b m u mu v mv => by
    have q := ((put_ok o m).update (v := high 10) (i := u) (by simp; omega)).update (v := low 10) (i := v) (by simp; omega)
    rw [val_linkTable K q, val_part, val_part, map_linked q]
    simp only [lo _ (low 10) _ (by simp), lo _ (high 10) _ (by simp), lo _ (low 0) _ (by simp), lo _ (high 0) _ (by simp), lo.put]
    simp [key_ranks K H he c m, c.mantissas u mu v mv]; split_ifs <;> simp [*, mul_comm]] at z
  simp only [List.map_cons, List.map_nil, update_self, rankOf_update, rankOf_put, high_name, low_name, ne_eq, Nat.reduceAdd, Nat.reduceEqDiff, not_false_eq_true, update_other] at z
  rw [z]
  cases t : P.total <;> simp only [t, if_true, Bool.false_eq_true, if_false, add_zero, Setting.reach, OfNat.ofNat_ne_zero] at s ha ⊢
  · generalize P.order p r = o at *
    rcases o with _ | o
    · rw [product_small (by omega) (by omega) (by omega)]; simp
    · simp only [add_left_inj, sum_ite_eq', mem_range, if_pos (show o < 27 by omega), Int.cast_mul, show (a : ℤ) + (o + 1 : ℕ) - 43 = a + o - 42 by omega]
  · rw [sum_ite_eq', if_pos (mem_range.2 (by omega)), Int.cast_mul]
end
variable (K : Known P B Y W) (H : Rules.Hold { zero := links P Z B i } W) (he : Ok e)
include K H he
theorem query_ranks (c : Hots P W i (queries Z B i).table.table.key (vals e (queries Z B i).table.ixs) h l p r) (ha : a < P.reach 0) : let name role := (⟨.cell, i, (queries Z B i).table.table.key ++ "_codes/" ++ role⟩ : Nm)
    W (name "fine") (vals e (queries Z B i).table.ixs ++ spot P a) = (if a + (if P.total then 0 else 1) = P.order p r + (if P.total then 7 else 0) then 1 else 0) ∧
    ∀ k ≤ 64, W (name "coarse") (vals e (queries Z B i).table.ixs ++ ((if P.total then [k] else []) ++ spot P a)) = if a + (if P.total then 4 * k else 8) = P.order p r then 1 else 0 := by
  have lo : Low (queries Z B i).table.ixs := low_channel (by simp)
  have o := put_ok (key := 0) he ha; have z := c.sizes
  have R {e'} (q : vals e' (queries Z B i).table.ixs = vals e (queries Z B i).table.ixs) (k) (m : k ≤ P.code.ranks) : (part i (queries Z B i) "rank_states" [states P.code.ranks]).val W (update e' (states P.code.ranks) k) = if k = r then 1 else 0 := by
    simpa [lo _ (states _), q] using c.ranks k m
  cases t : P.total
  · have u (z : ℕ) : (readAt (states P.code.ranks) (shift z (up P 0)) (part i (queries Z B i) "rank_states" [states P.code.ranks])).val W (put P 0 a e) = if a + z = r then 1 else 0 := by
      rw [val_readAt (f := fun k => if k = r then 1 else 0) (by simp) (R lo.put)]; simp [put, t, add_comm]; omega
    have f := stored_is K.small H o (.tail _ (by rw [t]; exact .tail _ (.head _))) (u 1) (by split_ifs <;> simp)
    have g := stored_is K.small H o (.tail _ (by rw [t]; exact .head _)) (u 8) (by split_ifs <;> simp)
    exact ⟨by simpa [put, spot, Setting.order, t, lo _ (up P 0)] using f, fun _ _ => by simpa [put, spot, Setting.order, t, lo _ (up P 0)] using g⟩
  simp only [Setting.reach, t, if_true] at ha z
  have n : P.code.ranks = 65 := by simp [Setting.code, t, Total.code]
  have b := c.below t
  refine ⟨?_, fun k hk => ?_⟩
  · have u (z : ℕ) : (Ex.sum (states P.code.ranks) (.tie (shift z (states P.code.ranks)) (var (up P 0)) * part i (queries Z B i) "rank_states" [states P.code.ranks])).val W (put P 0 a e) = if z + r = a / 4 then 1 else 0 := by
      rw [Ex.val_sum, sum_congr rfl (g := fun k => if k = r then if z + k = a / 4 then 1 else 0 else 0) fun k m => by rw [Ex.val_mul, R lo.put k (Nat.le_of_lt_succ (mem_range.1 m))]; simp [put, t]]
      simp; omega
    have := stored_is K.small H o (.tail _ (by rw [t]; exact .tail _ (.tail _ (.head _)))) (z := if a = 4 * r + p % 4 + 7 then 1 else 0) (by
      rw [Ex.val_add, Ex.val_mul, Ex.val_mul, Ex.val_mul, u, u, val_readAt (f := fun k => if k = p % 4 then 1 else 0) (by simp) fun k m => by simpa [lo _ another, lo.put] using b k (Nat.lt_succ_of_le m)]
      simp [b 0, put, t, lo _ (up P 0), lo _ (down 0)]; split_ifs <;> omega) (by split_ifs <;> simp)
    simpa [put, spot, Setting.order, t, lo _ (up P 0), lo _ (down 0)] using this
  · have o' := o.update (v := rung) hk
    have q : vals (update (put P 0 a e) rung k) (queries Z B i).table.ixs = vals e (queries Z B i).table.ixs := by rw [lo _ _ _ (by simp), lo.put]
    have u := stored_is K.small H o' (.tail _ (by rw [t]; exact .head _)) (z := if k + a / 4 = r then 1 else 0) (by
      rw [val_readAt (f := fun k => if k = r then 1 else 0) (by simp) (R q)]; simp [put, t]; omega) (by split_ifs <;> simp)
    have := stored_is K.small H o' (.tail _ (by rw [t]; exact .tail _ (.head _))) (z := if a + 4 * k = 4 * r + p % 4 then 1 else 0) (by
      simp only [vals_append, vals_each, q] at u
      rw [Ex.val_mul, val_part, val_part, q, u]; simp [put, t, b (a % 4) (by omega)]; split_ifs <;> omega) (by split_ifs <;> simp)
    simpa [q, put, spot, Setting.order, t, lo _ (up P 0), lo _ (down 0), lo _ rung] using this
omit K H he
/-- The states of a code, and the number that they name. -/
structure States where
  (h l p r : ℕ)
def States.number (P : Setting) (x : States) : ℤ := P.sign x.h * (128 + (16 * P.upper x.h + x.l : ℕ)) * 2 ^ P.order x.p x.r
def Reads (P : Setting) (W : World) (i : ℕ) (s : Site) (Q : List ℕ → States) : Prop := ∀ e, Ok e → let l := vals e s.table.ixs; Hots P W i s.table.table.key l (Q l).h (Q l).l (Q l).p (Q l).r
theorem reads (K : Fixed P B W) {s : Site} (lo : Low s.table.ixs) (hk : key = 0 ∨ key = 10) (H : (hots P i s key).Hold W) : ∃ Q, Reads P W i s Q := by
  have (l : List ℕ) : ∃ x : States, ∀ e, Ok e → vals e s.table.ixs = l → Hots P W i s.table.table.key l x.h x.l x.p x.r := by
    by_cases c : ∃ e, Ok e ∧ vals e s.table.ixs = l; swap; · exact ⟨⟨0, 0, 0, 0⟩, fun e a b => absurd ⟨e, a, b⟩ c⟩
    obtain ⟨e, a, rfl⟩ := c; obtain ⟨h, l, p, r, c⟩ := hots_at K.small K.quarter lo hk H a
    exact ⟨⟨h, l, p, r⟩, fun _ _ _ => c⟩
  choose Q q using this; exact ⟨Q, fun e a => q _ e a rfl⟩
theorem near_numbers (x y : States) (k : ℤ) : near (x.number P * y.number P * 2 ^ k) = P.sign x.h * (P.sign y.h * product (16 * P.upper x.h + x.l) (16 * P.upper y.h + y.l) (P.order x.p x.r + P.order y.p y.r + k)) := by
  rw [product, ← near_sign (sign_cases ..), ← near_sign (sign_cases ..), zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, States.number, States.number]; push_cast; congr 1; simp only [zpow_natCast]; ring
/-- The sum of the rounded products of a query and a key. -/
def dot (P : Setting) (Q R : List ℕ → States) (row key : List ℕ) (k : ℤ) : ℤ := ∑ c ∈ range 128, near ((Q (row ++ [c])).number P * (R (key ++ [c])).number P * 2 ^ k)
/-- The key's place. -/
def atKey (B : Seats) (e : Env) : Env := update (update (update (update e B.card (e (keyCard B))) B.slot (e (keySlot B))) B.span (e (Axis.keyspan B.toBatch))) pos (e Axis.key)
theorem atKey_ok (he : Ok e) : Ok (atKey B e) := (((he.update (v := B.card) (he (keyCard B))).update (v := B.slot) (he (keySlot B))).update (v := B.span) (he (Axis.keyspan _))).update (v := pos) (he Axis.key)
@[simp] theorem atKey_tok (fs) : vals (atKey B e) (tok B.toBatch fs) = vals e (keyIx B) ++ fs.map (atKey B e) := by simp [atKey, keyIx, row]
@[simp] theorem atKey_other {v : Var} (h : 4 ≤ v.name) : atKey B e v = e v := by simp [atKey, show v.name ≠ 0 by omega, show v.name ≠ 1 by omega, show v.name ≠ 2 by omega, show v.name ≠ 3 by omega]
/-- Whether head h reads source g, in the copy of card a. -/
def onAt (W : World) (i a h g : ℕ) : ℤ := W ⟨.cell, i, "copies"⟩ [0, a, h, g, 0]
@[simp] theorem val_picked : (picked Z B i).val W e = onAt W i (e B.card) (e Z.head) (e Z.source) := by simp [picked, copies, Cell.bits, onAt]
theorem products_val (K : Known P B Y W) (H : Rules.Hold { zero := links P Z B i } W) (he : Ok e) (s0 : 0 < Z.sources) {Q R} (hQ : Reads P W i (queries Z B i) Q) (hR : Reads P W i (keys Z B i) R) {role} {more : List Var} {α β : ℕ}
    (far : ∀ v ∈ more, v.name = 80) (fits : (if P.total then 261 else 27) + β < P.reach 0 + α ∧ (if P.total then 261 else 27) + 16 ≤ if P.total then 277 else 43)
    (ranks : ∀ e', Ok e' → let l := vals e' (queries Z B i).table.ixs; ∀ a < P.reach 0, W ⟨.cell, i, (queries Z B i).table.table.key ++ "_codes/" ++ role⟩ (l ++ (more.map e ++ spot P a)) = if a + α = P.order (Q l).p (Q l).r + β then 1 else 0) :
    ((products P Z B i (part i (queries Z B i) role (more ++ linked P 0))).val W e : Residue) =
      (∑ g ∈ range Z.sources, onAt W i (e B.card) (e Z.head) g * dot P Q R (vals e (tok B.toBatch [Z.head])) (vals e (keyIx B) ++ [g]) (β - α - if P.total then 277 else 43) : ℤ) := by
  have lo : Low (queries Z B i).table.ixs := low_channel (by simp)
  simp only [products, List.cons_append, List.nil_append, Ex.sums_cons, Ex.val_sum (v := Z.source), Ex.val_sum (v := pair), Ex.val_sum (v := side), sum_linked, Frame.source_top, Nat.sub_add_cancel s0, pair_top, side_top, dot]
  push_cast
  refine sum_congr rfl fun g mg => ?_
  rw [show 128 = 64 * 2 from rfl, sum_range_mul, mul_sum]
  refine sum_congr rfl fun u mu => ?_
  rw [mul_sum]; refine sum_congr rfl fun v mv => ?_
  have o := ((he.update (v := Z.source) (i := g) (Nat.le_sub_one_of_lt (mem_range.1 mg))).update (v := pair) (i := u) (Nat.le_of_lt_succ (mem_range.1 mu))).update (v := side) (i := v) (Nat.le_of_lt_succ (mem_range.1 mv))
  have q := hQ _ o; have k := hR _ (atKey_ok (B := B) o); have rk := ranks _ o; have lk := fun a ha x y => looked_val K.toFixed (keyLinks_of H) (atKey_ok o) k (a := a) ha (x := x) (y := y)
  have eq : vals (update (update (update e Z.source g) pair u) side v) (queries Z B i).table.ixs = vals e (tok B.toBatch [Z.head]) ++ [2 * u + v] := by simp [queries, Bf16.queries, site, channel]
  have ek : vals (atKey B (update (update (update e Z.source g) pair u) side v)) (keys Z B i).table.ixs = vals e (keyIx B) ++ [g] ++ [2 * u + v] := by simp [keys, site, channel, keyIx, -vals_tok]
  rw [eq] at q rk; rw [ek] at k lk; dsimp only at q k rk
  generalize Q _ = x at *; generalize R _ = y at *
  have sx := q.sizes; have sy := k.sizes
  simp only [Ex.sums_nil, Ex.val_sum, Ex.val_mul, high_top, low_top]; push_cast
  rw [sum_three sx.1 sx.2.1 (F := fun a => if a + α = P.order x.p x.r + β then onAt W i (e B.card) (e Z.head) g * ((P.sign x.h * (P.sign y.h * product (16 * P.upper x.h + x.l) (16 * P.upper y.h + y.l) (a + P.order y.p y.r - if P.total then 277 else 43)) : ℤ) : Residue) else 0)
    fun a m x' mx y' my => by
      have o' := ((put_ok o m).update (v := high 0) (i := x') (by simp; omega)).update (v := low 0) (i := y') (by simp; omega)
      have mo : more.map (update (update (put P 0 a (update (update (update e Z.source g) pair u) side v)) (high 0) x') (low 0) y') = more.map e := List.map_congr_left fun w m => by simp [far w m]
      rw [val_part, val_part, val_part, List.map_append, List.map_append, map_linked o', mo]
      simp only [lo _ (low 0) _ (by simp), lo _ (high 0) _ (by simp), lo.put, eq, List.map_cons, List.map_nil, update_self, rankOf_update, rankOf_put, high_name, low_name, ne_eq, Nat.reduceAdd, Nat.reduceEqDiff, not_false_eq_true, update_other,
        rk a m, q.mantissas x' mx y' my]
      have := lk a m x' y' mx my
      simp [keyIx] at this
      simp [keyIx, channel, this]; split_ifs <;> simp [*, mul_assoc], near_numbers]
  by_cases c : P.order x.p x.r + β < α
  · rw [product_small (by omega) (by omega) (by split_ifs at * <;> omega), sum_eq_zero fun a _ => if_neg (by omega)]; simp
  · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
    simp only [ha, add_comm α, add_left_inj, sum_ite_eq', mem_range, if_pos (show a < P.reach 0 by omega)]
    congr 5; omega
end KL.Far
