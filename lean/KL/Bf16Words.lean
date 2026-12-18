-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Words.lean: words, norms, the sigmoid's steps and sums over tiles, in the world of long tensors. -/
import KL.Bf16Rules
import KL.Bf16Near
import KL.IntsAttend
set_option exponentiation.threshold 900
namespace KL.Bf16
open Finset Function Spec Nemotron Dy
open Ints (Here Near atKey map_update)
open Nemotron.Axis (keyspan tile)
variable {W L : World} {e : Env} {B : Batch} {Z : Frame} {a s t i : ℕ} {D : Data} {S : Starts}

theorem total_here (h : Here B a s t e) (v : Var) {x : Dy} {f : ℕ → ℚ} {n} (hn : v.top + 1 = n) (H : ∀ k < n, Here B a s t (update e v k) → x.val L (update e v k) = f k)
    (hv : 4 ≤ v.name := by simp) : (Dy.sum v x).val L e = ∑ k ∈ range n, f k :=
  (val_sum ..).trans (hn ▸ sum_congr rfl fun k m => H k (hn ▸ mem_range.1 m) (h.update v (by simpa [Nat.lt_succ_iff] using m) hv))
@[simp] theorem val_long (i key ixs p) : (long i key ixs p).val L e = L ⟨.long, i, key⟩ (vals e ixs) / 2 ^ p := rfl
/-- The values of expressions, for simp only. -/
macro "reals" "[" l:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Words.field, List.forall_mem_cons, Dy.val_sub, Dy.val_add, Dy.val_mul, val_long, Dy.val_two, Dy.val_ofNat, Dy.val_one, Dy.val_whole, List.map_nil, List.map_cons, List.foldr_nil, pow_zero, div_one,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceLeDiff, forall_const, le_refl, zpow_neg, zpow_ofNat, update_self, $l,*] $[$loc]?)
theorem zeros {l} (h : (exactly l).At L e) : ∀ a ∈ l, a.val L e = 0 := h.exact.zero
theorem val_power (b : Beside D W L) (he : Ok e) {v} (m : powers v.top ∈ D) : (power v).val L e = 2 ^ e v := by simp [power, show L ⟨.long, v.top, "powers"⟩ _ = _ from b.data _ m [e v] (.cons (he v) .nil), powers]

/-- The bit k of a token's words. -/
def Words.bit (t : Words) (L : World) (e : Env) (k : ℕ) : ℤ := L ⟨.cell, t.layer, t.key⟩ (0 :: (vals e t.ixs ++ [k / 32, k % 32]))
section
variable {t : Words} (h : t.rules.Hold L) (he : Ok e) (n : 0 < t.n) (free : ∀ k j, vals (update (update e (word t.n) k) lane j) t.ixs = vals e t.ixs)
include n free
theorem Words.sum (x : Dy) : (Dy.sums [word t.n, lane] (t.cell.plane 0 * x)).val L e = ∑ k ∈ range (t.n * 32), t.bit L e k * x.val L (update (update e (word t.n) (k / 32)) lane (k % 32)) := by
  simp only [sum_range_mul, sums_cons, sums_nil, val_sum, word_top, Nat.sub_add_cancel n, lane_top]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j m => by have := mem_range.1 m; simp [Cell.bits, cell, bit, free, show (32 * k + j) / 32 = k by omega, Nat.mod_eq_of_lt this]
include h he
theorem Words.bits : Bits (t.bit L e) (t.n * 32) := fun k m => by
  simpa [Cell.bits, cell, bit, free] using (h _ ((he.update (v := word t.n) (i := k / 32) (by simp; omega)).update (v := lane) (i := k % 32) (by simp; omega))).plain.bits _ (.head _) 0 one_pos
theorem Words.range (b : Beside D W L) (m : powers 31 :: t.data ⊆ D) : ∀ f ∈ t.fields, f.2.1 + f.2.2 ≤ t.n → let x := L ⟨.long, t.layer, t.key ++ "/" ++ f.1⟩ (vals e t.ixs); 0 ≤ x ∧ x < 2 ^ (32 * f.2.2) := fun f hf le => by
  have z := (h e he).exact.zero _ (List.mem_map_of_mem hf)
  obtain ⟨r, le⟩ := Nat.exists_eq_add_of_le le
  rw [val_sub, Words.spell, Words.sum n free, sum_congr rfl (g := fun k => if 32 * f.2.1 ≤ k ∧ k < 32 * f.2.1 + 32 * f.2.2 then ((2 ^ (k - 32 * f.2.1) * t.bit L e k : ℤ) : ℚ) else 0) fun k hk => by
      have := mem_range.1 hk
      rw [val_mul, val_power b ((he.update (by simp; omega)).update (by simp; omega)) (m (.head _)), Dy.val_leaf, b.data _ (m (.tail _ (List.mem_map_of_mem hf))) _ (by simp [wordData]; omega)]
      simp [wordData]; split_ifs <;> first | omega | rfl | (rw [← pow_add, mul_comm]; congr 2; omega),
    show t.n * 32 = 32 * f.2.1 + 32 * f.2.2 + 32 * r by omega, sum_range_add, sum_range_add, sum_eq_zero fun k m => if_neg (by have := mem_range.1 m; omega),
    sum_eq_zero (s := Finset.range (32 * r)) fun k m => if_neg (by omega), sum_congr rfl fun k m => if_pos (by have := mem_range.1 m; omega)] at z
  simp only [field, val_long, Nat.add_sub_cancel_left, pow_zero, div_one, zero_add, add_zero, sub_eq_zero, ← Int.cast_sum, Int.cast_inj] at z
  exact z ▸ (Words.bits h he n free).spell _ _
end

theorem root_eq {m step k T : ℤ} {w total : ℚ} (hm : 0 ≤ m ∧ m < 8192) (hs : 0 ≤ step ∧ step * k = 2 ^ 223) (hT : 0 ≤ T ∧ total = T / 2 ^ 266)
    (lo : ((m + 8192) * step) ^ 2 * T ≤ w * 2 ^ 562) (hi : w * 2 ^ 562 < ((m + 8193) * step) ^ 2 * T) : inverseRoot w total = (m + 8192) * step / 2 ^ 148 := by
  lift m to ℕ using hm.1; lift step to ℕ using hs.1
  obtain ⟨s, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (show step ∣ 2 ^ 223 by exact_mod_cast Dvd.intro _ hs.2)
  have T0 : (0 : ℚ) < T := by exact_mod_cast hT.1.lt_of_ne (by rintro rfl; rw [Int.cast_zero, mul_zero] at lo hi; linarith)
  have q : 2 ^ 296 * w / total = w * 2 ^ 562 / T := by rw [hT.2]; field_simp
  have lo : (m + 8192) * 2 ^ s ≤ ⌊w * 2 ^ 562 / T⌋.toNat.sqrt := Nat.le_sqrt'.2 (Int.toNat_le_toNat (Int.le_floor.2 ((le_div_iff₀ T0).2 (by exact_mod_cast lo))) : Int.toNat (_ : ℕ) ≤ _)
  have hi : ⌊w * 2 ^ 562 / T⌋.toNat.sqrt < (m + 8193) * 2 ^ s := Nat.sqrt_lt'.2 ((Int.toNat_lt' (by positivity)).2 (Int.floor_lt.2 ((div_lt_iff₀ T0).2 (by exact_mod_cast hi))))
  simp only [inverseRoot, q]
  generalize Nat.sqrt _ = r at *
  have p := Nat.two_pow_pos s
  rw [show r.size = s + 14 from le_antisymm (Nat.size_le.2 (by rw [pow_add]; nlinarith)) (Nat.lt_size.2 (by rw [pow_add]; nlinarith)), Nat.add_sub_cancel, Nat.div_eq_of_lt_le lo hi]
  simp
theorem words_in : (∀ key, powers 31 :: (normWords B i key).data ⊆ longData Z B) ∧ powers 31 :: (queryWords Z B i).data ⊆ longData Z B ∧ powers 31 :: (routeWords B i).data ⊆ longData Z B := by
  simp [longData, Words.data, normWords, queryWords, routeWords]
theorem norm_forced (b : Beside (longData Z B) W L) (ok : 0 < Z.width) {key numbers x} (h : (normRules Z B i key numbers x).Hold L) (H : Here B a s t e) {X N} (hx : ∀ e, Here B a s t e → x.val L e = X (e Z.d))
    (hN : ∀ e, Ok e → (weights i numbers (each [number, piece])).val L e = N [e number, e piece]) : L ⟨.long, i, key ++ "/" ++ "factor"⟩ [a, s, t] / 2 ^ 148 = factor Z N X := by
  have r := Words.range (h.of_all (.head _)) H.ok (by simp [normWords]) (by simp [normWords]) b (words_in.1 ..)
  have z := zeros ((h e H.ok).of_all (.tail _ (.head _)))
  have g (k) (hk : k < 2) : (Dy.sum piece (weights i numbers [.num k, .on [piece]])).val L e = ∑ j ∈ range 4, N [k, j] :=
    total_here H piece rfl fun j _ H => by simpa [weights] using hN _ (H.ok.update (v := number) (i := k) (by simp; omega))
  have sq := total_here (L := L) H Z.d (x := x * x) (f := fun d => X d * X d) (Nat.sub_add_cancel ok) fun k _ H => by simp [hx _ H]
  reals [normWords, g 0 two_pos, g 1 one_lt_two, sq, H.tok] at r z
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, -⟩ := z
  obtain ⟨m, m', st, -, -, -, -, T, u, v, -⟩ := r
  have u := (Int.cast_nonneg (R := ℚ) u.1); have v := (Int.cast_nonneg (R := ℚ) v.1)
  rw [sub_eq_zero] at z2 z3 z4 z5
  rw [sub_sub, sub_eq_zero, z5, z4] at z6
  rw [z5, z4] at z7; rw [z6] at z8
  rw [factor, root_eq ⟨m.1, by have : _ + _ + (1 : ℤ) = 8192 := (by exact_mod_cast z3); omega⟩ ⟨st.1, by exact_mod_cast z2⟩ ⟨T.1, by linear_combination -z1⟩ (by linarith) (by linarith), z4]

theorem steps_sorted : sigmoidSteps.length = 1068 ∧ sigmoidSteps.IsChain (·.1 ≤ ·.1) := by decide +kernel
theorem sigmoid_eq {j} (hj : j < 1069) {x : ℚ} (lo : stepStarts.getD j 0 ≤ x * 2 ^ 133) (hi : x * 2 ^ 133 < (stepStarts.tail ++ [2 ^ 405]).getD j 0) : sigmoid x = (0 :: sigmoidSteps.map (coded ·.2)).getD j 0 / 2 ^ 133 := by
  obtain ⟨n, c⟩ := steps_sorted
  rw [sigmoid]; simp only [stepStarts, List.tail_cons] at lo hi
  generalize sigmoidSteps = l at *
  have : IsTrans (ℤ × ℕ) (·.1 ≤ ·.1) := ⟨fun _ _ _ => le_trans⟩
  have c := List.pairwise_iff_getElem.1 (List.isChain_iff_pairwise.1 c)
  conv_lhs => rw [← List.take_append_drop j l, List.reverse_append, List.find?_append, List.find?_eq_none.2 fun y m => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_reverse.1 m)
    rw [List.length_drop] at hk
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_map] at hi
    have : (l[j].1 : ℚ) ≤ l[j + k].1 := by cases k; exacts [le_rfl, by exact_mod_cast c _ _ _ _ (by omega)]
    push_cast at hi; simp only [List.getElem_drop, decide_eq_true_eq]; linarith]
  obtain _ | j := j; · simp
  rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map] at lo ⊢
  rw [List.take_succ_eq_append_getElem (by omega), List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons_of_pos (by push_cast at lo; simp only [decide_eq_true_eq]; linarith)]
  rfl

variable [Reach]
/-- The public tensors that are short have their values in both worlds. -/
structure Tiled (B : Batch) (S : Starts) (W L : World) : Prop where
  ok : B.tiled
  data : Based (bodyData B) W
  laid : Lays B S W
  same : ∀ n, n.kind ≠ .long → L n = W n
theorem Tiled.val (T : Tiled B S W L) (x : Ex) (e) (h : ∀ n ∈ x.names, n.kind = .data := by simp [triangle, inRow, datum]) : x.val L e = x.val W e := x.val_congr e fun n m => T.same n (by simp [h n m])
theorem Tiled.tiles (T : Tiled B S W L) : Based (tileData B) W := T.data.mono (List.subset_append_left ..)
theorem sum_tiles (hB : B.tiled) (h : Here B a s t e) {o τ} (ht : t = o + τ) (ho : 32 * least (e B.span) ≤ o) {G : ℕ → ℕ → ℚ} {f : ℕ → ℚ}
    (hx : ∀ k, Near (e B.span) k → ∀ j < 32, G (firstTile (e B.span) + k) j = if o ≤ 32 * k + j ∧ 32 * k + j ≤ t then f (32 * k + j - o) else 0) :
    ∑ l ∈ range ((tile B).top + 1), ∑ j ∈ range 32, (if e B.span = tileRow l then G l j else 0) = ∑ r ∈ range (τ + 1), f r := by
  obtain ⟨h1, h2, h3, -⟩ := h.span hB
  rw [← sum_product', sum_congr rfl (g := fun q => if e B.span = tileRow q.1 ∧ o ≤ 32 * tileColumn q.1 + q.2 ∧ 32 * tileColumn q.1 + q.2 ≤ t then f (32 * tileColumn q.1 + q.2 - o) else 0) fun q m => by
    simp only [mem_product, mem_range, Nat.lt_succ_iff (n := (tile B).top)] at m
    have := tile_of hB m.1
    rw [ite_and]; exact if_ctx_congr .rfl (fun p => by rw [← hx _ (p ▸ ⟨this.2.2.2, this.2.2.1⟩) _ m.2, p, ← this.2.1]) fun _ => rfl, ← sum_filter]
  have p (r) (m : r ≤ τ) := tile_le hB h1 (k := (o + r) / 32) (by omega) (by omega)
  refine sum_bij' (fun q _ => 32 * tileColumn q.1 + q.2 - o) (fun r _ => (firstTile (e B.span) + (o + r) / 32, (o + r) % 32)) ?_ ?_ ?_ ?_ fun _ _ => rfl <;>
    simp only [mem_range, mem_filter, mem_product, Nat.lt_succ_iff, Prod.ext_iff]
  exacts [by omega, fun r m => by have := p r m; omega, fun q m => by have := tile_of hB m.1.1; rw [m.2.1]; omega, fun r m => by have := p r m; omega]
variable (T : Tiled B S W L) (h : Here B a s t e) {o τ : ℕ} (ht : t = o + τ) (ho : 32 * least (e B.span) ≤ o) {x : Dy} {f : ℕ → ℚ}
include T h
theorem at_tile {k j} (hk : Near (e B.span) k) (hj : j < 32) : (Dy.sums [B.span, keyspan B] (triangle B * x)).val L (atKey B e k j) = x.val L (update (atKey B e k j) (keyspan B) k) ∧
    (Dy.sum B.span (inRow B * x)).val L (atKey B e k j) = x.val L (atKey B e k j) := by
  have H := (h.atKey T.ok hk hj).ok; have := h.span T.ok; have tl := tile_le T.ok this.1 hk.2 hk.1; have : k ≤ e B.span := hk.2
  have u : update (atKey B e k j) B.span (e B.span) = atKey B e k j := by rw [show e B.span = atKey B e k j B.span by simp [atKey], update_eq_self]
  simp only [sums_cons, sums_nil, val_sum, val_mul, val_whole, T.val (triangle B), T.val (inRow B)]
  rw [sum_congr rfl fun l m => sum_congr rfl fun l' m' => by rw [val_triangle T.tiles ((H.update (Nat.lt_succ_iff.1 (mem_range.1 m))).update (Nat.lt_succ_iff.1 (mem_range.1 m'))) T.ok],
    sum_congr (f := fun l => ((inRow B).val W _ : ℚ) * _) rfl fun l m => by rw [val_inRow T.tiles (H.update (Nat.lt_succ_iff.1 (mem_range.1 m)))]]
  simp [show atKey B e k j (tile B) = firstTile (e B.span) + k by simp [atKey], tl.1, tl.2.1, ite_and, u, show e B.span < B.spans - 1 + 1 by omega, show k < B.spans - 1 + 1 by have := hk.2; omega]
include ht ho
theorem seen (hx : ∀ k, Near (e B.span) k → ∀ j < 32, x.val L (update (atKey B e k j) (keyspan B) k) = if o ≤ 32 * k + j ∧ 32 * k + j ≤ t then f (32 * k + j - o) else 0) :
    (Dy.sums [tile B, keyspan B, Axis.key] (triangle B * x)).val L e = ∑ r ∈ range (τ + 1), f r := by
  rw [← sum_tiles T.ok h ht ho (G := fun l j => x.val L (update (update (update e (tile B) l) Axis.key j) (keyspan B) (tileColumn l))) fun k m j m' => by
    rw [(tile_le T.ok (h.span T.ok).1 m.2 m.1).2.1]; exact hx k m j m']
  refine total_here h _ rfl fun l m h => ?_
  have := tile_of T.ok (Nat.le_of_lt_succ m)
  refine (total_here h _ (key_count T.ok) fun k _ h => total_here h _ rfl (f := fun j => if k = tileColumn l then if e B.span = tileRow l then
    x.val L (update (update (update e (tile B) l) Axis.key j) (keyspan B) k) else 0 else 0) fun j _ h => ?_).trans (by rw [sum_comm]; simp [show tileColumn l < B.spans by omega])
  rw [List.foldr_nil, val_mul, val_whole, T.val (triangle B), val_triangle T.tiles h.ok T.ok, update_comm (a := keyspan B) (by simp [keyspan, Axis.key])]
  simp [and_comm, ite_and]
theorem in_row (hx : ∀ k, Near (e B.span) k → ∀ j < 32, x.val L (atKey B e k j) = if o ≤ 32 * k + j ∧ 32 * k + j ≤ t then f (32 * k + j - o) else 0) :
    (Dy.sums [tile B, Axis.key] (inRow B * x)).val L e = ∑ r ∈ range (τ + 1), f r :=
  (total_here h _ rfl fun l _ h => total_here h _ rfl fun j _ h => by rw [List.foldr_nil, val_mul, val_whole, T.val (inRow B), val_inRow T.tiles h.ok]; simp).trans
    (sum_tiles T.ok h ht ho (G := fun l j => x.val L (update (update e (tile B) l) Axis.key j)) hx)
end KL.Bf16
