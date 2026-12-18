-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryTilesOk.lean: the values of the maps, and sums over tiles and pieces as sums over keys and chunks. Cf. VCV-io and ArkLib (Copyright (c) 2026 Quang Dao; Copyright (c) 2024-2026 ArkLib Contributors; Apache-2.0) for a part. -/
import KL.EveryTiles
import KL.TenAttend
namespace KL.Every
open Finset Function Spec Ints
open Nemotron
variable {Z : Site} {W : World} {e : Env} {pieces : List Piece} {own : Bool} {q : Piece} {x : Ex} {s k j K : ℕ}
theorem sum_two {y A B : ℕ} (h : y < A * B) (f : ℕ → ℕ → ℤ) : ∑ a ∈ range A, ∑ b ∈ range B, (if y = B * a + b then f a b else 0) = f (y / B) (y % B) := by
  have p : 0 < B := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)
  rw [sum_congr rfl fun a _ => sum_congr rfl fun b m => if_congr (((Nat.div_add_mod y B).symm.congr_left).trans (digit_eq (Nat.mod_lt _ p) (mem_range.1 m))) rfl rfl]
  simp [ite_and, Nat.mod_lt _ p, Nat.div_lt_of_lt_mul (mul_comm A B ▸ h)]
theorem pair_le {N x y : ℕ} (hx : x < N) (hy : y < N) : N * x + y ≤ N * N - 1 := Nat.le_sub_one_of_lt (by nlinarith)
theorem sum_hit {v : Var} {a : Ex} {c} (hc : c ≤ v.top) (h : ∀ k ≤ v.top, a.val W (update e v k) = if k = c then 1 else 0) : (Ex.sum v (a * x)).val W e = x.val W (update e v c) := by
  rw [Ex.val_sum, sum_congr rfl fun k m => by rw [Ex.val_mul, h k (Nat.le_of_lt_succ (mem_range.1 m))]]; simp [Nat.lt_succ_of_le hc]

theorem corner_at (h : k ≤ s) : corner (s * (s + 1) / 2 + k) = (s, k) := by simp only [corner, half_root h, Nat.add_sub_cancel_left]
theorem corner_is (j : ℕ) : (corner j).2 ≤ (corner j).1 ∧ (corner j).1 * ((corner j).1 + 1) / 2 + (corner j).2 = j := by
  obtain ⟨s, k, h, rfl⟩ := half_onto j; rw [corner_at h]; exact ⟨h, rfl⟩
theorem sum_corner (n) (F : ℕ → ℤ) : ∑ j ∈ range (n * (n + 1) / 2), F j = ∑ s ∈ range n, ∑ k ∈ range (s + 1), F (s * (s + 1) / 2 + k) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [half_step, sum_range_add, ih, sum_range_succ (fun s => ∑ k ∈ range (s + 1), F (s * (s + 1) / 2 + k))]
theorem pairs_is (h : 0 < K) : pairs K = (K - 1) * (K - 1 + 1) / 2 := by rw [pairs, Nat.sub_add_cancel h, mul_comm]
theorem pairAt_lt (p : 0 < pairs K) (j) : let c := pairAt K j; 1 < K ∧ c.2 < c.1 ∧ c.1 < K * (j / pairs K + 1) ∧ K * (c.1 / K) ≤ c.2 := by
  have k : 1 < K := by rcases K with _ | _ | _ <;> simp [pairs] at p ⊢
  obtain ⟨a, b⟩ := corner_is (j % pairs K); have := Nat.mod_lt j p; have := pairs_is k.le
  have : (corner (j % pairs K)).1 < K - 1 := by by_contra n; have := half_mono (not_lt.1 n); omega
  simp only [pairAt, Nat.mul_add_div (show 0 < K by omega), Nat.div_eq_of_lt (show (corner (j % pairs K)).1 + 1 < K by omega), mul_add]; omega
theorem pairs_mono (h : s ≤ K) : pairs s ≤ pairs K := Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))
theorem pairAt_skip (p : 0 < pairs K) (h : s ≤ K) (j) : (pairAt K j).1 < s ↔ j < pairs s := by
  have := pairs_mono h
  rcases lt_or_ge j (pairs K) with l | l
  · obtain ⟨a, b⟩ := corner_is j
    simp only [pairAt, Nat.mod_eq_of_lt l, Nat.div_eq_of_lt l, mul_zero, zero_add]
    rcases s with _ | s; · simp [pairs]
    rw [pairs_is s.succ_pos, Nat.succ_sub_one]; have := half_step (corner j).1
    exact ⟨fun x => by have := half_mono (show (corner j).1 + 1 ≤ s by omega); omega, fun x => by by_contra n; have := half_mono (show s ≤ (corner j).1 by omega); omega⟩
  have := Nat.le_mul_of_pos_right K (Nat.div_pos l p); simp only [pairAt]; omega
/-- The pairs of a chunk. -/
theorem sum_pairs (k : 0 < K) {n c} (hc : c / K < n) (f : ℕ → ℤ) : ∑ j ∈ range (n * pairs K), (if (pairAt K j).1 = c then f (pairAt K j).2 else 0) = ∑ j ∈ range (c % K), f (K * (c / K) + j) := by
  have r := Nat.mod_lt c k; have v := Nat.div_add_mod c K
  have at' {a s j} (hs : s ∈ range (K - 1)) (hj : j ∈ range (s + 1)) : pairAt K (pairs K * a + (s * (s + 1) / 2 + j)) = (K * a + (s + 1), K * a + j) := by
    rw [mem_range] at hs hj; have := half_step s; have := half_mono (show s + 1 ≤ _ from hs); have := pairs_is k
    have lt : s * (s + 1) / 2 + j < pairs K := by omega
    simp only [pairAt, Nat.mul_add_mod, Nat.mod_eq_of_lt lt, Nat.mul_add_div (Nat.zero_lt_of_lt lt), Nat.div_eq_of_lt lt, corner_at (Nat.le_of_lt_succ hj), add_zero]
  have P (F : ℕ → ℤ) : ∑ j ∈ range (pairs K), F j = _ := (pairs_is k ▸ sum_corner (K - 1) F :)
  rw [sum_range_mul, sum_congr rfl fun a _ => (P _).trans (sum_congr rfl fun s hs => sum_congr rfl fun j hj => by
    rw [at' hs hj, if_congr (v.symm.congr_right.trans (digit_eq (by have := mem_range.1 hs; omega) r)) rfl rfl])]
  simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_range, hc, if_true]
  rcases e : c % K with _ | s; · simp
  simp only [add_left_inj, sum_ite_eq', mem_range]; exact if_pos (by omega)
theorem cut_from (G : ℕ → ℤ) : ∀ {ends : List ℕ} {a}, (a :: ends).IsChain (· < ·) → let l : List Piece := (a :: ends).zipWith (fun a b => ⟨own, a, b - a, K⟩) ends
    (l.map fun q => ∑ j ∈ range q.count, G (q.first + j)).sum + ∑ j ∈ range a, G j = ∑ j ∈ range (ends.getLastD a), G j ∧ a ≤ ends.getLastD a ∧ ∀ q ∈ l, (q.own = own ∧ q.run = K) ∧ 0 < q.count ∧ q.first + q.count ≤ ends.getLastD a ∧ a ≤ q.first
  | [], _, _ => by simp
  | b :: ends, a, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨x, y, z⟩ := cut_from G h.2
    simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, List.getLastD_cons, List.forall_mem_cons, true_and, and_self] at *
    refine ⟨?_, by omega, by omega, fun q m => by have := z q m; exact ⟨this.1, by omega⟩⟩
    have := sum_range_add G a (b - a)
    rw [show a + (b - a) = b by omega] at this
    rw [← x, this]; ring
theorem sum_parts {P m C c y z : ℕ} (hy : y < P * m) (hc : c < C) : ∑ a ∈ range P, ∑ h ∈ range (C * P), ∑ b ∈ range m,
    (if h = P * c + a then 1 else 0) * ((if y = m * a + b then 1 else 0) * if z = m * h + b then 1 else 0) = if z = P * m * c + y then (1 : ℤ) else 0 := by
  rw [sum_congr rfl fun a ha => sum_eq_single (P * c + a) (fun h _ n => by simp [n]) fun n => absurd (mem_range.2 (by have := mem_range.1 ha; nlinarith)) n]
  simp only [if_true, one_mul, ite_mul, zero_mul]
  rw [Every.sum_two hy fun a b => if z = m * (P * c + a) + b then 1 else 0, mul_add, add_assoc, Nat.div_add_mod, ← mul_assoc, mul_comm m]
namespace Site
theorem cuts_sum {n ends} (h : cuts n ends s) (G : ℕ → ℤ) : ((cutAt own K ends s).map fun q => ∑ j ∈ range q.count, G (q.first + j)).sum + ∑ j ∈ range s, G j = ∑ j ∈ range n, G j ∧
    ∀ q ∈ cutAt own K ends s, (q.own = own ∧ q.run = K) ∧ 0 < q.count ∧ q.first + q.count ≤ n ∧ s ≤ q.first := by
  have h := of_decide_eq_true h
  have e : ends.getLastD s = n := by simpa [List.getLast?_cons] using h.2
  have := cut_from (own := own) (K := K) G h.1; rw [e] at this; exact ⟨this.1, this.2.2⟩
/-- The tile of these spans. -/
def tileOf (Z : Site) (own : Bool) (s k : ℕ) : ℕ := if own then s * (s + 1) / 2 + k else Z.spans * k + s
/-- The number of spans of keys that the span s of queries reads. -/
def seen (Z : Site) (own : Bool) (s : ℕ) : ℕ := if own then s + 1 else Z.spans
theorem spot_le (h : Z.ok) (hj : j ≤ (Z.tile own).top) : (Z.spot own j).1 < Z.spans ∧ (Z.spot own j).2 < Z.seen own (Z.spot own j).1 ∧ (Z.spot own j).2 < Z.spans ∧ Z.tileOf own (Z.spot own j).1 (Z.spot own j).2 = j := by
  have p := h.2.2.2.1
  cases own <;> simp only [spot, seen, tileOf, tile_top, if_true, Bool.false_eq_true, if_false] at hj ⊢
  · have := Nat.mul_pos p p; have d : j / Z.spans < Z.spans := Nat.div_lt_of_lt_mul (by omega)
    exact ⟨Nat.mod_lt _ p, d, d, Nat.div_add_mod ..⟩
  obtain ⟨a, b⟩ := corner_is j
  have := half_step (Z.spans - 1); rw [Nat.sub_add_cancel p] at this
  have : (corner j).1 < Z.spans := by by_contra n; have := half_mono (not_lt.1 n); omega
  omega
theorem spot_tileOf (h : Z.ok) (hs : s < Z.spans) (hk : k < Z.seen own s) : Z.tileOf own s k ≤ (Z.tile own).top ∧ Z.spot own (Z.tileOf own s k) = (s, k) := by
  cases own <;> simp only [spot, seen, tileOf, tile_top, if_true, Bool.false_eq_true, if_false] at hk ⊢
  · exact ⟨Every.pair_le hk hs, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, add_zero]⟩
  have := half_step s; have := half_mono (show s + 1 ≤ _ from hs)
  exact ⟨by omega, corner_at (by omega)⟩
/-- The tiles of a row. -/
theorem sum_row (h : Z.ok) (hs : s < Z.spans) (f : ℕ → ℤ) : ∑ j ∈ range ((Z.tile own).top + 1), (if (Z.spot own j).1 = s then f j else 0) = ∑ k ∈ range (Z.seen own s), f (Z.tileOf own s k) := by
  rw [← sum_filter]
  refine (sum_bij' (fun k _ => Z.tileOf own s k) (fun j _ => (Z.spot own j).2) ?_ ?_ ?_ ?_ ?_).symm <;> simp only [mem_range, mem_filter, Nat.lt_succ_iff]
  · exact fun k hk => ⟨(spot_tileOf h hs hk).1, by rw [(spot_tileOf h hs hk).2]⟩
  · exact fun j hj => hj.2 ▸ (spot_le h hj.1).2.1
  · exact fun k hk => by rw [(spot_tileOf h hs hk).2]
  · exact fun j hj => hj.2 ▸ (spot_le h hj.1).2.2.2
  · simp
/-- The keys of a row's tiles, when later ones count nothing. l is the last key in the chunk. -/
theorem sum_keys (h : Z.ok) (hs : s < Z.spans) {p l} (hp : p < 32) (hl : l = if own then 32 * s + p else 32 * Z.spans - 1) {g : ℕ → ℕ → ℤ} {f : ℕ → ℤ}
    (H : ∀ j ≤ (Z.tile own).top, (Z.spot own j).1 = s → ∀ c < 32, g j c = if 32 * (Z.spot own j).2 + c ≤ l then f (32 * (Z.spot own j).2 + c) else 0) :
    ∑ j ∈ range ((Z.tile own).top + 1), (if (Z.spot own j).1 = s then ∑ c ∈ range 32, g j c else 0) = ∑ r ∈ range (l + 1), f r := by
  rw [sum_row h hs, sum_congr rfl fun k m => have t := spot_tileOf h hs (mem_range.1 m); sum_congr rfl fun c m' => (H _ t.1 (by rw [t.2]) c (mem_range.1 m')).trans (by rw [t.2]),
    ← sum_range_mul (fun r => if r ≤ l then f r else 0), ← sum_filter]
  congr 1; ext r; cases own <;> simp [seen] at hl ⊢ <;> omega
theorem entry_top (h : 0 < q.count) : q.entry.top + 1 = q.count := Nat.sub_add_cancel h
theorem ok.sizes (h : Z.ok) : Z.B.spans = Z.spans * Z.chunks ∧ 0 < Z.chunks ∧ Z.row.top + 1 = Z.spans ∧ Z.column.top + 1 = Z.spans ∧ Z.B.span.top + 1 = Z.B.spans := by
  obtain ⟨-, -, -, a, -, b, c, -⟩ := h
  have := (Nat.mul_div_cancel' b).symm
  exact ⟨this, Nat.pos_of_ne_zero fun z => by rw [chunks] at z; rw [z] at this; omega, Nat.sub_add_cancel a, Nat.sub_add_cancel a, by simp; omega⟩
/-- **The native check of a layer's ends.** -/
theorem cover (h : Z.ok) (one : Z.first = false) (d : K ∣ Z.chunks) (le : Z.skip ≤ K) {a b} (ha : cuts Z.chunks a Z.skip) (hb : cuts (Z.chunks / K * pairs K) b (pairs Z.skip)) :
    Z.Cover K (cutAt true K a Z.skip ++ cutAt false K b (pairs Z.skip)) := by
  have A := cuts_sum (own := true) (K := K) ha; have B := cuts_sum (own := false) (K := K) hb
  have k0 : 0 < K := Nat.pos_of_dvd_of_pos d h.sizes.2.1
  have stop : Z.stop = Z.chunks := by simp [stop, one]
  have E (q) (m : q ∈ cutAt true K a Z.skip ++ cutAt false K b (pairs Z.skip)) : 0 < q.count ∧ (q.run = K ∧ (q.own ∨ 1 < K)) ∧ ∀ u < q.count, let c := q.chunks u
      (c.1 < Z.chunks ∧ (if q.own then c.2 = c.1 else c.2 < c.1) ∧ K * (c.1 / K) ≤ c.2) ∧ Z.skip ≤ c.1 := by
    rcases List.mem_append.1 m with m | m
    · obtain ⟨x, y, z⟩ := (A 0).2 q m; exact ⟨y, ⟨x.2, .inl x.1⟩, fun u hu => by simpa [Piece.chunks, x.1] using ⟨⟨by omega, Nat.mul_div_le ..⟩, by omega⟩⟩
    obtain ⟨x, y, z, w⟩ := (B 0).2 q m
    have p : 0 < pairs K := Nat.pos_of_mul_pos_left (show 0 < Z.chunks / K * _ by omega)
    refine ⟨y, ⟨x.2, .inr (pairAt_lt p 0).1⟩, fun u hu => ?_⟩
    obtain ⟨-, a, b, c⟩ := pairAt_lt p (q.first + u)
    have := Nat.mul_le_mul_left K (Nat.div_lt_of_lt_mul (show q.first + u < pairs K * (Z.chunks / K) by rw [mul_comm]; omega))
    rw [Nat.mul_div_cancel' d] at this
    simpa [Piece.chunks, x] using ⟨⟨b.trans_le this, a, c⟩, not_lt.1 fun l => by have := (pairAt_skip p le _).1 l; omega⟩
  have S (c) (hc : c < Z.chunks) (f : ℕ → ℤ) : ((cutAt true K a Z.skip ++ cutAt false K b (pairs Z.skip)).map fun q => ∑ u ∈ range q.count, if (q.chunks u).1 = c then f (q.chunks u).2 else 0).sum =
      if Z.skip ≤ c ∧ c < Z.stop then ∑ j ∈ range (c % K + 1), f (K * (c / K) + j) else 0 := by
    split; swap
    · exact List.sum_eq_zero (List.forall_mem_map.2 fun q m => sum_eq_zero fun u m' => if_neg (by have := ((E q m).2.2 u (mem_range.1 m')).2; omega))
    have x := (A fun j => if j = c then f j else 0).1; have y := (B fun j => if (pairAt K j).1 = c then f (pairAt K j).2 else 0).1
    rw [sum_eq_zero (s := range Z.skip) fun j m => if_neg (by have := mem_range.1 m; omega), add_zero] at x
    rw [sum_eq_zero (s := range (pairs Z.skip)) fun j m => if_neg (by have l := mem_range.1 m; have := (pairAt_skip (l.trans_le (pairs_mono le)).pos le _).2 l; omega), add_zero] at y
    rw [List.map_append, List.sum_append, List.map_congr_left (l := cutAt true K a _) (g := fun q => ∑ u ∈ range q.count, (fun j => if j = c then f j else 0) (q.first + u)) fun q m => by simp only [Piece.chunks, ((A 0).2 q m).1, if_true],
      List.map_congr_left (l := cutAt false K b _) (g := fun q => ∑ u ∈ range q.count, (fun j => if (pairAt K j).1 = c then f (pairAt K j).2 else 0) (q.first + u)) fun q m => by simp [Piece.chunks, ((B 0).2 q m).1],
      x, y, sum_pairs k0 (Nat.div_lt_div_of_lt_of_dvd d hc), sum_ite_eq', if_pos (mem_range.2 hc), sum_range_succ, Nat.div_add_mod, add_comm]
  refine ⟨h, fun q m => (E q m).imp_right (.imp_right fun z u hu => (z u hu).1), fun c hc j hj v w => ?_, S, d, fun q m u hu => stop ▸ ⟨((E q m).2.2 u hu).2, ((E q m).2.2 u hu).1.1⟩⟩
  by_contra! n
  have := S c hc fun k => if k = j then 1 else 0
  rw [List.sum_eq_zero (List.forall_mem_map.2 fun q m => sum_eq_zero fun u m' => ?_), if_pos w, sum_eq_single (j - K * (c / K)) (fun _ _ _ => if_neg (by omega)) fun z => absurd (mem_range.2 (by have := Nat.div_add_mod c K; omega)) z, if_pos (by omega)] at this
  · cases this
  obtain ⟨k, x, rfl⟩ := List.getElem_of_mem m
  split_ifs with y z <;> first | rfl | exact absurd (Prod.ext y z) (n (_, k) (by simp [List.mem_zipIdx_iff_getElem?]) u (mem_range.1 m'))
theorem cover_lead (h : Z.lead.ok) : Z.lead.Cover 1 [Piece.lead] := by
  have := h.sizes.2.1
  refine ⟨h, by simpa [Piece.lead, Piece.chunks], fun c _ j _ _ w => ⟨(.lead, 0), .head _, 0, one_pos, ?_⟩, fun c _ f => ?_, one_dvd _, by simp [Piece.lead, Piece.chunks, lead, stop]⟩
  · simp only [stop, lead, if_true] at w; exact Prod.ext (by show 0 = c; omega) (by show 0 = j; omega)
  · cases c <;> simp [Piece.lead, Piece.chunks, lead, stop]
theorem val_map (hW : Based (Z.data pieces) W) {u : Map} (m : u ∈ Z.maps pieces) {r c} (hr : r ≤ u.rows - 1) (hc : c ≤ u.columns - 1) : W u.name [r, c] = if c = u.target r then 1 else 0 :=
  hW.data _ (List.mem_append_right _ (List.mem_map_of_mem m)) _ (.cons hr (.cons hc .nil))
theorem piece_mem (m : q ∈ pieces) (z : ¬(q.count * Z.parts = 1 ∨ Z.first ∧ q.count = 1)) {u} (h : u ∈ [Z.toParts q "far/row" (q.chunks · |>.1), Z.toParts q "far/column" (q.chunks · |>.2)]) : u ∈ Z.maps pieces :=
  .tail _ (.tail _ (List.mem_flatMap.2 ⟨q, m, by rwa [if_neg z]⟩))
theorem val_placed (h : Z.ok) (hq : 0 < q.count) (he : Ok e) {key c} {a b : Var} (M : ¬(q.count * Z.parts = 1 ∨ Z.first ∧ q.count = 1) → let u := Z.toParts q key c; ∀ {r k}, r ≤ u.rows - 1 → k ≤ u.columns - 1 → W u.name [r, k] = if k = u.target r then 1 else 0)
    (hc : c (e q.entry) < Z.chunks) (n : (a.name < 84 ∨ 87 < a.name) ∧ b.name < 84) (t : a.top = Z.spans - 1) : (Z.placed q key c a b).val W e = if e b = Z.spans * c (e q.entry) + e a then 1 else 0 := by
  by_cases one : Z.first ∧ q.count = 1
  · have : e q.entry ≤ q.count - 1 := he _
    rw [placed, if_pos one, show e q.entry = 0 by omega]; simp [KL.shift, Aff.val, var]
  have p : 0 < Z.parts := by unfold parts; split; exacts [lt_max_of_lt_left one_pos, h.2.2.2.1]
  have d := Nat.mul_div_cancel' h.2.2.2.2.2.2.2.2.1; have s := h.2.2.2.1; have u : e q.entry < q.count := Nat.lt_of_le_sub_one hq (he _)
  have m : 0 < Z.spans / Z.parts := Nat.pos_of_mul_pos_left (d ▸ s)
  have y : e a < Z.spans := Nat.lt_of_le_sub_one s (t ▸ he a)
  have z := Nat.mul_pos h.sizes.2.1 p; have w : Z.cards * (Z.chunks * Z.parts / Z.cards) = Z.chunks * Z.parts := Nat.mul_div_cancel' (by unfold cards; split; exacts [And.right ‹_›, one_dvd _])
  have t1 := Nat.sub_add_cancel p; have t2 := Nat.sub_add_cancel m; have t3 := Nat.sub_add_cancel (Nat.pos_of_mul_pos_right (w ▸ z)); have t4 := Nat.sub_add_cancel (Nat.pos_of_mul_pos_left (w ▸ z))
  rw [← d] at y; conv_rhs => rw [← d]
  rw [← sum_parts y hc, ← w]
  simp only [placed, if_neg one, Ex.sums_cons, Ex.sums_nil, Ex.val_sum, part_top, home_top, high_top, inPart_top, t1, t2, t3, t4, sum_range_mul]
  refine sum_congr rfl fun i hi => sum_congr rfl fun g hg => sum_congr rfl fun k hk => sum_congr rfl fun l _ => ?_
  rw [mem_range] at hi hg hk
  have o (v : Var) (h : v.name < 84 ∨ 87 < v.name) : update (update (update (update e Z.part i) Z.home g) Z.high k) Z.inPart l v = e v := by rw [update_other, update_other, update_other, update_other] <;> simp <;> omega
  rw [Ex.val_mul, Ex.val_mul]; congr 1; swap; · simp [o a n.1, o b (.inl n.2), t2, t4, mul_add, add_assoc, mul_assoc, mul_left_comm]
  split
  · rename_i z; have := Nat.eq_one_of_mul_eq_one_right z; have x := Nat.eq_one_of_mul_eq_one_left z
    rw [show e q.entry = 0 by omega, show i = 0 by omega]; simp [t4]; simp [x]
  · have := M (not_or.2 ⟨‹_›, one⟩) (r := Z.parts * e q.entry + i) (k := Z.chunks * Z.parts / Z.cards * g + k) (Nat.le_sub_one_of_lt (by simp only [toParts]; nlinarith)) (Nat.le_sub_one_of_lt (by simp only [toParts]; nlinarith))
    simpa [mapAt, toParts, t1, t4, Nat.mul_add_div p, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi] using this
theorem Cover.at_le (C : Z.Cover K pieces) (m : q ∈ pieces) (he : Ok e) (hs : s ≤ Z.spans - 1) : Z.spans * (q.chunks (e q.entry)).1 + s ≤ Z.B.spans - 1 ∧ Z.spans * (q.chunks (e q.entry)).2 + s ≤ Z.B.spans - 1 := by
  obtain ⟨a, -, b⟩ := C.entry q m; have b := b _ (Nat.lt_of_le_sub_one a (he q.entry)); have := C.ok.2.2.2.1
  have k {c} (h : c < Z.chunks) : Z.spans * c + s ≤ Z.B.spans - 1 := by have := Nat.mul_le_mul_left Z.spans h; rw [Nat.mul_succ, ← C.ok.sizes.1] at this; omega
  exact ⟨k b.1, k (by have := b.2.1; split at this <;> omega)⟩
theorem reads_of (h : Z.ok) (hq : 0 < q.count ∧ ∀ u < q.count, (q.chunks u).1 < Z.chunks ∧ (q.chunks u).2 < Z.chunks) (hW : Based (Z.data pieces) W) (m : q ∈ pieces) : Z.Reads W q := by
  have p := h.2.2.2.1; have t : Z.spans - 1 + 1 = Z.spans := Nat.sub_add_cancel p
  have row e (he : Ok e) : (mapAt Z.first.toNat "near/row" [Z.tile true] [Z.row]).val W e = if (corner (e (Z.tile true))).1 = e Z.row then 1 else 0 := by
    simpa [mapAt, eq_comm] using val_map hW (.head _) (r := e (Z.tile true)) (he _) (he Z.row)
  have both e (he : Ok e) : (Z.both q.own).val W e = if Z.spot q.own (e (Z.tile q.own)) = (e Z.row, e Z.column) then 1 else 0 := by
    have a : e Z.row < Z.spans := Nat.lt_of_le_sub_one p (he _)
    cases q.own <;> simp only [Site.both, spot, if_true, Bool.false_eq_true, if_false]
    · simp only [Ex.val_tie, Prod.mk.injEq]
      refine if_congr ?_ rfl rfl
      simpa [t, and_comm] using ((Nat.div_add_mod (e (Z.tile false)) Z.spans).symm.congr_left).trans (digit_eq (Nat.mod_lt _ p) a)
    have := val_map hW (.tail _ (.head _)) (r := e (Z.tile true)) (he _) (he Z.column)
    rw [Ex.val_mul, row e he]; simp [mapAt, this, Prod.ext_iff, ite_and, eq_comm]; split_ifs <;> rfl
  refine ⟨both, fun e he => ?_, fun e he => ?_, fun e he => val_placed h hq.1 he (fun z => val_map hW (piece_mem m z (.head _))) (hq.2 _ (Nat.lt_of_le_sub_one hq.1 (he q.entry))).1 (by simp) rfl,
    fun e he => val_placed h hq.1 he (fun z => val_map hW (piece_mem m z (.tail _ (.head _)))) (hq.2 _ (Nat.lt_of_le_sub_one hq.1 (he q.entry))).2 (by simp [Axis.keyspan]) rfl, fun f hf e he one => ?_⟩
  · have b := (spot_le h (he (Z.tile q.own))).2.2.1
    unfold inRow; split; · rename_i o; rw [o, row e he]; rfl
    rw [Ex.val_sum, sum_congr rfl fun k m => both _ (he.update (Nat.lt_succ_iff.1 (mem_range.1 m)))]
    simp [Prod.ext_iff, ite_and, t, b]
  · rw [later, Ex.val_mul, show (Ex.leaf _ (each [Z.tile true])).val W e = if (corner (e (Z.tile true))).1 = (corner (e (Z.tile true))).2 then 1 else 0 by simpa using hW.data _ (.head _) _ (Ok.tops he [Z.tile true]), hW.datum he (vs := [pos, Axis.key]) (.tail _ (.head _))]
    simp [ite_and]; split_ifs <;> rfl
  · have := hW.data (⟨.data, q.run.pair f, "coarser"⟩, _, _) (List.mem_append_left _ (List.mem_append_right _ (by rw [one]; exact List.mem_flatMap.2 ⟨_, List.mem_dedup.2 (List.mem_map_of_mem m), List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hf))⟩))) _ (Ok.tops he [Z.B.span, pos])
    exact (show (Z.coarser q.run f).val W e = W _ [e Z.B.span, e pos] by simp [coarser]).trans this
theorem reads (C : Z.Cover K pieces) (hW : Based (Z.data pieces) W) (m : q ∈ pieces) : Z.Reads W q := reads_of C.ok ⟨(C.entry q m).1, fun u hu => by have := (C.entry q m).2.2 u hu; dsimp only at this; split at this <;> omega⟩ hW m
/-- A tensor on the request's spans, read at an entry's row, and at its column. -/
theorem Reads.toRows (R : Z.Reads W q) (C : Z.Cover K pieces) (m : q ∈ pieces) (he : Ok e) : (Ex.sum Z.B.span (Z.rows q * x)).val W e = x.val W (update e Z.B.span (Z.spans * (q.chunks (e q.entry)).1 + e Z.row)) := Every.sum_hit (C.at_le m he (he Z.row)).1 fun k hk => by simpa using R.rows _ (he.update hk)
theorem Reads.toColumns (R : Z.Reads W q) (C : Z.Cover K pieces) (m : q ∈ pieces) (he : Ok e) :
    (Ex.sum (Axis.keyspan Z.B) (Z.columns q * x)).val W e = x.val W (update e (Axis.keyspan Z.B) (Z.spans * (q.chunks (e q.entry)).2 + e Z.column)) := Every.sum_hit (C.at_le m he (he Z.column)).2 fun k hk => by simpa [Axis.keyspan] using R.columns _ (he.update hk)
/-- A row's entries in a piece. -/
theorem Reads.fromRows (R : Z.Reads W q) (C : Z.Cover K pieces) (m : q ∈ pieces) (he : Ok e) : ((Z.rows q * x).sums [q.entry, Z.row]).val W e =
    ∑ u ∈ range q.count, if (q.chunks u).1 = e Z.B.span / Z.spans then x.val W (update (update e q.entry u) Z.row (e Z.B.span % Z.spans)) else 0 := by
  have p := C.ok.2.2.2.1; have r := Nat.mod_lt (e Z.B.span) p
  simp only [Ex.sums_cons, Ex.sums_nil, Ex.val_sum (v := q.entry), entry_top (C.entry q m).1]
  refine sum_congr rfl fun u hu => ?_
  have o := he.update (v := q.entry) (Nat.le_sub_one_of_lt (mem_range.1 hu))
  rw [Ex.val_sum, sum_congr rfl (g := fun k => if (q.chunks u).1 = e Z.B.span / Z.spans then if e Z.B.span % Z.spans = k then x.val W (update (update e q.entry u) Z.row k) else 0 else 0) fun k hk => by
    have hk := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have := ((Nat.div_add_mod (e Z.B.span) Z.spans).symm.congr_left).trans (digit_eq (c := (q.chunks u).1) r (Nat.lt_of_le_sub_one p hk))
    rw [Ex.val_mul, R.rows _ (o.update hk)]; simp [this, ite_and, eq_comm]]
  simp [Nat.sub_add_cancel p, r]
/-- All names are data. -/
theorem names_data : ∀ y ∈ [Z.both own, Z.inRow own, Z.later, Z.rows q, Z.columns q, Z.coarser k j], ∀ n ∈ y.names, n.kind = .data := by
  have this (key c a b) : ∀ n ∈ (Z.placed q key c a b).names, n.kind = .data := by unfold placed; split_ifs <;> simp [Ex.names, mapAt]
  cases own <;> simp [Site.both, inRow, later, rows, columns, coarser, Ex.names, mapAt, datum, or_imp, forall_and] <;> exact ⟨this _ _ _ _, this _ _ _ _⟩
end Site
end KL.Every
