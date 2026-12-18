-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecTiles.lean: the triangle of tiles of queries and keys. -/
import KL.NemBase
import KL.SpecLayout
namespace KL.Spec
open Finset Function Nemotron Axis

section
variable [Reach]
/-- The tile of (span, k) is firstTile span + k, for k from least span on. -/
def firstTile (span : ℕ) : ℕ := if span < Reach.spans then span * (span + 1) / 2 else if span < 48 then 468 + (span - 24) * (span - 23) / 2 else 624 + (span - 32) * (span - 31) / 2
variable [Fold]
def tileRow (tile : ℕ) : ℕ := cond Fold.on (Fold.row tile) <| cond Reach.long (((8 * tile + 1).sqrt - 1) / 2) ((List.range 64).countP fun s => firstTile (s + 1) + least (s + 1) ≤ tile)
def tileColumn (tile : ℕ) : ℕ := cond Fold.on (Fold.column tile) (tile - firstTile (tileRow tile))
def tileAt (span k : ℕ) : ℕ := cond Fold.on (Fold.place span k) (firstTile span + k)
def datum (key : String) (vs : List Var) : Ex := .leaf ⟨.data, 0, key⟩ (each vs)
/-- Of a long function it is a map from tiles, which can be given as a list. -/
def triangle (B : Batch) : Ex := .leaf ⟨.data, 0, "triangle"⟩ (if Reach.long then [.on [tile B], .on [B.span, keyspan B]] else each [tile B, B.span, keyspan B])
def inRow (B : Batch) : Ex := datum "tile_row" [tile B, B.span]
/-- Tiles whose keys belong to another request. -/
def foreign (B : Batch) : Ex := (triangle B * .sum B.listed (B.reads "layout/first" B.span B.listed * datum "below" [B.listed, keyspan B])).sums [B.span, keyspan B]
def ahead (t : Var) : Ex := let own := datum "diagonal" [t] * datum "upper" [pos, key]; if Fold.on then own + datum "spare" [t] else own
def spares (t : Var) : Data := if Fold.on then [(⟨.data, 0, "spare"⟩, tops [t], fun l => if Fold.row (l.getD 0 0) < Fold.column (l.getD 0 0) then 1 else 0)] else []
def later (B : Batch) : Ex := if B.packed then ahead (tile B) + foreign B else ahead (tile B)
/-- A tensor on spans, read at the span's place in its request. -/
def byPosition (B : Batch) (v : Var) (f : Var → Ex) : Ex := if B.packed then .sum v (B.reads "layout/depth" B.span v * f v) else f B.span
def starts (B : Batch) : Ex := .sum B.listed (B.reads "layout/first" B.span B.listed * .tie (var B.span) (var B.listed))
def tileData (B : Batch) : Data := [
  if Reach.long then (⟨.data, 0, "triangle"⟩, [(tile B).top, B.spans * B.spans - 1], fun l => if l.getD 1 0 = B.spans * tileRow (l.headD 0) + tileColumn (l.headD 0) then 1 else 0) else
  (⟨.data, 0, "triangle"⟩, tops [tile B, B.span, keyspan B], fun l => if l.getD 1 0 = tileRow (l.getD 0 0) ∧ l.getD 2 0 = tileColumn (l.getD 0 0) then 1 else 0),
  (⟨.data, 0, "tile_row"⟩, tops [tile B, B.span], fun l => if l.getD 1 0 = tileRow (l.getD 0 0) then 1 else 0),
  (⟨.data, 0, "diagonal"⟩, tops [tile B], fun l => if tileRow (l.getD 0 0) = tileColumn (l.getD 0 0) then 1 else 0),
  (⟨.data, 0, "upper"⟩, tops [pos, key], fun l => if l.getD 0 0 < l.getD 1 0 then 1 else 0)] ++ spares (tile B) ++
  if B.packed then [(⟨.data, 0, "below"⟩, tops [B.listed, keyspan B], fun l => if l.getD 1 0 < l.getD 0 0 then 1 else 0)] else []
def tiled (B : Batch) (fs : List Var) : List Ix := each (B.card :: B.slot :: tile B :: pos :: fs ++ [key])
end
@[simp] theorem ahead_off (t) : ahead t = datum "diagonal" [t] * datum "upper" [pos, key] := rfl
@[simp] theorem spares_off (t) : spares t = [] := rfl
@[simp] theorem tileAt_off [Reach] (s k) : tileAt s k = firstTile s + k := rfl
@[simp] theorem vals_ite {e c} [Decidable c] (a b : List Ix) : vals e (if c then a else b) = if c then vals e a else vals e b := apply_ite ..

variable {B : Batch} {D : Data} {W : World} {e : Env}
theorem Based.mono {D' : Data} (h : Based D W) (s : D' ⊆ D) : Based D' W := ⟨h.small, fun q m => h.data q (s m)⟩
theorem Ok.tops (he : Ok e) (vs : List Var) : List.Forall₂ (· ≤ ·) (vs.map e) (tops vs) := by
  induction vs with
  | nil => exact .nil
  | cons v vs ih => exact .cons (he v) ih
theorem Based.datum (h : Based D W) (he : Ok e) {key vs f} (m : (⟨.data, 0, key⟩, tops vs, f) ∈ D) : (datum key vs).val W e = f (vs.map e) := by
  simpa [Spec.datum] using h.data _ m _ (Ok.tops he vs)
theorem val_inRow [Reach] [Fold] (h : Based (tileData B) W) (he : Ok e) : (inRow B).val W e = if e B.span = tileRow (e (tile B)) then 1 else 0 := h.datum he (.tail _ (.head _))
/-- Requests don't share slots. -/
abbrev Flat (B : Batch) := Fact (B.packed = false)
set_option synthInstance.maxSize 1000 in
theorem tile_at : ∀ s < 64, ∀ k ≤ s, least s ≤ k → tileRow (firstTile s + k) = s ∧ tileColumn (firstTile s + k) = k ∧ ∀ n ≤ 64, s < n → firstTile s + k < firstTile n + least n := by decide +kernel
theorem tile_is : ∀ j < 1184, j = firstTile (tileRow j) + tileColumn j ∧ tileColumn j ≤ tileRow j ∧ least (tileRow j) ≤ tileColumn j := by decide +kernel
theorem spans_le (hB : B.wide) : B.spans ≤ 64 := by have := hB.2.2.2.2; omega
theorem tile_count (hB : B.wide) : (tile B).top + 1 = firstTile B.spans + least B.spans ∧ (tile B).top < 1184 ∧ (keyspan B).top + 1 = B.spans := by
  obtain ⟨-, -, -, h, h'⟩ := hB
  have h' : B.spans ≤ 32 ∨ B.spans = 48 ∨ B.spans = 64 := h'.imp_right (·.2)
  simp only [tile_top, Fold.off_on, cond_false, keyspan_top, firstTile, least, Reach.short_spans]
  generalize B.spans = n at *
  rcases h' with h' | rfl | rfl <;> (try interval_cases n) <;> simp
theorem half_step (n : ℕ) : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring, Nat.add_mul_div_left _ _ two_pos]
theorem half_mono {s k : ℕ} (h : s ≤ k) : s * (s + 1) / 2 ≤ k * (k + 1) / 2 := Nat.div_le_div_right (Nat.mul_le_mul h (Nat.succ_le_succ h))
theorem half_root {s k : ℕ} (hk : k ≤ s) : ((8 * (s * (s + 1) / 2 + k) + 1).sqrt - 1) / 2 = s := by
  have := Nat.mul_div_cancel' (Nat.even_mul_succ_self s).two_dvd
  generalize s * (s + 1) / 2 = x at *
  have a : 2 * s + 1 ≤ (8 * (x + k) + 1).sqrt := Nat.le_sqrt.2 (by nlinarith)
  have c : (8 * (x + k) + 1).sqrt < 2 * s + 3 := Nat.sqrt_lt.2 (by nlinarith)
  omega
theorem half_onto (j : ℕ) : ∃ s k, k ≤ s ∧ j = s * (s + 1) / 2 + k := by
  induction j with
  | zero => exact ⟨0, 0, le_rfl, rfl⟩
  | succ j ih =>
    obtain ⟨s, k, h, rfl⟩ := ih
    rcases h.lt_or_eq with h | rfl
    exacts [⟨s, k + 1, h, rfl⟩, ⟨k + 1, 0, Nat.zero_le _, by rw [half_step]; omega⟩]
section
variable [R : Reach]
theorem key_count (hB : B.tiled) : (keyspan B).top + 1 = B.spans := by have := hB.sizes.1; simp; omega
theorem tile_le (hB : B.tiled) {s k} (hs : s < B.spans) (hk : k ≤ s) (hl : least s ≤ k) : tileRow (firstTile s + k) = s ∧ tileColumn (firstTile s + k) = k ∧ firstTile s + k ≤ (tile B).top := by
  have z := hB.sizes
  obtain ⟨_ | _⟩ := R
  · have := spans_le hB; have c := tile_count hB; have p := tile_at s (by omega) k hk hl
    exact ⟨p.1, p.2.1, Nat.le_of_lt_succ ((p.2.2 _ (spans_le hB) hs).trans_eq c.1.symm)⟩
  have a := half_step s; have b := half_mono (show s + 1 ≤ _ from hs); have c := half_root hk
  simp only [tileColumn, tileRow, firstTile, tile_top, Fold.off_on, cond_false, Reach.spans, Reach.long, cond_true] at *
  rw [if_pos (by omega), if_pos (by omega), c, if_pos (by omega)]; omega
theorem tile_of (hB : B.tiled) {j} (h : j ≤ (tile B).top) : tileRow j < B.spans ∧ j = firstTile (tileRow j) + tileColumn j ∧ tileColumn j ≤ tileRow j ∧ least (tileRow j) ≤ tileColumn j := by
  have z := hB.sizes
  obtain ⟨_ | _⟩ := R
  · have c := tile_count hB
    have p := tile_is j (h.trans_lt c.2.1)
    refine ⟨not_le.1 fun n => ((Nat.lt_succ_of_le h).trans_eq c.1).not_ge (((show ∀ r ≤ 64, ∀ n ≤ r, firstTile n + least n ≤ firstTile r + least r by decide +kernel) _ List.countP_le_length _ n).trans ?_), p⟩
    exact (Nat.add_le_add_left p.2.2 _).trans_eq p.1.symm
  obtain ⟨s, k, hk, rfl⟩ := half_onto j
  have c := half_root hk; have a := half_step (B.spans - 1)
  simp only [tileColumn, tileRow, firstTile, least, tile_top, Fold.off_on, cond_false, Reach.spans, Reach.long, cond_true, c] at *
  rw [if_pos (by omega)] at h; rw [Nat.sub_add_cancel z.1] at a
  have : s < B.spans := by by_contra n; have := half_mono (not_lt.1 n); omega
  rw [if_pos (by omega), if_pos (by omega)]; omega
variable [F : Fold] [Z : Folds B]
theorem most_lt {s k} (hs : s < B.spans) (hk : k ≤ Fold.most s) : k < B.spans := by
  obtain ⟨_ | _, n⟩ := F; exacts [hk.trans_lt hs, (Z.out rfl).1 ▸ (@Fold.placed ⟨_, n⟩ _ _ ((Z.out rfl).1 ▸ hs) hk).2.2.2]
theorem tile_to (hB : B.tiled) {s k} (hs : s < B.spans) (hk : k ≤ Fold.most s) (hl : least s ≤ k) : tileRow (tileAt s k) = s ∧ tileColumn (tileAt s k) = k ∧ tileAt s k ≤ (tile B).top := by
  obtain ⟨_ | _, n⟩ := F; · exact tile_le hB hs hk hl
  have z := (Z.out rfl).1; have := @Fold.placed ⟨true, n⟩ _ _ (z ▸ hs) hk
  exact ⟨this.1, this.2.1, Nat.le_sub_one_of_lt (z ▸ this.2.2.1)⟩
theorem tile_from (hB : B.tiled) {j} (h : j ≤ (tile B).top) : tileRow j < B.spans ∧ j = tileAt (tileRow j) (tileColumn j) ∧ tileColumn j ≤ Fold.most (tileRow j) ∧ least (tileRow j) ≤ tileColumn j ∧ tileColumn j < B.spans := by
  suffices k : _ ∧ _ ∧ _ ∧ _ from ⟨k.1, k.2.1, k.2.2.1, k.2.2.2, most_lt k.1 k.2.2.1⟩
  obtain ⟨_ | _, n⟩ := F; · exact tile_of hB h
  have z := Z.out rfl; have := @Fold.found ⟨true, n⟩ j (z.1 ▸ Nat.lt_of_le_sub_one (Nat.mul_pos hB.sizes.1 n.succ_pos) h)
  exact ⟨z.1 ▸ this.1, this.2.1, this.2.2, (if_pos ((z.1 ▸ this.1 :).trans_le z.2)).trans_le (Nat.zero_le _)⟩
theorem val_own (hB : B.tiled) (h : Based (tileData B) W) (he : Ok e) :
    (ahead (tile B)).val W e = if tileRow (e (tile B)) = tileColumn (e (tile B)) ∧ e pos < e key ∨ tileRow (e (tile B)) < tileColumn (e (tile B)) then 1 else 0 := by
  have t := (tile_from hB (he (tile B))).2.2.1
  have a : (datum "diagonal" [tile B] * datum "upper" [pos, key]).val W e = if tileRow (e (tile B)) = tileColumn (e (tile B)) ∧ e pos < e key then 1 else 0 := by
    rw [Ex.val_mul, h.datum he (.tail _ (.tail _ (.head _))), h.datum he (.tail _ (.tail _ (.tail _ (.head _))))]
    simp [ite_and]; split_ifs <;> rfl
  obtain ⟨_ | _, n⟩ := F
  · exact a.trans (if_congr (or_iff_left (not_lt.2 t)).symm rfl rfl)
  refine (congrArg₂ (· + ·) a (h.datum he (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).trans ?_
  simp only [List.map, List.getD_cons_zero, tileRow, tileColumn, cond_true]; omega
theorem val_triangle (h : Based (tileData B) W) (he : Ok e) (hB : B.tiled := by assumption) :
    (triangle B).val W e = if e B.span = tileRow (e (tile B)) ∧ e (keyspan B) = tileColumn (e (tile B)) then 1 else 0 := by
  have t := tile_from hB (he _); have p := hB.sizes.1
  obtain ⟨_ | _⟩ := R; · exact h.datum he (.head _)
  have s : e B.span < B.spans := Nat.lt_of_le_sub_one p (he _); have k : e (keyspan B) < B.spans := Nat.lt_of_le_sub_one p (he _)
  have := h.data _ (.head _) [_, B.spans * e B.span + e (keyspan B)] (.cons (he _) (.cons (Nat.le_sub_one_of_lt (by nlinarith)) .nil))
  have q {x y x' y'} (h : y < B.spans) (h' : y' < B.spans) : B.spans * x + y = B.spans * x' + y' ↔ x = x' ∧ y = y' :=
    ⟨fun q => by have a := congrArg (· / B.spans) q; have c := congrArg (· % B.spans) q; simp only [Nat.mul_add_div p, Nat.div_eq_of_lt h, Nat.div_eq_of_lt h', Nat.mul_add_mod, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at a c; exact ⟨a, c⟩,
      by rintro ⟨rfl, rfl⟩; rfl⟩
  simp only [Reach.long, if_true, List.getD_cons_succ, List.getD_cons_zero, List.headD_cons, q k t.2.2.2.2] at this
  simpa [triangle, Reach.long, Nat.sub_add_cancel p] using this
/-- The tiles of a row. -/
theorem sum_line (hB : B.tiled) {s : ℕ} (hs : s < B.spans) (f : ℕ → ℤ) :
    ∑ j ∈ range ((tile B).top + 1), (if s = tileRow j then f j else 0) = ∑ k ∈ range (Fold.most s + 1), if least s ≤ k then f (tileAt s k) else 0 := by
  rw [← sum_filter, ← sum_filter]
  refine (sum_bij' (fun k _ => tileAt s k) (fun j _ => tileColumn j) ?_ ?_ ?_ ?_ ?_).symm <;> simp only [mem_range, mem_filter, Nat.lt_succ_iff]
  · exact fun k hk => ⟨(tile_to hB hs hk.1 hk.2).2.2, (tile_to hB hs hk.1 hk.2).1.symm⟩
  · intro j hj; have := tile_from hB hj.1; rw [hj.2]; omega
  · exact fun k hk => (tile_to hB hs hk.1 hk.2).2.1
  · intro j hj; have := tile_from hB hj.1; rw [hj.2]; omega
  · simp
end
/-- The keys that a row sees, when later ones count nothing. -/
theorem sum_keys {s p : ℕ} (hp : p < 32) (g : ℕ → ℕ → ℤ) (f : ℕ → ℤ) (h : ∀ k ≤ s, ∀ j < 32, g k j = if 32 * k + j ≤ 32 * s + p then f (32 * k + j) else 0) :
    ∑ k ∈ range (s + 1), ∑ j ∈ range 32, g k j = ∑ r ∈ range (32 * s + p + 1), f r := by
  rw [sum_congr rfl fun k hk => sum_congr rfl fun j hj => h k (by simpa [Nat.lt_succ_iff] using hk) j (mem_range.1 hj),
    ← sum_range_mul (fun r => if r ≤ 32 * s + p then f r else 0), ← sum_filter]
  congr 1; ext r; simp; omega

variable {L : Starts} {a s t : ℕ}
@[simp] theorem listed_name (n) : (B.listed n).name = n := rfl
@[simp] theorem listed_top (n) : (B.listed n).top = B.spans - 1 := rfl
@[simp] theorem own_name : B.own.name = 36 := rfl
@[simp] theorem own_top : B.own.top = B.longest - 1 := rfl
/-- The world has a layout that the verifier admits. -/
structure Lays (B : Batch) (L : Starts) (W : World) : Prop where
  based : Based (B.layout L) W
  admits : B.admits L
theorem start_le : B.start L a s t ≤ t := by have := Batch.first_le (B := B) (L := L) (a := a) (s := s) (j := t / 32); unfold Batch.start; omega
theorem start_between {r} (h : B.start L a s t ≤ r) (h' : r ≤ t) : B.start L a s r = B.start L a s t :=
  congrArg (32 * ·) (Batch.first_between (j := r / 32) (k := t / 32) (by unfold Batch.start at h; omega) (by omega))
theorem sum_from {o} (h : o ≤ t) (f : ℕ → ℤ) : ∑ r ∈ range (t + 1), (if o ≤ r then f (r - o) else 0) = ∑ r ∈ range (t - o + 1), f r := by
  rw [show t + 1 = o + (t - o + 1) by omega, sum_range_add, sum_eq_zero fun r m => if_neg (by simpa using m)]; simp
theorem keys_from [Reach] {s p o τ : ℕ} (hp : p < 32) (ht : 32 * s + p = t) (hτ : t = o + τ) (hl : 32 * least s ≤ o) (g : ℕ → ℕ → ℤ) (f : ℕ → ℤ)
    (h : ∀ k ≤ s, least s ≤ k → ∀ j < 32, g k j = if o ≤ 32 * k + j ∧ 32 * k + j ≤ t then f (32 * k + j - o) else 0) :
    ∑ k ∈ range (s + 1), (if least s ≤ k then ∑ j ∈ range 32, g k j else 0) = ∑ r ∈ range (τ + 1), f r := by
  rw [sum_congr rfl (g := fun k => ∑ j ∈ range 32, if least s ≤ k then g k j else 0) fun k _ => by split_ifs <;> simp,
    sum_keys hp _ (fun r => if o ≤ r then f (r - o) else 0) fun k m j m' => by
      split_ifs <;> first | omega | rfl | (rw [h k m (by omega) j m']; split_ifs <;> omega), ht, sum_from (by omega), show t - o = τ by omega]
theorem keys_seen [Reach] [Fold] {s p o τ : ℕ} (hp : p < 32) (ht : 32 * s + p = t) (hτ : t = o + τ) (hl : 32 * least s ≤ o) (g : ℕ → ℕ → ℤ) (f : ℕ → ℤ)
    (h : ∀ k ≤ Fold.most s, least s ≤ k → ∀ j < 32, g k j = if o ≤ 32 * k + j ∧ 32 * k + j ≤ t then f (32 * k + j - o) else 0) :
    ∑ k ∈ range (Fold.most s + 1), (if least s ≤ k then ∑ j ∈ range 32, g k j else 0) = ∑ r ∈ range (τ + 1), f r := by
  have m := Fold.le_most s
  rw [← keys_from hp ht hτ hl g f fun k a => h k (by omega)]
  refine (sum_subset (range_subset_range.2 (by omega)) fun k a b => ite_eq_right_iff.2 fun c => sum_eq_zero fun j d => ?_).symm
  rw [mem_range] at a b d; rw [h k (by omega) c j d, if_neg (by omega)]
theorem Batch.admits.reach [Reach] (h : B.admits L) (hB : B.tiled) (ht : t < 32 * B.spans) : 32 * least (t / 32) ≤ B.start L a s t ∧ t - B.start L a s t < 32 * B.longest ∧ B.longest ≤ Reach.spans := by
  have := hB.sizes; have := h a s (t / 32) (by omega)
  simp only [Batch.start, least, Reach.short_spans] at *; split_ifs at * <;> omega
section
variable (hB : B.broad) (hL : Lays B L W) (he : Ok e)
include hB hL he
theorem val_listed (p : B.packed) (x : Ex) : let f := B.first L (e B.card) (e B.slot) (e B.span)
    (Ex.sum B.listed (B.reads "layout/first" B.span B.listed * x)).val W e = x.val W (update e B.listed f) ∧
    ∀ u, u = B.own ∨ u = B.listed → (Ex.sum u (B.reads "layout/depth" B.span u * x)).val W e = x.val W (update e u (e B.span - f)) := by
  have := he B.span; have := Batch.first_le (B := B) (L := L) (a := e B.card) (s := e B.slot) (j := e B.span)
  have := hL.admits (e B.card) (e B.slot) (e B.span) (by have := hB.2.2.2.1; simp at *; omega); have := hB.2.2.2.2
  have v (u : Var) (hu) (k) (m : k ∈ range (u.top + 1)) := Batch.val_reads hB p hL.based (he.update (Nat.lt_succ_iff.1 (mem_range.1 m))) (u := B.span) (v := u) rfl hu
  simp only [Ex.val_sum, Ex.val_mul]
  constructor
  · rw [sum_congr rfl fun k m => by rw [(v _ le_rfl k m).1]]; simp at *; omega
  rintro _ (rfl | rfl); swap
  · rw [sum_congr rfl fun k m => by rw [(v _ le_rfl k m).2]]; simp at *; omega
  · rw [sum_congr rfl fun k m => by rw [(v _ (by have := B.longest_is; simp only [own_top]; omega) k m).2]]; have := B.longest_is; simp [least] at *; split_ifs at * <;> omega
theorem val_byPosition {u} (hu : u = B.own ∨ u = B.listed) {f : Var → Ex} {g : ℕ → ℤ} (h : ∀ v, v = B.span ∨ v = u → ∀ k, (f v).val W (update e v k) = g (32 * k + e pos)) :
    (byPosition B u f).val W e = g (row B e - B.start L (e B.card) (e B.slot) (row B e)) := by
  have : e pos ≤ 31 := he pos
  have := Batch.first_le (B := B) (L := L) (a := e B.card) (s := e B.slot) (j := e B.span)
  rw [Batch.start, show row B e / 32 = e B.span by unfold row; omega, byPosition]
  split_ifs with p
  · rw [(val_listed hB hL he p _).2 u hu, h _ (.inr rfl)]; congr 1; unfold row; omega
  · rw [← update_eq_self B.span e, h _ (.inl rfl), update_eq_self]; simp [Batch.first, p, row]
theorem val_starts (p : B.packed) : (starts B).val W e = if B.start L (e B.card) (e B.slot) (row B e) = 32 * e B.span then 1 else 0 := by
  have : e pos ≤ 31 := he pos
  rw [starts, (val_listed hB hL he p _).1, Batch.start, show row B e / 32 = e B.span by unfold row; omega]; simp [eq_comm]
end
variable [Reach] (hB : B.tiled) (hL : Lays B L W) (he : Ok e)
include hB hL he
variable [Fold] [Folds B] in
theorem val_unseen (h : Based (tileData B) W) : (later B).val W e = if (tileRow (e (tile B)) = tileColumn (e (tile B)) ∧ e pos < e key ∨ tileRow (e (tile B)) < tileColumn (e (tile B))) ∨
    tileColumn (e (tile B)) < B.first L (e B.card) (e B.slot) (tileRow (e (tile B))) then 1 else 0 := by
  have := Batch.first_le (B := B) (L := L) (a := e B.card) (s := e B.slot) (j := tileRow (e (tile B)))
  have := tile_from hB (he (tile B)); have o := val_own hB h he
  rw [later]; by_cases p : B.packed; swap; · simp [p, o, Batch.first]
  have f : (foreign B).val W e = if tileColumn (e (tile B)) < B.first L (e B.card) (e B.slot) (tileRow (e (tile B))) then 1 else 0 := by
    simp only [foreign, Ex.sums_cons, Ex.sums_nil, Ex.val_sum (v := B.span), Ex.val_sum (v := keyspan B), Ex.val_mul]
    rw [sum_congr rfl fun u m => sum_congr rfl fun k m' => by
      have q := (he.update (Nat.lt_succ_iff.1 (mem_range.1 m))).update (Nat.lt_succ_iff.1 (mem_range.1 m'))
      rw [val_triangle h q, (val_listed hB.broad hL q p _).1, h.datum (q.update (v := B.listed) (Batch.first_le.trans (q B.span))) (List.mem_append_right _ (by rw [if_pos p]; exact .head _))]]
    simp [ite_and, -mul_ite, ite_mul, show tileRow (e (tile B)) < B.spans - 1 + 1 by omega, show tileColumn (e (tile B)) < B.spans - 1 + 1 by omega]
  rw [if_pos p, Ex.val_add, f, o]; omega
theorem val_hidden (h : Based (tileData B) W) : (later B).val W e = if tileRow (e (tile B)) = tileColumn (e (tile B)) ∧ e pos < e key ∨
    tileColumn (e (tile B)) < B.first L (e B.card) (e B.slot) (tileRow (e (tile B))) then 1 else 0 :=
  (val_unseen hB hL he h).trans (if_congr (or_congr_left (or_iff_left (tile_of hB (he _)).2.2.1.not_gt)) rfl rfl)
end KL.Spec
