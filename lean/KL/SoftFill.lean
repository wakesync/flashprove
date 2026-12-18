-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SoftFill.lean: the tables of attention can be filled (after IntsFillAttend). -/
import KL.SoftAttend
import KL.IntsFillAttend
namespace KL.Ten
open Finset Function Spec
open Nemotron hiding cell
open Ints hiding gap weighed mix averaged headFields weighed_range attend_le weight
variable {W : World} {e : Env} {B : Batch} {i : ℕ} {l : List ℕ}
/-! Untrusted: the values of a form at -1, and its largest up to the window's end. -/
def gatesOf (p : ℕ → Plane → ℤ) : List Form → ℕ → ℕ → ℕ
  | [], _, g => g
  | f :: fs, n, g => gatesOf p fs (n + 1) (if 2 ≤ f.val (p g) then g ||| 2 ^ n else g)
def topOf (c : Curve) (f : Form) : ℤ := let p := look (2 ^ c.low - 1) 0 1; f.val (p (gatesOf p c.gates 0 0))
def peakOf (c : Curve) (f : Form) : ℤ := let n := c.lowest; let f' := f.edge n max
  (List.range (2 ^ (c.low - n))).foldl (fun m y => let p := look (y * 2 ^ n) 0 0; max m (f'.val (p (gatesOf p c.gates 0 0)))) (topOf c f)
namespace Soft
section
variable (A : Soft) (scale most peak : ℤ) (S U : ℕ → ℤ) (t : ℕ)
def first : ℤ := topOf A.exp A.coarse * topOf A.exp A.fine
def largestPower : ℤ := peakOf A.exp A.coarse * peakOf A.exp A.fine
def least : ℤ := match A.cells with | none => A.first | some c => c.step 0 * c.factor 0
def heaviest : ℤ := match A.cells with | none => A.largestPower | some c => c.most
def windowed : Bool := (let c := peakOf A.exp A.coarse; let f := peakOf A.exp A.fine; let c' := topOf A.exp A.coarse; let f' := topOf A.exp A.fine
    A.exp.scan A.exp.lowest 0 0 [(A.coarse, 0, c), (A.fine, 0, f)] ∧ A.exp.spot (-1) [(A.coarse, c', c'), (A.fine, f', f')] ∧ c * f ≤ most) ∧
  (2 * A.bound - 1) / 2 ^ A.exp.low ≤ 2 ^ A.mask ∧ 2 ^ A.mask < (A.ceiling - A.bound + -1) / 2 ^ A.exp.low ∧ (A.ceiling + A.bound + -1) / 2 ^ A.exp.low ≤ 2 * 2 ^ A.mask
def ranged : Bool := match A.cells with
  | none => A.windowed most
  | some c => (∀ x ∈ c.weights, 0 ≤ x ∧ x ≤ most) ∧ 2 * A.bound < 2 ^ (A.far - 1) ∧ A.ceiling = 2 ^ (A.far - 1) + A.bound + 2 ^ c.cell * c.units.length + 1
def fields (x : ℤ) : List (ℕ × ℤ) := A.cells.elim (A.placed.fields (x + -1) []) (·.fields A.far x)
def signedFields (x : ℤ) : List (ℕ × ℤ) := if A.bits = 0 then [(16, x + 2 ^ 15)] else [(A.half, x % 2 ^ A.half), (1, if x < 0 then 1 else 0)]
variable [Reach] in
/-- No weight exceeds most, and the fields fit. -/
def full : Bool := A.ranged most ∧ 0 ≤ A.bound ∧ 2 * A.bound < 2 ^ A.top ∧ 0 < A.least ∧ A.least ≤ most ∧ most ≤ 2 ^ 32 ∧ 2 * (32 * Reach.spans * most) ≤ 2 ^ A.rest
variable [Reach] in
def reach : ℤ := (scale + A.near * (16 * Reach.spans * most)) * peak / 2 ^ A.shift + 1
variable [Reach] in
def suits : Bool := 0 ≤ scale ∧ 2 * scale + A.near * A.least < 2 ^ A.m * (2 * A.least) ∧ (peak ≤ 2 ^ 15 ∧ A.reach scale most peak < 2 ^ A.half) ∧ A.reach scale most peak < 2 ^ 15
/-- What the scores lay for the key r with the score x, in the row t of a request that starts at o. -/
def gap (o r : ℕ) (x : ℤ) : ℤ := (if o ≤ r ∧ r ≤ t then largest S (t - o) else A.ceiling) - x
def weighed : ℤ := ∑ r ∈ range (t + 1), A.weight (largest S t - S r)
def mix : ℤ := ∑ r ∈ range (t + 1), A.weight (largest S t - S r) * U r
def averaged : ℤ := (2 * scale + A.near * A.weighed S t) / (2 * A.weighed S t) * A.mix S U t
def headFields (B : Batch) : List (ℕ × ℤ) := (A.top, largest S t + A.bound) :: (tieBits B, (∑ r ∈ range (t + 1), if largest S t - S r = 0 then 1 else 0) - 1) :: divided A.m A.rest (2 * scale + A.near * A.weighed S t) (2 * A.weighed S t)
end
variable {A : Soft} {scale most peak x : ℤ} {S U : ℕ → ℤ} {t : ℕ}
theorem gated (ok : A.curved) (full : A.windowed most) (k : 0 ≤ A.first ∧ A.first ≤ most) (h : 0 ≤ x) : A.exp.Gated (x + A.exp.offset) ∧ (0 ≤ A.power x ∧ A.power x ≤ most) ∧ (x = 0 → A.power x = A.first) := by
  have o := (of_decide_eq_true ok).1; obtain ⟨⟨a, b, c⟩, -⟩ := of_decide_eq_true full
  simp only [power, Curve.value_eq, o.2.1]
  rcases h.eq_or_lt with rfl | h
  · obtain ⟨g, v⟩ := Curve.of_spot b
    have p := v _ (.head _); have q := v _ (.tail _ (.head _))
    rw [zero_add, p.2.antisymm p.1, q.2.antisymm q.1]; exact ⟨g, k, fun _ => rfl⟩
  rcases (Int.ediv_nonneg (show 0 ≤ x + -1 by omega) (two_pow_pos A.exp.low).le).eq_or_lt with u | u
  · obtain ⟨g, v⟩ := Curve.within a u.symm
    have p := v _ (.head _); have q := v _ (.tail _ (.head _))
    exact ⟨g, ⟨mul_nonneg p.1 q.1, (mul_le_mul p.2 q.2 q.1 (p.1.trans p.2)).trans c⟩, by omega⟩
  · obtain ⟨g, v⟩ := Curve.above o.2.2.2.2.2.2 u
    have p := v _ (.head _)
    rw [p.2.antisymm p.1, zero_mul]; exact ⟨g, by omega, by omega⟩
theorem signed_fill {c : Cell} (s : Spells (c.bits W e) 0 (A.signedFields x)) (h : |x| < 2 ^ A.half) : (A.signedOf c).val W e = x := by
  rw [abs_lt] at h; unfold signedOf; unfold signedFields at s; split_ifs at s ⊢ with q u
  · rw [show A.half = 15 from if_pos q] at h; values [show spell _ 0 16 = x + 2 ^ 15 from s.1 (by dsimp only; omega) (by dsimp only; omega)]; omega
  all_goals rw [val_beyond, signed, spell_succ, spell_mod s, spell_one.symm.trans (s.2.1 (by decide) (by decide)), pow_succ]
  exacts [by rw [(floor_eq (q := -1) (r := x + 2 ^ A.half) (by ring) (by omega) (by omega)).2]; ring, by rw [Int.emod_eq_of_lt (by omega) h.2]; ring]
variable [Reach]
theorem weight_range (ok : A.ok) (full : A.full most) (h : 0 ≤ x) : (0 ≤ A.weight x ∧ A.weight x ≤ most) ∧ (x = 0 → A.weight x = A.least) := by
  replace ok := (of_decide_eq_true ok).1; obtain ⟨r, -, -, k⟩ := of_decide_eq_true full
  rcases u : A.cells with _ | u <;> simp only [u, shaped, ranged, least, weight, step, factor, Option.elim] at ok r k ⊢
  · exact (gated ok r (by omega) h).2
  rcases h.eq_or_lt with rfl | h; · omega
  rcases List.mem_cons.1 (Cells.listed ok h) with m | m; exacts [by omega, ⟨(of_decide_eq_true r).1 _ m, by omega⟩]
/-- The entry of a key that the row sees, or of another. -/
theorem entry_fill (ok : A.ok) (full : A.full most) {c : Cell} {p} [Decidable p] (b : ∀ w, Bits (c.bits W e) w) (s : Spells (c.bits W e) 0 (A.fields x))
    (g : if p then 0 ≤ x ∧ x ≤ 2 * A.bound else A.ceiling - A.bound ≤ x ∧ x ≤ A.ceiling + A.bound) : Zero (A.entry c) W e ∧ (A.argument c).val W e = x ∧ c.bits W e A.late = if p then 0 else 1 := by
  replace ok := (of_decide_eq_true ok).1; obtain ⟨r, -, -, k⟩ := of_decide_eq_true full
  rcases hu : A.cells with _ | u <;> simp only [hu, shaped, ranged, least, entry, argument, late, fields, Option.elim] at ok r k s ⊢; swap
  · have r := (of_decide_eq_true r).2; have o := (of_decide_eq_true ok).1; have pm := two_pow_pos (A.far - 1); have := two_pow_le (n := u.cell + u.pins) (m := A.far - 1) (by omega)
    have : (2 : ℤ) ^ A.far = 2 ^ (A.far - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have : 0 ≤ (2 : ℤ) ^ u.cell * u.units.length := by positivity
    have x0 : 0 ≤ x := by split_ifs at g <;> omega
    have m : 0 ≤ u.gap x - 2 ^ (A.far - 1) * (if p then 0 else 1) ∧ u.gap x - 2 ^ (A.far - 1) * (if p then 0 else 1) < 2 ^ (A.far - 1) := by
      rcases Cells.either ok x0 with y | ⟨_, y⟩ <;> split_ifs at g ⊢ <;> omega
    obtain ⟨z, ar⟩ := Cells.fill ok b s x0 (by split_ifs at m <;> omega)
    have hi := (b _).bit_spell (first := 0) (n := A.far) (k := A.far - 1) (by omega) le_rfl
    rw [(Cells.lays ok (b _) le_rfl z ar.symm).2.1, zero_add, bit, (floor_eq (sub_add_cancel ..).symm m.1 m.2).1] at hi
    exact ⟨z, ar, by omega⟩
  obtain ⟨⟨xo, off, -⟩, -, n⟩ := of_decide_eq_true ok; have r' := (of_decide_eq_true r).2
  have p0 := two_pow_pos A.exp.low; have pm := two_pow_pos A.mask; have pf := two_pow_le (n := A.mask + 1) (m := A.far) (by omega)
  have cb : A.bound < A.ceiling := by by_contra; exact (pm.trans r'.2.1).not_gt (Int.ediv_neg_of_neg_of_pos (by omega) p0)
  have x0 : 0 ≤ x := by split_ifs at g <;> omega
  have dv : -1 ≤ (x + -1) / 2 ^ A.exp.low := Int.le_ediv_of_mul_le p0 (by omega)
  have neg : (x + -1) / 2 ^ A.exp.low < 0 ↔ x = 0 := ⟨fun h => by by_contra; exact h.not_ge (Int.ediv_nonneg (by omega) p0.le), fun h => Int.ediv_neg_of_neg_of_pos (by omega) p0⟩
  have mk : (x + -1) / 2 ^ A.exp.low ≤ 2 ^ A.far ∧ bit (max ((x + -1) / 2 ^ A.exp.low - 1) 0) A.mask = if p then 0 else 1 := by
    rw [bit]; rw [pow_succ] at pf; split_ifs at g ⊢
    · have := (Int.ediv_le_ediv p0 (show x + -1 ≤ 2 * A.bound - 1 by omega)).trans r'.1
      exact ⟨by omega, by rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]; rfl⟩
    · have := r'.2.1.trans_le (Int.ediv_le_ediv p0 (show _ ≤ x + -1 by omega)); have := (Int.ediv_le_ediv p0 (show x + -1 ≤ _ by omega)).trans r'.2.2
      exact ⟨by omega, by rw [(floor_eq (q := 1) (r := (x + -1) / 2 ^ A.exp.low - 1 - 2 ^ A.mask) (by omega) (by omega) (by omega)).1]; rfl⟩
  have lo : spell _ 0 A.exp.low = (x + -1) % 2 ^ A.exp.low := spell_mod s
  rw [← off] at s dv mk
  obtain ⟨z, ar, -⟩ := Placed.fill (c := A.placed) (x := x) xo b s (gated ok r (by omega) x0).1 mk.1 (show -2 ^ 0 ≤ (x + A.exp.offset) / 2 ^ A.exp.low by omega)
  obtain ⟨ov, -, pl⟩ := Placed.lays (c := A.placed) xo (b _) le_rfl ⟨show A.far ≤ 60 by omega, Nat.zero_le _⟩ z rfl
  rw [ar] at ov pl
  have be : c.bits W _ (0 + A.exp.low + 1) = if (x + A.exp.offset) / 2 ^ A.exp.low < 0 then 1 else 0 := pl .below rfl
  have ov : (c.number (0 + A.exp.low + 2) A.far).val W _ = max ((x + A.exp.offset) / 2 ^ A.exp.low - 1) 0 := ov
  have hi := (b _).bit_spell (first := A.exp.low + 2) (n := A.far) (k := A.mask) (by omega) le_rfl
  values [zero_add] at be ov
  rw [ov, mk.2] at hi; simp only [off, neg] at be
  values [z, ar, hi, be, lo]
  refine dvd_or ?_
  split_ifs with u; swap; · exact .inl rfl
  rw [(floor_eq (q := -1) (r := 2 ^ A.exp.low - 1) (by omega) (by omega) (by omega)).2]; omega
theorem weighed_range (ok : A.ok) (full : A.full most) (ht : t < 32 * Reach.spans) : A.least ≤ A.weighed S t ∧ A.weighed S t ≤ 32 * Reach.spans * most := by
  have f := first_is S t; have p (r) (m : r < t + 1) := (weight_range ok full (sub_nonneg.2 (f.2.1 r (by omega)))).1
  exact ⟨((weight_range ok full (x := largest S t - S (Ints.first S t)) (sub_self _).ge).2 (sub_self _)).ge.trans (single_le_sum (f := fun r => A.weight (largest S t - S r)) (fun r m => (p r (mem_range.1 m)).1) (mem_range.2 (by omega))),
    (abs_le.1 (abs_sum_le (A := most) fun r m => abs_le.2 (by have := p r m; omega))).2.trans (mul_le_mul_of_nonneg_right (by omega) (by have := p 0 (by omega); omega))⟩
theorem attend_le (ok : A.ok) (full : A.full most) (ht : t < 32 * Reach.spans) (h0 : 0 ≤ scale) (hU : ∀ r ≤ t, |U r| ≤ peak) : |A.mix S U t| ≤ 2 ^ 45 * peak ∧ |A.attend scale S U t| ≤ A.reach scale most peak := by
  have w := weighed_range ok full (S := S) ht; have k := (of_decide_eq_true full).2; have p := (abs_nonneg _).trans (hU 0 (by omega))
  have m : |A.mix S U t| ≤ A.weighed S t * peak := (abs_sum_le_sum_abs ..).trans (by
    rw [weighed, sum_mul]; exact sum_le_sum fun r m => have := mem_range.1 m; abs_mul_le (abs_of_nonneg (weight_range ok full (sub_nonneg.2 ((first_is S t).2.1 r (by omega)))).1.1).le (hU r (by omega)))
  have n : 0 ≤ A.near * A.weighed S t ∧ A.near * A.weighed S t ≤ 2 * (A.near * (16 * Reach.spans * most)) := by rcases A.near_is with n | n <;> rw [n] <;> constructor <;> linarith [w.1, w.2, k.2.2.1]
  have : 32 * Reach.spans * most ≤ 2 ^ 13 * 2 ^ 32 := mul_le_mul (by have := Reach.is; omega) (by omega) (by omega) (by omega)
  have a : |A.averaged scale S U t| ≤ _ := abs_mul_le (abs_of_nonneg (Int.ediv_nonneg (by omega) (by omega))).le m
  have b := Int.ediv_mul_le (2 * scale + A.near * A.weighed S t) (show 2 * A.weighed S t ≠ 0 by omega)
  rw [← mul_assoc] at a; rw [mul_left_comm] at b
  exact ⟨m.trans (mul_le_mul_of_nonneg_right (by omega) p), round_le (a.trans (mul_le_mul_of_nonneg_right (by omega) p))⟩
omit [Reach] in
theorem more {x f T M : ℤ} (h : x + f < M * (2 * f)) (hT : f ≤ T) (hM : 0 < M) : x + T < M * (2 * T) := by nlinarith [mul_nonneg (sub_nonneg.2 hT) (sub_nonneg.2 (Int.add_one_le_of_lt hM))]
set_option maxHeartbeats 600000 in
theorem attention_fill [Fold] [Folds B] (ok : A.ok) (full : A.full most) (hB : B.tiled) (hW : Based (tileData B) W) {L} (hL : Lays B L W) {H C K : List Var} {score scale : Ex} {σs : List ℕ → ℤ} {peak : ℤ} (hv : ∀ v ∈ H ++ K, 5 < v.name ∧ v.name ≠ 19) {S Y : ℕ → ℕ → List ℕ → ℕ → ℕ → ℤ} {U : ℕ → ℤ}
    (bound : ∀ e, Ok e → ∀ t < 32 * B.spans, ∀ r, Ints.Near (t / 32) (r / 32) → |S (e B.card) (e B.slot) (H.map e) t r| ≤ A.bound)
    (same : ∀ e, Ok e → ∀ t < 32 * B.spans, let o := B.start L (e B.card) (e B.slot) t; ∀ r ≤ t - o, S (e B.card) (e B.slot) (H.map e) t (o + r) = Y (e B.card) (e B.slot) (H.map e) t r)
    (pairs : ∀ e, Ok e → let t := 32 * tileRow (e (Axis.tile B)) + e pos; let r := 32 * tileColumn (e (Axis.tile B)) + e Axis.key
      let g := A.gap (Y (e B.card) (e B.slot) (H.map e) t) t (B.start L (e B.card) (e B.slot) t) r (S (e B.card) (e B.slot) (H.map e) t r); let l := vals e (tiled B H)
      Laid W ⟨.cell, i, "scores"⟩ l (A.fields g) ∧ Keeps W i "coarse" l (A.step g) ∧ Keeps W i "fine" l (A.factor g) ∧ Keeps W i "at_top" l (if g = 0 then 1 else 0) ∧ Keeps W i "P" l (A.weight g))
    (words : ∀ e, Ok e → Laid W ⟨.cell, i, "heads"⟩ (vals e (tok B H)) (A.headFields (σs (H.map e)) (Y (e B.card) (e B.slot) (H.map e) (row B e)) (row B e - B.start L (e B.card) (e B.slot) (row B e)) B))
    {a s t o τ} (he : Here B a s t e) (ht : t = o + τ) (st : B.start L a s t = o) (hS : score.val W e = S a s (H.map e) (32 * tileRow (e (Axis.tile B)) + e pos) (32 * tileColumn (e (Axis.tile B)) + e Axis.key))
    (hU : ∀ r ≤ τ, W ⟨.cell, i, "v"⟩ (a :: s :: (o + r) :: K.map e) = U r ∧ |U r| ≤ peak) {σ R} (hσ : σs (H.map e) = σ) (hσ' : scale.val W e = σ) (hR : Y a s (H.map e) t = R) (h0 : A.suits σ most peak)
    (hl : vals e (tok B (H ++ C)) = l) (rest : Laid W ⟨.cell, i, "o/rest"⟩ l [(A.shift, (A.averaged σ R U τ + 2 ^ (A.shift - 1)) % 2 ^ A.shift)]) (code : Laid W ⟨.cell, i, "o"⟩ l (A.signedFields (A.attend σ R U τ)))
    (hm : Keeps W i "mix" l (A.mix R U τ)) (ho : W ⟨.cell, i, "o/value"⟩ l = A.attend σ R U τ - 128) : (A.attention B i H C K score scale).At W e := by
  have k := (of_decide_eq_true full).2; have su := of_decide_eq_true h0; have tc := key_count hB
  have up {l : List Var} (m : l ⊆ H ++ K) (e : Env) (v : Var) (k) (q : v.name ≤ 5 ∨ v.name = 19) : l.map (update e v k) = l.map e := map_update fun u x => by have := hv u (m x); omega
  have uH := up (List.subset_append_left ..); have uK := up (List.subset_append_right ..)
  have ti {e} (he : Ok e) : Ints.Near (tileRow (e (Axis.tile B))) (tileColumn (e (Axis.tile B))) ∧ tileRow (e (Axis.tile B)) < B.spans ∧ e pos ≤ 31 ∧ e Axis.key ≤ 31 := have := tile_from hB (he (Axis.tile B))
    ⟨⟨this.2.2.2.1, this.2.2.1⟩, this.1, he _, he _⟩
  have top {e} (he : Ok e) {t} (ht : t < 32 * B.spans) : |largest (Y (e B.card) (e B.slot) (H.map e) t) (t - B.start L (e B.card) (e B.slot) t)| ≤ A.bound := by
    have f := (first_is (Y (e B.card) (e B.slot) (H.map e) t) (t - B.start L (e B.card) (e B.slot) t)).1
    have := hL.admits.reach (a := e B.card) (s := e B.slot) hB ht; have := start_le (B := B) (L := L) (a := e B.card) (s := e B.slot) (t := t)
    rw [largest, ← same e he t ht _ f]; exact bound e he t ht _ (by have := Fold.le_most (t / 32); constructor <;> omega)
  have en {e} (he : Ok e) {t r o R x} (ht : 32 * tileRow (e (Axis.tile B)) + e pos = t) (hr : 32 * tileColumn (e (Axis.tile B)) + e Axis.key = r) (st : B.start L (e B.card) (e B.slot) t = o)
      (hR : Y (e B.card) (e B.slot) (H.map e) t = R) (hx : S (e B.card) (e B.slot) (H.map e) t r = x) : (o ≤ r ∧ r ≤ t → x = R (r - o)) ∧
      (if o ≤ r ∧ r ≤ t then 0 ≤ A.gap R t o r x ∧ A.gap R t o r x ≤ 2 * A.bound else A.ceiling - A.bound ≤ A.gap R t o r x ∧ A.gap R t o r x ≤ A.ceiling + A.bound) ∧
      (held i "P" (tiled B H)).val W e = A.weight (A.gap R t o r x) ∧ (A.marked B i H).val W e = (if A.gap R t o r x = 0 then 1 else 0) ∧ (¬(o ≤ r ∧ r ≤ t) → A.step (A.gap R t o r x) = 0 ∧ A.gap R t o r x ≠ 0) := by
    have p := pairs e he; have := ti he
    have a := abs_le.1 (top he (t := t) (by omega)); have b := abs_le.1 (bound e he t (by omega) r (by rw [show t / 32 = tileRow (e (Axis.tile B)) by omega, show r / 32 = tileColumn (e (Axis.tile B)) by omega]; exact this.1)); have := (first_is R (t - o)).2.1 (r - o)
    have u := same e he t (by omega) (r - B.start L (e B.card) (e B.slot) t)
    simp only [ht, hr, hR, st, hx] at p a b u
    replace u (m : o ≤ r ∧ r ≤ t) : x = R (r - o) := by rw [← u (by omega), Nat.add_sub_cancel' m.1, hx]
    suffices g : if o ≤ r ∧ r ≤ t then 0 ≤ A.gap R t o r x ∧ A.gap R t o r x ≤ 2 * A.bound else A.ceiling - A.bound ≤ A.gap R t o r x ∧ A.gap R t o r x ≤ A.ceiling + A.bound by
      obtain ⟨z, ar, la⟩ := entry_fill ok full (c := cell i "scores" (tiled B H)) p.1.1 p.1.2 g
      obtain ⟨x0, -, -, mk, lb⟩ := laid ok (c := cell i "scores" (tiled B H)) (p.1.1 _) z ar.symm
      exact ⟨u, g, p.2.2.2.2 (by have := (weight_range ok full x0.1).1; rw [abs_le]; omega), by unfold marked; exact iteInduction (motive := fun y : Ex => y.val W e = _) (fun _ => mk) fun _ => p.2.2.2.1 (by split_ifs <;> simp), fun c => by rw [if_neg c] at la; omega⟩
    simp only [gap]; split_ifs <;> omega
  obtain ⟨h1, h2, h3, h4⟩ := he.span hB
  have sp := he.start hB hL.admits st
  have hτ : t - o = τ := by omega
  have ek (k) (hk : Ints.Near (e B.span) k) (j) (hj : j < 32) : (held i "P" (tiled B H)).val W (atKey B e k j) = (if o ≤ 32 * k + j ∧ 32 * k + j ≤ t then A.weight (largest R τ - R (32 * k + j - o)) else 0) ∧
      (A.marked B i H).val W (atKey B e k j) = if o ≤ 32 * k + j ∧ 32 * k + j ≤ t then if largest R τ - R (32 * k + j - o) = 0 then 1 else 0 else 0 := by
    have tl := tile_to hB h1 hk.2 hk.1
    obtain ⟨u, -, p, q, g⟩ := en (he.atKey hB hk hj).ok (t := t) (r := 32 * k + j) (o := o) (R := R) (by simp [atKey, tl.1, h3]) (by simp [atKey, tl.2.1]) (by simp [atKey, he.card, he.slot, st])
      (by simp [atKey, uH, he.card, he.slot, hR]) rfl
    rw [p, q]; by_cases c : o ≤ 32 * k + j ∧ 32 * k + j ≤ t
    exacts [by simp [gap, c, u c, hτ], by simp only [c, if_false]; exact ⟨mul_eq_zero_of_left (g c).1 _, if_neg (g c).2⟩]
  have tl (k j) : (held i "P" (tiled B H)).val W (update (atKey B e k j) (Axis.keyspan B) k) = (held i "P" (tiled B H)).val W (atKey B e k j) := by simp [tiled, uH]
  have s1 : _ = A.weighed R τ := sum_seen hB hW he ht sp.1 fun k m j m' => (tl k j).trans (ek k m j m').1
  have s2 : _ = A.mix R U τ := sum_seen hB hW he ht sp.1 (x := held i "P" (tiled B H) * held i "v" (earlier B K)) fun k m j m' => by
    rw [Ex.val_mul, tl, (ek k m j m').1]
    split_ifs with q
    exacts [by rw [← (hU _ (by omega)).1]; simp [atKey, uK, he.card, he.slot, q.1], zero_mul _]
  have s2 : ((triangle B * held i "P" (tiled B H) * held i "v" (earlier B K)).sums [Axis.tile B, Axis.keyspan B, Axis.key]).val W e = _ := .trans (by simp [mul_assoc]) s2
  have s3 := sum_in_row hB hW he ht sp.1 (f := fun r => if largest R τ - R r = 0 then 1 else 0) fun k m j m' => (ek k m j m').2
  have w := weighed_range ok full (S := R) (t := τ) (by omega); have al := attend_le ok full (S := R) (by omega) su.1 fun r m => (hU r m).2
  have ties : Bits (fun r => if largest R τ - R r = 0 then 1 else 0) (τ + 1) := fun _ _ => by dsimp only; omega
  have t1 := single_le_sum (fun r m => (ties.le (mem_range.1 m)).1) (mem_range.2 (Nat.lt_succ_of_le (first_is R τ).1)); have t2 := ties.sum.2
  have t3 : ((32 * B.longest - 1 : ℕ) : ℤ) < 2 ^ tieBits B := by exact_mod_cast Nat.lt_size_self _
  rw [if_pos (show largest R τ - R (Ints.first R τ) = 0 from sub_self _)] at t1
  have := Int.emod_nonneg (2 * σ + A.near * A.weighed R τ) (show 2 * A.weighed R τ ≠ 0 by omega); have := Int.emod_lt_of_pos (2 * σ + A.near * A.weighed R τ) (show 0 < 2 * A.weighed R τ by omega)
  have oc := signed_fill (c := cell i "o" (tok B (H ++ C))) (hl ▸ code.2 :) (al.2.trans_lt su.2.2.1.2)
  have nr : 0 ≤ A.near * A.weighed R τ ∧ 2 * σ + A.near * A.weighed R τ < 2 ^ A.m * (2 * A.weighed R τ) := by
    have := su.2.1; rcases A.near_is with n | n <;> simp only [n, zero_mul, one_mul] at this ⊢
    exacts [⟨le_rfl, this.trans_le (mul_le_mul_of_nonneg_left (by omega) (two_pow_pos _).le)⟩, ⟨by omega, more this w.1 (two_pow_pos _)⟩]
  have tk := ti he.ok
  have mv := he.ok.update (v := B.span) (i := tileRow (e (Axis.tile B))) (by simp; omega)
  have T := AttentionRules.at_tile hB hW mv hL (k := tileColumn (e (Axis.tile B))) (by simpa using (tile_from hB (he.ok _)).2.1) (by simpa using tk.1.2) (by simpa using tk.1.1)
  have a1 := abs_le.1 (top he.ok (t := 32 * tileRow (e (Axis.tile B)) + e pos) (by omega))
  obtain ⟨-, g, p, q, -⟩ := en he.ok rfl rfl rfl rfl rfl
  obtain ⟨⟨b, sc⟩, c1, c2, -⟩ := pairs e he.ok
  have tp := (words _ mv).2.1
  have lt : (later B).val W e = _ := .trans (by unfold later ahead; split_ifs <;> simp [datum, foreign, triangle, Batch.reads]) (T 0 0).2.2
  have tv (x y : ℤ) : (Ex.sum B.span (inRow B * ((heads B i H).number 0 A.top - .num x - .num y))).val W e = _ := .trans (by simp) (T ((heads B i H).number 0 A.top - .num x - .num y) 0).2.1
  obtain ⟨b', -, w2, w3, w4, w5, -⟩ := words e he.ok
  values [heads, row, update_other, card_name, slot_name, span_name, pos_name, Axis.key_name, ne_eq, Nat.reduceEqDiff, not_false_eq_true, uH _ B.span _ (by simp), he.card, he.slot, ← hS, h3, hσ, hR, zero_add, st, hτ] at tp lt tv g p q sc c1 c2 a1 w2 w3 w4 w5 b
  replace tp := tp (by omega) (by omega)
  replace w2 := w2 (by omega) (by omega); replace w3 := w3 (Int.ediv_nonneg (by omega) (by omega)) (Int.ediv_lt_of_lt_mul (by omega) nr.2)
  replace w4 := w4 (by omega) (by omega); replace w5 := w5 (by omega) (by omega)
  generalize hg : gap .. = x at *
  obtain ⟨z, ar, hi⟩ := entry_fill ok full (c := cell i "scores" (tiled B H)) b sc g
  obtain ⟨-, ⟨vc, ac⟩, ⟨vf, af⟩, be, -⟩ := laid ok (c := cell i "scores" (tiled B H)) (b _) z ar.symm
  rw [bits_cell] at hi be
  refine .all (List.forall_mem_cons.2 ⟨tab_of b ?_, List.forall_mem_cons.2 ⟨tab_of (hl ▸ rest.1 :) ?_, List.forall_mem_singleton.2 ⟨show Zero _ W e from ?_, List.forall_mem_cons.2 ⟨b' _, List.forall_mem_singleton.2 (hl ▸ code.1 _ :)⟩, by simp⟩⟩⟩)
  · values [z, heads, tv, tp, lt, ar, hi]
    exact ⟨dvd_eq (by rw [← hg, gap]; split_ifs <;> ring), dvd_eq rfl⟩
  · values [heads, hl, w3, hm (by omega), ho, spell_mod rest.2]
    exact dvd_eq (by rw [← averaged, sub_add_cancel]; exact sub_eq_of_eq_add (Int.mul_ediv_add_emod ..).symm)
  · values [s1, s2, s3, heads, hl, w2, w3, w4, w5, hm (by omega), ho, oc, p, q, vc, vf, be, c1 (ac.trans (by norm_num)), c2 (af.trans (by norm_num)), hσ', h3]
    exact ⟨dvd_eq rfl, dvd_eq rfl, dvd_eq rfl, dvd_eq rfl, dvd_eq rfl, dvd_eq (by ring), dvd_eq (by linear_combination 2 * Int.mul_ediv_add_emod (2 * σ + A.near * A.weighed R τ) (2 * A.weighed R τ)), dvd_eq rfl, dvd_eq rfl⟩
end Soft
end KL.Ten
