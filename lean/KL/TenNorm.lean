-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenNorm.lean: norms with public numbers are forced. After KL/IntsNorm. -/
import KL.TenClamp
namespace KL.Ten
open Finset Function Spec Ints
open Nemotron (tok)
variable {W W' : World} {e : Env} {B : Batch} {a s t i n : ℕ} {N : Norm} {D : Data}

theorem Norm.laid (ok : N.shift ≤ 41 ∧ N.top ≤ n ∧ N.excess ≤ 20 ∧ n ≤ 14) {b w f} (h : Bits b w) (hw : f + n ≤ w) {low E Z g : ℤ} (hg : 0 < g ∧ g ≤ 4) (hl : 0 ≤ low ∧ low < 2 ^ N.shift) (hE : |E| ≤ 2 ^ (N.excess + 1))
    (hT : spell b (f + (n - N.top)) N.top = max 0 (min (spell b (f + (n - N.top)) N.top + E) (2 ^ N.top - 1)))
    (hZ : Z = low + 2 ^ N.shift * (spell b f n + 2 ^ (n - N.top) * E - 2 ^ (n - 1) - g)) :
    |Z| ≤ 2 ^ 78 ∧ spell b f n = clamp (Z / 2 ^ N.shift + 2 ^ (n - 1) + g) (n - N.top) N.top := by
  have c := spell_add (b := b) (first := f) (n - N.top) N.top
  rw [Nat.sub_add_cancel (by omega)] at c
  constructor
  · have := h.spell f n
    have p := two_pow_le (n := N.shift) (m := 41) (by omega)
    have := two_pow_le (n := n) (m := 14) (by omega); have := two_pow_le (n := n - 1) (m := 14) (by omega); have := two_pow_pos (n - 1)
    have q := abs_le.1 (abs_mul_le ((abs_of_pos (two_pow_pos (n - N.top))).trans_le (two_pow_le (m := 14) (by omega))) (hE.trans (two_pow_le (m := 21) (by omega))))
    have r := abs_le.1 (abs_mul_le ((abs_of_pos (two_pow_pos N.shift)).trans_le p) (y := spell b f n + 2 ^ (n - N.top) * E - 2 ^ (n - 1) - g) (B := 2 ^ 36) (by rw [abs_le]; omega))
    rw [hZ, abs_le]; omega
  · rw [(floor_eq hZ hl.1 hl.2).1, clamp_eq (h.spell f (n - N.top)) hT (by rw [c]; ring), c]
theorem Norm.words_forced [Dims] (ok : N.ok n) (H : Here B a s t e) {name key more} (h : (N.words B i name key more).At W e) {V Z : ℕ → ℤ}
    (hV : ∀ c < Dims.width, W ⟨.cell, i, key⟩ [a, s, t, c] = V c ∧ |V c| ≤ 2 ^ 57)
    (hZ : ∀ c < Dims.width, prime ∣ spell (planes W ⟨.cell, i, name ++ "/scale"⟩ [a, s, t]) 0 N.m * V c - Z c ∧ |Z c| ≤ 2 ^ 78) :
    ((N.divisor B i name).val W e = N.length V ∧ |N.length V| ≤ 2 ^ 56) ∧ ∀ c < Dims.width, Z c = N.target / N.length V * V c := by
  simp only [Norm.ok, decide_eq_true_eq] at ok
  have r := h.bitsOf (.head _)
  have b := h.bitsOf (.tail _ (.head _))
  have z : Zero _ W e := h.zero
  have sq := H.sum (W := W) channel (x := held i key (tok B [channel]) * held i key (tok B [channel])) (f := fun c => V c * V c) channel_size
    fun c m H => by values [H.tok, (hV c m).1]
  values [Norm.words, Norm.times, Norm.divisor, sq, Norm.roots, Norm.scale, H.tok] at r b z ⊢
  obtain ⟨z1, z2, z3, z4⟩ := z
  have p := two_pow_le (n := N.root) (m := 55) (by omega)
  have r0 := r.spell 0 N.root
  have := b.spell N.m N.root
  have := b.spell (N.m + N.root) N.root
  have := r.spell N.root (N.root + 1)
  have := r.spell (2 * N.root + 1) (N.root + 1)
  have hm := (b.abs_spell 0 N.m).trans (two_pow_le (m := 40) (by omega))
  have := abs_le.1 (abs_sum_le fun c hc => abs_mul_le (hV c hc).2 (hV c hc).2)
  have := abs_le.1 (abs_mul_le ((r.abs_spell 0 N.root).trans p) ((r.abs_spell 0 N.root).trans p))
  generalize spell _ 0 N.root = x at *
  have mL := abs_le.1 (abs_mul_le hm (y := x + 1) (B := 2 ^ 56) (by rw [abs_le]; omega))
  have z1 := zero_of_small z1 (by have := Dims.sizes.1; rw [abs_lt, prime_val]; omega)
  have z2 := zero_of_le z2 (by omega) (by omega)
  have z3 := zero_of_le z3 (by omega) (by omega)
  have z4 := zero_of_le z4 (by omega) (by omega)
  generalize spell _ 0 N.m = m at *
  rw [Norm.length, sqrt_eq (by linarith) r0.1 (s := spell _ N.root (N.root + 1)) (by omega) (by omega),
    (floor_eq (x := N.target) (q := m) (d := x + 1) (r := N.target - m * (x + 1)) (by ring) (by omega) (by omega)).1]
  refine ⟨⟨rfl, by rw [abs_le]; omega⟩, fun c hc => ?_⟩
  have := abs_le.1 (abs_mul_le hm (hV c hc).2)
  have := abs_le.1 (hZ c hc).2
  have := zero_of_le (hZ c hc).1 (by omega) (by omega)
  omega
theorem halfSteps_eq {l} (h : l ≤ 2 ∧ l ≤ n) (x : ℤ) : halfSteps n l (2 ^ l * x) = 2 * x - 2 ^ (n - l) - (2 ^ (3 - l) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.2; have := h.1
  rw [halfSteps, sixteenths, pow_add, Nat.add_sub_cancel_left]; interval_cases l <;> omega
theorem halfSteps_zero (x) : halfSteps n 0 x = sixteenths n x := by simp [halfSteps]
theorem abs_halfSteps {l} {x : ℤ} (h : l ≤ 2 ∧ l ≤ n) (hn : n ≤ 14) (hx : 0 ≤ x ∧ x < 2 ^ (n - l)) : |halfSteps n l (2 ^ l * x)| ≤ 2 ^ 14 + 7 := by
  have := two_pow_le (show n - l ≤ 14 by omega); have := two_pow_pos (3 - l); have := two_pow_le (Nat.sub_le 3 l); rw [halfSteps_eq h, abs_le]; omega
theorem less_bits {b w f g l k} (h : Bits b w) (hl : l ≤ 2) (hk : k < n) (hw : f + (n + 3 - l) ≤ w := by omega) (hg : g = f + (3 - l) := by omega) : b (g + k) = bit (2 ^ l * spell b f (n + 3 - l) / 8) k := by
  rw [hg, add_assoc, h.bit_spell (n := n + 3 - l) (by omega), ← bit_div]; congr 1; interval_cases l <;> omega
theorem half_range (l) : (0 : ℤ) < 2 ^ (2 - l) ∧ (2 : ℤ) ^ (2 - l) ≤ 4 := ⟨two_pow_pos _, two_pow_le (m := 2) (by omega)⟩
/-- The world holds the row X of the stream after layer i. -/
structure Norm.Carried [Dims] (N : Norm) (n : ℕ) (W : World) (i a s t : ℕ) (X : Row) : Prop where
  bits : ∀ c < Dims.width, Bits (planes W ⟨.cell, i, "stream"⟩ [a, s, t, c]) (n - N.less)
  code : ∀ c < Dims.width, X.code c = 2 ^ N.less * spell (planes W ⟨.cell, i, "stream"⟩ [a, s, t, c]) 0 (n - N.less)
  x : ∀ c < Dims.width, W ⟨.cell, i, "stream/x"⟩ [a, s, t, c] = halfSteps n N.less (X.code c) ∧ |halfSteps n N.less (X.code c)| ≤ 2 ^ 14 + 7
  carry : W ⟨.cell, i, "carry"⟩ [a, s, t] = X.carry ∧ |X.carry| ≤ 2 ^ 24
  capped : ∑ k ∈ range N.spill, planes W ⟨.cell, i, "outer/scale"⟩ [a, s, t] (N.m + 2 * N.root + (56 - N.lower) + k) = X.capped ∧ 0 ≤ X.capped ∧ X.capped ≤ 64
theorem Norm.outer_forced [Dims] (ok : N.ok n) (hW : Based D W) (H : Here B a s t e) {key}
    (h : (N.outer B i n key).Hold W) {V : ℕ → ℤ} (hV : ∀ c < Dims.width, W ⟨.cell, i, key⟩ [a, s, t, c] = V c ∧ |V c| ≤ 2 ^ 57) : N.Carried n W i a s t (N.row n V) := by
  have sz := of_decide_eq_true ok
  have entry (c) (hc : c < Dims.width) : ∃ Z, (prime ∣ spell (planes W ⟨.cell, i, "outer" ++ "/scale"⟩ [a, s, t]) 0 N.m * V c - Z ∧ |Z| ≤ 2 ^ 78) ∧
      let b := planes W ⟨.cell, i, "stream"⟩ [a, s, t, c]; let k := n - N.less; let x := halfSteps n N.less (2 ^ N.less * spell b 0 k)
      Bits b k ∧ (W ⟨.cell, i, "stream/x"⟩ [a, s, t, c] = x ∧ |x| ≤ 2 ^ 14 + 7) ∧ spell b 0 k = clamp (Z / 2 ^ N.shift + 2 ^ (k - 1) + 2 ^ (2 - N.less)) (k - N.top) N.top := by
    have H := H.update channel (i := c) (by simp; omega)
    have h3 := (h _ H.ok).of_all (.tail _ (.tail _ (.head _)))
    have b := h3.bitsOf (.head _)
    have y : Zero _ W _ := h3.zero
    obtain ⟨r, z⟩ := tab_at ((h _ H.ok).of_all (.tail _ (.head _)))
    have T := N.clamps_top r (zero_append.1 z).1
    values [Norm.times, Norm.scale, Norm.stream, H.tok, (hV c hc).1, Norm.val_past] at b y r z T ⊢
    have x' := abs_halfSteps (by omega) (by omega) (b.spell 0 (n - N.less)); rw [halfSteps_eq (by omega)] at x' ⊢
    obtain ⟨k1, k2⟩ : N.top ≤ n - N.less ∧ n - N.less ≤ 14 := by omega
    generalize n - N.less = n at *
    have x := eq_of_small y.2.2.2.1 (hW.small ..) (x'.trans (by norm_num))
    have := b.spell (n - N.top) N.top
    have := r.spell N.shift N.top
    have := two_pow_le (n := N.top) (m := 14) (by omega)
    have top := sub_eq_zero.1 (zero_of_le y.2.2.2.2 (by omega) (by omega))
    rw [top, ← zero_add (n - N.top)] at T
    have := N.laid (by omega) b (f := 0) (by omega) (half_range N.less) (r.spell 0 N.shift) (N.abs_over r) T rfl
    refine ⟨_, ⟨?_, this.1⟩, b, ⟨x, x'⟩, this.2⟩
    have split := spell_add (b := planes W ⟨.cell, i, "stream"⟩ [a, s, t, c]) (first := 0) (n - N.top) N.top
    rw [Nat.sub_add_cancel (by omega), zero_add] at split
    convert z.2 using 1
    rw [split, top]; ring
  choose! Z hZ using entry
  have h1 := (h _ H.ok).of_all (.head _)
  obtain ⟨⟨L, L'⟩, eZ⟩ := N.words_forced ok H h1 hV fun c m => (hZ c m).1
  have code (c) (m) : (N.row n V).code c = _ := congrArg (2 ^ N.less * ·) ((hZ c m).2.2.2.trans (by rw [eZ c m])).symm
  have b := h1.bitsOf (.tail _ (.head _))
  have y : Zero _ W _ := ((h _ H.ok).of_all (.tail _ (.tail _ (.head _)))).zero
  values [Norm.scale, H.tok, L, String.reduceAppend] at b y
  have := b.spell (N.m + 2 * N.root) 32
  have := b.spell (N.m + 2 * N.root + 32) (24 - N.lower); have := two_pow_le (Nat.sub_le 24 N.lower)
  have sp := b.spell (N.m + 2 * N.root + (56 - N.lower)) N.spill
  have := two_pow_le (n := N.spill) (m := 50) (by omega)
  have := abs_le.1 (abs_mul_le (x := N.gain) (A := 2 ^ 62) (by rw [abs_le]; omega) L')
  have := never (A := 2 ^ 50) (B := 2 ^ 24) y.1 (by rw [abs_le]; omega) (by rw [abs_le]; omega)
  have := zero_of_le y.2.1 (by omega) (by omega)
  have := eq_of_small y.2.2.1 (hW.small ..) (by rw [abs_le]; omega)
  refine ⟨fun c m => (hZ c m).2.1, code, fun c m => code c m ▸ (hZ c m).2.2.1, by simp only [Norm.row, Ints.round, abs_le]; omega, ?_, (bit_bits _ 64).sum⟩
  simp only [Norm.row]
  rw [show round _ 32 - _ = spell (planes W ⟨.cell, i, "outer/scale"⟩ [a, s, t]) (N.m + 2 * N.root + (56 - N.lower)) N.spill by simp only [Ints.round]; omega]
  exact (sum_congr rfl fun k m => b.bit_spell (mem_range.1 m)).trans (sum_subset (range_mono (by omega)) fun k _ m => by rw [bit, Int.ediv_eq_zero_of_lt sp.1 (sp.2.trans_le (two_pow_le (by simpa using m)))]; rfl)
theorem Norm.inner_forced [Dims] (ok : N.ok n) (H : Here B a s t e) {share} (h1 : (N.words B i "inner" "middle" 0).Hold W) (h : (N.inner B i n share).own.Hold W)
    {V : ℕ → ℤ} (hV : ∀ c < Dims.width, W ⟨.cell, i, "middle"⟩ [a, s, t, c] = V c ∧ |V c| ≤ 2 ^ 57) :
    ∀ c < Dims.width, Bits (planes W ⟨.cell, i, "inner"⟩ [a, s, t, c]) (N.shift + (n - N.less)) ∧ N.code n V c = 2 ^ N.less * spell (planes W ⟨.cell, i, "inner"⟩ [a, s, t, c]) N.shift (n - N.less) := by
  have sz := of_decide_eq_true ok
  have entry (c) (hc : c < Dims.width) : ∃ Z, (prime ∣ spell (planes W ⟨.cell, i, "inner" ++ "/scale"⟩ [a, s, t]) 0 N.m * V c - Z ∧ |Z| ≤ 2 ^ 78) ∧
      let n := n - N.less; Bits (planes W ⟨.cell, i, "inner"⟩ [a, s, t, c]) (N.shift + n) ∧
      spell (planes W ⟨.cell, i, "inner"⟩ [a, s, t, c]) N.shift n = clamp (Z / 2 ^ N.shift + 2 ^ (n - 1) + 2 ^ (2 - N.less)) (n - N.top) N.top := by
    have H := H.update channel (i := c) (by simp; omega)
    obtain ⟨r, z⟩ := tab_at (h _ H.ok)
    have T := N.clamps_top r (zero_append.1 z).1
    values [Norm.times, Norm.scale, H.tok, (hV c hc).1, Norm.val_past] at r z T
    have := N.laid (by omega) r (f := N.shift) (by omega) (half_range N.less) (r.spell 0 N.shift) (N.abs_over r) T rfl
    exact ⟨_, ⟨z.2.1, this.1⟩, fun k m => r k (by omega), this.2⟩
  choose! Z hZ using entry
  obtain ⟨-, eZ⟩ := N.words_forced ok H (h1 _ H.ok) hV fun c m => (hZ c m).1
  exact fun c m => ⟨(hZ c m).2.1, congrArg (2 ^ N.less * ·) ((hZ c m).2.2.trans (by rw [eZ c m])).symm⟩
theorem raised_eq {k} (hn : 0 < n) (hk : 0 < k) : ((2 : ℤ) ^ n + 1) * 2 ^ (k - 1) = 2 ^ (k - 1) + 2 ^ k * 2 ^ (n - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk; simp; ring
theorem Norm.routed_forced [Dims] {b} (hn : 0 < n ∧ n ≤ 14 ∧ b ≤ 14 ∧ N.less ≤ 2 ∧ N.less ≤ b) (hW : Based D W) (H : Here B a s t e) {share cut} (h0 : 0 < cut) (hcut : cut ≤ 21) (h : (N.inner B i b (some (share, cut, n))).own.At W e) (hS : |share.val W e| ≤ 2 ^ 20) {code}
    (hc : code = 2 ^ N.less * spell (planes W ⟨.cell, i, "inner"⟩ [a, s, t, e channel]) N.shift (b - N.less)) : (W ⟨.cell, i, "inner/x"⟩ [a, s, t, e channel] = halfSteps b N.less code ∧ |halfSteps b N.less code| ≤ 2 ^ 14 + 7) ∧
    ∀ k < n, planes W ⟨.cell, i, "inner"⟩ [a, s, t, e channel] (N.shift + (b - N.less) + N.excess + 1 + cut + k) = bit (round (share.val W e * halfSteps b N.less code) cut + 2 ^ (n - 1)) k := by
  obtain ⟨r, z⟩ := tab_at h
  values [H.tok, Option.elim, ← halfSteps_eq hn.2.2.2, ← hc, Nat.add_sub_cancel] at r z
  have x' := hc ▸ abs_halfSteps hn.2.2.2 hn.2.2.1 (r.spell N.shift (b - N.less))
  have x : _ = halfSteps b N.less code := eq_of_small z.2.2.1 (hW.small ..) (x'.trans (by norm_num))
  refine ⟨⟨x, x'⟩, fun k m => ?_⟩
  have := abs_le.1 (abs_mul_le hS x')
  have := r.spell (N.shift + (b - N.less) + N.excess + 1) (cut + n)
  have := two_pow_le (n := cut + n) (m := 35) (by omega)
  have q : ((2 : ℤ) ^ n + 1) * 2 ^ (cut - 1) = 2 ^ (cut - 1) + 2 ^ cut * 2 ^ (n - 1) := raised_eq hn.1 h0
  have := abs_le.1 (abs_mul_le (x := 2 ^ n + 1) (y := 2 ^ (cut - 1)) (A := 2 ^ 15) (B := 2 ^ 20) (by have := two_pow_le hn.2.1; have := two_pow_pos n; rw [abs_le]; omega)
    ((abs_of_pos (two_pow_pos _)).trans_le (two_pow_le (by omega))))
  have y := zero_of_le (x ▸ z.2.2.2) (by omega) (by omega)
  rw [add_assoc, r.bit_spell (n := cut + n) (by omega), ← bit_div, ← sub_eq_zero.1 y, q, ← add_assoc, Int.add_mul_ediv_left _ _ (two_pow_pos _).ne']; rfl

theorem Norm.rest_one [Dims] (ok : N.ok n) {key Format} (hk : key ≠ "stream/rest") : (N.rest B i n key).One D Format := by
  intro W W' e he _ _ _ same h h' k hk'
  have sz := of_decide_eq_true ok
  have same (key) (m : key ≠ "stream/rest") : W' ⟨.cell, i, key⟩ = W ⟨.cell, i, key⟩ := same _ (by simpa [Norm.rest, tab, cell] using m)
  have same' (key) (m : key ≠ "stream/rest") : planes W' ⟨.cell, i, key⟩ = planes W ⟨.cell, i, key⟩ := by unfold planes; rw [same key m]
  obtain ⟨r, z⟩ := tab_at h
  obtain ⟨r', z'⟩ := tab_at h'
  have T := N.clamps_top r (zero_append.1 z).1
  have T' := N.clamps_top r' (zero_append.1 z').1
  values [Norm.rest, tab, Norm.times, Norm.scale, Norm.stream, same _ hk, same' ("outer" ++ "/scale") (by decide), same' "stream" (by decide), Norm.val_past] at r z r' z' T T' hk' ⊢
  have k2 : n - N.less ≤ 14 := by omega
  generalize n - N.less = n at *
  have l := r.spell 0 N.shift
  have l' := r'.spell 0 N.shift
  have p := two_pow_le (n := N.shift) (m := 41) (by omega)
  have q {T E : ℤ} (hT : |T| ≤ 2 ^ N.top) (hE : |E| ≤ 2 ^ (N.excess + 1)) : |2 ^ N.shift * (2 ^ (n - N.top) * (T + E) - 2 ^ (n - 1) - 2 ^ (2 - N.less))| ≤ 2 ^ 41 * 2 ^ 36 := abs_mul_le ((abs_of_pos (two_pow_pos _)).trans_le p) (by
    have := abs_le.1 (abs_mul_le ((abs_of_pos (two_pow_pos _)).trans_le (two_pow_le (show n - N.top ≤ 14 by omega))) ((abs_add_le _ _).trans (add_le_add (hT.trans (two_pow_le (m := 20) (by omega))) (hE.trans (two_pow_le (m := 21) (by omega)))))); have := half_range N.less
    have := two_pow_le (n := n - 1) (m := 14) (by omega); have := two_pow_pos (n - 1)
    rw [abs_le]; omega)
  have := abs_le.1 (q (r.abs_spell N.shift N.top) (N.abs_over r (top := N.shift) (first := N.shift + N.top)))
  have := abs_le.1 (q (r'.abs_spell N.shift N.top) (N.abs_over r' (top := N.shift) (first := N.shift + N.top)))
  have Z := zero_of_le (z.2.sub z'.2) (by omega) (by omega)
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_left, sub_eq_zero] at Z
  have u := split_inj Z l l'
  have v := mul_left_cancel₀ (two_pow_pos (n - N.top)).ne' (sub_left_inj.1 (sub_left_inj.1 u.2))
  rw [v, ← T] at T'
  by_cases k < N.shift
  · exact r.inj r' u.1 (by omega) (by omega)
  by_cases k < N.shift + N.top
  · exact r.inj r' (first := N.shift) (n := N.top) (by omega) (by omega) (by omega)
  · exact N.over_inj r r' T' (add_left_cancel (T' ▸ v)) (by omega)
theorem Norm.inner_one [Dims] (ok : N.ok n) {share Format} (hs : ∀ x ∈ share, x.2.1 + x.2.2 ≤ 40 ∧ ∀ n ∈ Ex.names x.1, n.key ≠ "inner" ∧ n.key ≠ "inner/x") : (N.inner B i n share).One D Format := by
  intro W W' e he _ _ _ same0 h h' k hk'
  have sz := of_decide_eq_true ok
  have same (n : Nm) (m : n.key ≠ "inner" ∧ n.key ≠ "inner/x") : W' n = W n := same0 _ (by cases n; cases share <;> simp_all [Norm.inner, tab, cell])
  have same' : planes W' ⟨.cell, i, "inner" ++ "/scale"⟩ = planes W ⟨.cell, i, "inner" ++ "/scale"⟩ := by unfold planes; rw [same _ (by simp)]
  obtain ⟨r, z⟩ := tab_at h
  obtain ⟨r', z'⟩ := tab_at h'
  have T := N.clamps_top r (zero_append.1 z).1
  have T' := N.clamps_top r' (zero_append.1 z').1
  values [Norm.inner, tab, Norm.times, Norm.scale, same', same ⟨.cell, i, "middle"⟩ (by simp), Norm.val_past] at r z r' z' hk' T T' ⊢
  obtain ⟨_, _⟩ : N.top ≤ n - N.less ∧ n - N.less ≤ 14 := by omega
  generalize n - N.less = n at *
  have a := N.laid (by omega) r (f := N.shift) (by omega) (half_range N.less) (r.spell 0 N.shift) (N.abs_over r) T rfl
  have a' := N.laid (by omega) r' (f := N.shift) (by omega) (half_range N.less) (r'.spell 0 N.shift) (N.abs_over r') T' rfl
  have := abs_le.1 a.1
  have := abs_le.1 a'.1
  have Z := zero_of_le (z.2.1.sub z'.2.1) (by omega) (by omega)
  rw [sub_sub_sub_cancel_left, sub_eq_zero] at Z
  have c := a'.2.trans (Z ▸ a.2.symm)
  have u := split_inj Z (r.spell 0 N.shift) (r'.spell 0 N.shift)
  by_cases k < N.shift
  · exact r.inj r' u.1 (by omega) (by omega)
  by_cases k < N.shift + n
  · exact r.inj r' c (by omega) (by omega)
  by_cases k < N.shift + n + N.excess + 1
  · exact N.over_inj r r' (top := N.shift + (n - N.top)) (spell_congr fun j _ => r.inj r' c (by omega) (by omega)) (mul_left_cancel₀ (two_pow_pos (n - N.top)).ne' (by linarith [u.2])) (by omega)
  cases share with
  | none => simp at hk'; omega
  | some x =>
    have hs := hs x rfl
    values [Option.elim, c, x.1.val_congr e fun n m => same n (hs.2 n m)] at r z r' z' hk'
    have := r.spell (N.shift + n + N.excess + 1) (x.2.1 + x.2.2)
    have := r'.spell (N.shift + n + N.excess + 1) (x.2.1 + x.2.2)
    have := two_pow_le (n := x.2.1 + x.2.2) (m := 40) (by omega)
    have y := (z.2.2.2.sub z'.2.2.2).sub ((z.2.2.1.sub z'.2.2.1).mul_left (x.1.val W e))
    rw [sub_sub_sub_cancel_right _ _ (_ - (_ - 1)), mul_sub] at y
    have := zero_of_le y (by omega) (by omega)
    exact r.inj r' (first := N.shift + n + N.excess + 1) (n := x.2.1 + x.2.2) (by omega) (by omega) (by omega)
end KL.Ten
