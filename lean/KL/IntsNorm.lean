-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IntsNorm.lean: the norms are forced. Since m is not 0, the planes of m V bound V. -/
import KL.IntsLay
namespace KL.Ints
open Finset Function Spec Nemotron
variable {W W' : World} {e : Env} {B : Batch} {a s t i : ℕ} {N : Norm} {D : Data} {A : ℤ}

/-- A place on the row t of the slot s of the card a. -/
structure Here (B : Batch) (a s t : ℕ) (e : Env) : Prop where
  ok : Ok e
  card : e B.card = a
  slot : e B.slot = s
  row : row B e = t
theorem Here.update (h : Here B a s t e) (v : Var) {i} (hi : i ≤ v.top) (hv : 4 ≤ v.name := by simp) : Here B a s t (update e v i) :=
  ⟨h.ok.update hi, by rw [update_other (by simp; omega), h.card], by rw [update_other (by simp; omega), h.slot], by rw [row_update (by omega) (by omega)]; exact h.row⟩
theorem Here.move (h : Here B a s t e) {r} (hr : r < 32 * B.spans) : ∃ e, Here B a s r e :=
  ⟨Function.update (Function.update e B.span (r / 32)) pos (r % 32), (h.ok.update (by simp; omega)).update (by simp; omega), by simp [h.card], by simp [h.slot], by simp [Nemotron.row]; omega⟩
theorem Here.tok (h : Here B a s t e) (fs) : vals e (tok B fs) = a :: s :: t :: fs.map e := by rw [vals_tok, h.card, h.slot, h.row]
theorem Here.token (h : Here B a s t e) : vals e B.token = [a, s, t] := by simpa [Nemotron.tok, each] using h.tok []
theorem Here.sum (h : Here B a s t e) (v : Var) {x : Ex} {f : ℕ → ℤ} {n} (hn : v.top + 1 = n) (H : ∀ k < n, Here B a s t (Function.update e v k) → x.val W (Function.update e v k) = f k)
    (hv : 4 ≤ v.name := by simp) : (Ex.sum v x).val W e = ∑ k ∈ range n, f k :=
  hn ▸ sum_congr rfl fun k m => H k (hn ▸ mem_range.1 m) (h.update v (by simpa [Nat.lt_succ_iff] using m) hv)
/-- The values of expressions, for simp only. -/
macro "values" "[" l:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [zero_cons, zero_append, zero_nil, and_true, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_ofNat, Ex.val_one, Ex.val_zero, Ex.val_num, val_held, val_weight, val_wordOf, ixs_cell,
    bits_cell, val_pow2, val_is, val_beyond, Ex.val_upTo, Cell.val_plane, Cell.val_number, vals_cons, vals_nil, vals_each, vals_append, Ix.val_num, Ix.val_one, List.map_cons, List.map_nil, List.map_append,
    List.cons_append, List.nil_append, update_self, Placed.val_form, $l,*] $[$loc]?)

def Norm.sized (N : Norm) : Bool := 0 < N.width ∧ N.width ≤ 8192 ∧ N.root ≤ 55 ∧ N.m ≤ 40 ∧ N.spill ≤ 50 ∧ 0 ≤ N.target ∧ N.target ≤ 2 ^ 60 ∧
  0 < N.shift ∧ N.shift ≤ 41 ∧ N.top ≤ 14 ∧ N.excess ≤ 20 ∧ N.shift + (14 - N.top + N.excess) ≤ 56 ∧ N.floorBits ≤ 45
/-- For inputs up to A. -/
def Norm.ok (N : Norm) (A : ℤ) : Bool := N.sized ∧ 2 ^ N.m * A ≤ 2 ^ 128 - 2 ^ 120 ∧ (A ≤ 2 ^ 57 ∨ 2 ^ N.root ≤ N.target ∧ (N.floored → 2 ^ 48 ≤ N.target))
def Norm.Words (N : Norm) (w : Layer) : Prop := (0 ≤ word w ("words/" ++ N.name ++ "_eps") ∧ word w ("words/" ++ N.name ++ "_eps") ≤ 2 ^ 93) ∧
  (N.floored → 0 ≤ word w ("words/" ++ N.name ++ "_floor") ∧ word w ("words/" ++ N.name ++ "_floor") ≤ 2 ^ 48)
theorem Norm.laid (ok : N.sized) {b w f} (h : Bits b w) (hw : f + 14 ≤ w) {low E Z : ℤ} (hl : 0 ≤ low ∧ low < 2 ^ N.shift) (hE : |E| ≤ 2 ^ N.excess)
    (hT : spell b (f + (14 - N.top)) N.top = max 0 (min (spell b (f + (14 - N.top)) N.top + E) (2 ^ N.top - 1)))
    (hZ : Z = low + 2 ^ N.shift * (spell b f 14 + 2 ^ (14 - N.top) * E - 2 ^ 13 - 4)) :
    |Z| ≤ 2 ^ 57 ∧ spell b f 14 = clamp (Z / 2 ^ N.shift + 2 ^ 13 + 4) (14 - N.top) N.top := by
  simp only [Norm.sized, decide_eq_true_eq] at ok
  have c := spell_add (b := b) (first := f) (14 - N.top) N.top
  rw [Nat.sub_add_cancel (by omega)] at c
  constructor
  · have := h.spell f 14
    have p := two_pow_le (n := N.shift) (m := 41) (by omega)
    have q := abs_le.1 ((abs_mul_le (abs_of_pos (two_pow_pos N.shift)).le (abs_mul_le (abs_of_pos (two_pow_pos (14 - N.top))).le hE)).trans
      (show _ ≤ 2 ^ 56 by rw [← pow_add, ← pow_add]; exact two_pow_le (m := 56) (by omega)))
    have r := abs_le.1 (abs_mul_le ((abs_of_pos (two_pow_pos N.shift)).trans_le p) (y := spell b f 14 - 2 ^ 13 - 4) (B := 2 ^ 14) (by rw [abs_le]; omega))
    rw [hZ, abs_le]; constructor <;> linarith
  · rw [(floor_eq hZ hl.1 hl.2).1, clamp_eq (h.spell f (14 - N.top)) hT (by rw [c]; ring), c]
theorem Norm.words_forced (ok : N.ok A) (hw : N.Words (W.weights i)) (H : Here B a s t e) {key more} (h : (N.words B i key more).At W e) {V Z : ℕ → ℤ}
    (hV : ∀ c < N.width, W ⟨.cell, i, key⟩ [a, s, t, c] = V c ∧ |V c| ≤ A)
    (hZ : ∀ c < N.width, prime ∣ spell (planes W ⟨.cell, i, N.name ++ "/scale"⟩ [a, s, t]) 0 N.m * V c - Z c ∧ |Z c| ≤ 2 ^ 57) :
    ((N.divisor B i).val W e = N.length (W.weights i) V ∧ |N.length (W.weights i) V| ≤ 2 ^ 56) ∧ ∀ c < N.width, Z c = N.target / N.length (W.weights i) V * V c := by
  simp only [Norm.ok, Norm.sized, decide_eq_true_eq] at ok
  have r := h.bitsOf (.head _)
  have b := h.bitsOf (.tail _ (.head _))
  have z : Zero _ W e := h.zero
  have sq := H.sum (W := W) N.channel (x := held i key (tok B [N.channel]) * held i key (tok B [N.channel])) (f := fun c => V c * V c) (n := N.width) (by simp; omega)
    fun c m H => by values [H.tok, (hV c m).1]
  values [Norm.words, Norm.times, sq, Norm.roots, Norm.scale, H.tok] at r b z
  obtain ⟨z1, z2, z3, z4, z5⟩ := z
  have p := two_pow_le (n := N.root) (m := 55) (by omega)
  have r0 := r.spell 0 N.root
  have L : (N.divisor B i).val W e = max (spell (planes W ⟨.cell, i, N.name ++ "/length"⟩ [a, s, t]) 0 N.root + 1)
      (if N.floored then word (W.weights i) ("words/" ++ N.name ++ "_floor") else 0) := by
    by_cases f : N.floored
    · values [f, if_true, Norm.divisor, Norm.short, Norm.roots, H.tok] at r z5 ⊢
      have := hw.2 f
      have := r.spell (3 * N.root + 2) N.floorBits
      have := two_pow_le (n := N.floorBits) (m := 45) (by omega)
      have := r.spell (3 * N.root + 2 + N.floorBits) N.root
      have := never (A := 2 ^ 45) (B := 2 ^ 55) z5.1 (by rw [abs_le]; omega) (by rw [abs_le]; omega)
      have := zero_of_le z5.2 (by omega) (by omega)
      omega
    · values [f, Bool.false_eq_true, if_false, Norm.divisor, Norm.short, Norm.roots, H.tok]
      omega
  have L' : (N.divisor B i).val W e ≤ 2 ^ 56 ∧ (A ≤ 2 ^ 57 ∨ (N.divisor B i).val W e ≤ N.target) := by
    rw [L]; split_ifs with f
    · have := hw.2 f; have := ok.2.2.imp_right (And.imp_right (· f)); omega
    · omega
  have m0 := b.spell 0 N.m
  have := b.spell N.m N.root
  have := b.spell (N.m + N.root) N.root
  have := r.spell N.root (N.root + 1)
  have := r.spell (2 * N.root + 1) (N.root + 1)
  have p' := two_pow_le (n := N.m) (m := 40) (by omega)
  have hm := b.abs_spell 0 N.m
  have mL := abs_le.1 (abs_mul_le (hm.trans p') (y := (N.divisor B i).val W e) (B := 2 ^ 56) (by rw [abs_le]; omega))
  have z2 := zero_of_le z2 (by omega) (by omega)
  have z3 := zero_of_le z3 (by omega) (by omega)
  have z4 := zero_of_le z4 (by omega) (by omega)
  generalize spell _ 0 N.m = m at *
  have fl := (floor_eq (x := N.target) (q := m) (d := (N.divisor B i).val W e) (r := N.target - m * (N.divisor B i).val W e) (by ring) (by omega) (by omega)).1
  have eZ (c) (hc : c < N.width) : Z c = m * V c := by
    have := abs_le.1 (abs_mul_le hm (hV c hc).2)
    have := abs_le.1 (hZ c hc).2
    have := zero_of_small (hZ c hc).1 (by rw [abs_lt, prime_val]; omega)
    omega
  have bV (c) (hc : c < N.width) : |V c| ≤ 2 ^ 57 := by
    rcases L'.2 with l | l
    · exact (hV c hc).2.trans l
    · have : m ≠ 0 := by rintro rfl; omega
      have := (hZ c hc).2
      rw [eZ c hc, abs_mul, abs_of_nonneg (by omega)] at this
      exact (le_mul_of_one_le_left (abs_nonneg _) (by omega)).trans this
  have := abs_le.1 (abs_sum_le fun c hc => abs_mul_le (bV c hc) (bV c hc))
  have := abs_le.1 (abs_mul_le ((r.abs_spell 0 N.root).trans p) ((r.abs_spell 0 N.root).trans p))
  have := hw.1
  have z1 := zero_of_small z1 (by rw [abs_lt, prime_val]; omega)
  have len : N.length (W.weights i) V = (N.divisor B i).val W e := by
    rw [L, Norm.length, sqrt_eq (by linarith) r0.1 (s := spell _ N.root (N.root + 1)) (by omega) (by omega)]
  rw [len, fl]
  exact ⟨⟨rfl, by rw [abs_le]; omega⟩, eZ⟩

theorem abs_sixteenths {b w f} (h : Bits b w) (hw : f + 14 ≤ w := by omega) : |sixteenths (spell b f 14)| ≤ 2 ^ 14 + 7 := by
  have := h.spell f 14; rw [sixteenths, abs_le]; omega
/-- The world holds the row X of the stream after layer i. -/
structure Norm.Carried (N : Norm) (W : World) (i a s t : ℕ) (X : Row) : Prop where
  bits : ∀ c < N.width, Bits (planes W ⟨.cell, i, "stream"⟩ [a, s, t, c]) 14
  code : ∀ c < N.width, X.code c = spell (planes W ⟨.cell, i, "stream"⟩ [a, s, t, c]) 0 14
  x : ∀ c < N.width, W ⟨.cell, i, "stream/x"⟩ [a, s, t, c] = sixteenths (X.code c)
  carry : W ⟨.cell, i, "carry"⟩ [a, s, t] = X.carry ∧ |X.carry| ≤ 2 ^ 24
  capped : ∑ k ∈ range N.spill, planes W ⟨.cell, i, N.name ++ "/scale"⟩ [a, s, t] (N.m + 2 * N.root + 56 + k) = X.capped ∧ 0 ≤ X.capped ∧ X.capped ≤ 50
theorem Norm.outer_forced (ok : N.ok A) (hW : Based D W) (hw : N.Words (W.weights i)) (hg : |word (W.weights i) "words/gain"| ≤ 2 ^ 47) (H : Here B a s t e) {key}
    (h : (N.outer B i key).Hold W) {V : ℕ → ℤ} (hV : ∀ c < N.width, W ⟨.cell, i, key⟩ [a, s, t, c] = V c ∧ |V c| ≤ A) : N.Carried W i a s t (N.row (W.weights i) V) := by
  have sz := (of_decide_eq_true ok).1
  have sz' := of_decide_eq_true sz
  have entry (c) (hc : c < N.width) : ∃ Z, (prime ∣ spell (planes W ⟨.cell, i, N.name ++ "/scale"⟩ [a, s, t]) 0 N.m * V c - Z ∧ |Z| ≤ 2 ^ 57) ∧
      Bits (planes W ⟨.cell, i, "stream"⟩ [a, s, t, c]) 14 ∧ W ⟨.cell, i, "stream/x"⟩ [a, s, t, c] = sixteenths (spell (planes W ⟨.cell, i, "stream"⟩ [a, s, t, c]) 0 14) ∧
      spell (planes W ⟨.cell, i, "stream"⟩ [a, s, t, c]) 0 14 = clamp (Z / 2 ^ N.shift + 2 ^ 13 + 4) (14 - N.top) N.top := by
    have H := H.update N.channel (i := c) (by simp; omega)
    have h3 := (h _ H.ok).of_all (.tail _ (.tail _ (.head _)))
    have b := h3.bitsOf (.head _)
    have y : Zero _ W _ := h3.zero
    obtain ⟨r, z⟩ := tab_at ((h _ H.ok).of_all (.tail _ (.head _)))
    have T := clamp_top r (zero_append.1 z).1
    values [Norm.times, Norm.scale, Norm.stream, Norm.x, H.tok, (hV c hc).1] at b y r z T
    have x := eq_of_small y.2.2.2.1 (hW.small ..) ((abs_sixteenths b).trans (by norm_num))
    have := b.spell (14 - N.top) N.top
    have := r.spell N.shift N.top
    have := two_pow_le (n := N.top) (m := 14) (by omega)
    have top := sub_eq_zero.1 (zero_of_le y.2.2.2.2 (by omega) (by omega))
    rw [top, ← zero_add (14 - N.top)] at T
    have := N.laid sz b (f := 0) le_rfl (r.spell 0 N.shift) (abs_signed r) T rfl
    refine ⟨_, ⟨?_, this.1⟩, b, x, this.2⟩
    have split := spell_add (b := planes W ⟨.cell, i, "stream"⟩ [a, s, t, c]) (first := 0) (14 - N.top) N.top
    rw [Nat.sub_add_cancel (by omega), zero_add] at split
    convert z.2 using 1
    rw [split, top]; ring
  choose! Z hZ using entry
  have h1 := (h _ H.ok).of_all (.head _)
  obtain ⟨⟨L, L'⟩, eZ⟩ := N.words_forced ok hw H h1 hV fun c m => (hZ c m).1
  have code (c) (m) : (N.row (W.weights i) V).code c = _ := ((hZ c m).2.2.2.trans (by rw [eZ c m]; rfl)).symm
  have b := h1.bitsOf (.tail _ (.head _))
  have y : Zero _ W _ := ((h _ H.ok).of_all (.tail _ (.tail _ (.head _)))).zero
  values [Norm.scale, H.tok, L] at b y
  have := b.spell (N.m + 2 * N.root) 32
  have := b.spell (N.m + 2 * N.root + 32) 24
  have := b.spell (N.m + 2 * N.root + 56) N.spill
  have := two_pow_le (n := N.spill) (m := 50) (by omega)
  have := abs_le.1 (abs_mul_le hg L')
  have := never (A := 2 ^ 50) (B := 2 ^ 24) y.1 (by rw [abs_le]; omega) (by rw [abs_le]; omega)
  have := zero_of_le y.2.1 (by omega) (by omega)
  have := eq_of_small y.2.2.1 (hW.small ..) (by rw [abs_le]; omega)
  have := (bit_bits (spell (planes W ⟨.cell, i, N.name ++ "/scale"⟩ [a, s, t]) (N.m + 2 * N.root + 56) N.spill) N.spill).sum
  refine ⟨fun c m => (hZ c m).2.1, code, fun c m => code c m ▸ (hZ c m).2.2.1, by simp only [Norm.row, round, abs_le]; omega, ?_⟩
  simp only [Norm.row]
  rw [show round _ 32 - _ = spell (planes W ⟨.cell, i, N.name ++ "/scale"⟩ [a, s, t]) (N.m + 2 * N.root + 56) N.spill by simp only [round]; omega]
  exact ⟨sum_congr rfl fun k m => b.bit_spell (mem_range.1 m), by omega⟩
theorem Norm.inner_forced (ok : N.ok A) (hw : N.Words (W.weights i)) (H : Here B a s t e) {share} (h1 : (N.words B i "middle" 0).Hold W) (h : (N.inner B i share).own.Hold W)
    {V : ℕ → ℤ} (hV : ∀ c < N.width, W ⟨.cell, i, "middle"⟩ [a, s, t, c] = V c ∧ |V c| ≤ A) :
    ∀ c < N.width, Bits (planes W ⟨.cell, i, "inner"⟩ [a, s, t, c]) (N.shift + 14) ∧ N.code (W.weights i) V c = spell (planes W ⟨.cell, i, "inner"⟩ [a, s, t, c]) N.shift 14 := by
  have sz := (of_decide_eq_true ok).1
  have sz' := of_decide_eq_true sz
  have entry (c) (hc : c < N.width) : ∃ Z, (prime ∣ spell (planes W ⟨.cell, i, N.name ++ "/scale"⟩ [a, s, t]) 0 N.m * V c - Z ∧ |Z| ≤ 2 ^ 57) ∧
      Bits (planes W ⟨.cell, i, "inner"⟩ [a, s, t, c]) (N.shift + 14) ∧
      spell (planes W ⟨.cell, i, "inner"⟩ [a, s, t, c]) N.shift 14 = clamp (Z / 2 ^ N.shift + 2 ^ 13 + 4) (14 - N.top) N.top := by
    have H := H.update N.channel (i := c) (by simp; omega)
    obtain ⟨r, z⟩ := tab_at (h _ H.ok)
    have T := clamp_top r (zero_append.1 z).1
    values [Norm.times, Norm.scale, Norm.table, H.tok, (hV c hc).1] at r z T
    have := N.laid sz r (f := N.shift) (by omega) (r.spell 0 N.shift) (abs_signed r) T rfl
    exact ⟨_, ⟨z.2.1, this.1⟩, fun k m => r k (by omega), this.2⟩
  choose! Z hZ using entry
  obtain ⟨-, eZ⟩ := N.words_forced ok hw H (h1 _ H.ok) hV fun c m => (hZ c m).1
  exact fun c m => ⟨(hZ c m).2.1, ((hZ c m).2.2.trans (by rw [eZ c m]; rfl)).symm⟩
theorem Norm.routed_forced (hW : Based D W) (H : Here B a s t e) {share} (h : (N.inner B i (some share)).own.At W e) (hS : |share.val W e| ≤ 2 ^ 20) {code}
    (hc : code = spell (planes W ⟨.cell, i, "inner"⟩ [a, s, t, e N.channel]) N.shift 14) : (W ⟨.cell, i, "inner/x"⟩ [a, s, t, e N.channel] = sixteenths code ∧ |sixteenths code| ≤ 2 ^ 14 + 7) ∧
    ∀ k < 11, planes W ⟨.cell, i, "inner"⟩ [a, s, t, e N.channel] (N.shift + 14 + N.excess + 1 + 15 + k) = bit (round (share.val W e * sixteenths code) 15 + 1024) k := by
  obtain ⟨r, z⟩ := tab_at h
  values [Norm.table, Norm.innerX, H.tok, Option.elim, ← hc] at r z
  have x' := hc ▸ abs_sixteenths r (f := N.shift)
  have x : _ = sixteenths code := eq_of_small z.2.2.1 (hW.small ..) (x'.trans (by norm_num))
  refine ⟨⟨x, x'⟩, fun k m => ?_⟩
  have := abs_le.1 (abs_mul_le hS x')
  have := r.spell (N.shift + 14 + N.excess + 1) 26
  have := zero_of_le (x ▸ z.2.2.2) (by omega) (by omega)
  rw [add_assoc, r.bit_spell (n := 26) (by omega), ← bit_div]
  congr 1; simp only [round]; omega

theorem split_inj {l l' q q' d : ℤ} (h : l' + d * q' = l + d * q) (h0 : 0 ≤ l ∧ l < d) (h1 : 0 ≤ l' ∧ l' < d) : l' = l ∧ q' = q := by
  have := floor_eq h h0.1 h0.2; have := floor_eq (x := l' + d * q') rfl h1.1 h1.2; omega
theorem Norm.rest_one (sz : N.sized) {key Format} (hk : key ≠ "stream/rest" ∧ N.name ++ "/scale" ≠ "stream/rest") : (N.rest B i key).One D Format := by
  intro W W' e he _ _ _ same h h' k hk'
  have sz' := of_decide_eq_true sz
  have same (key) (m : key ≠ "stream/rest") : W' ⟨.cell, i, key⟩ = W ⟨.cell, i, key⟩ := same _ (by simpa [Norm.rest, tab, cell] using m)
  have same' (key) (m : key ≠ "stream/rest") : planes W' ⟨.cell, i, key⟩ = planes W ⟨.cell, i, key⟩ := by unfold planes; rw [same key m]
  obtain ⟨r, z⟩ := tab_at h
  obtain ⟨r', z'⟩ := tab_at h'
  have T := clamp_top r (zero_append.1 z).1
  have T' := clamp_top r' (zero_append.1 z').1
  values [Norm.rest, tab, Norm.times, Norm.scale, Norm.stream, same _ hk.1, same' _ hk.2, same' "stream" (by decide)] at r z r' z' T T' hk' ⊢
  have := r.spell N.shift N.top
  have := r'.spell N.shift N.top
  have := two_pow_le (n := N.top) (m := 14) (by omega)
  have l := r.spell 0 N.shift
  have l' := r'.spell 0 N.shift
  have p := two_pow_le (n := N.shift) (m := 41) (by omega)
  have q {T E : ℤ} (hT : |T| ≤ 2 ^ N.top) (hE : |E| ≤ 2 ^ N.excess) : |2 ^ N.shift * (2 ^ (14 - N.top) * (T + E) - 2 ^ 13 - 4)| ≤ 2 ^ 41 * 2 ^ 36 := abs_mul_le ((abs_of_pos (two_pow_pos _)).trans_le p) (by
    have := abs_le.1 (abs_mul_le ((abs_of_pos (two_pow_pos _)).trans_le (two_pow_le (Nat.sub_le 14 N.top))) ((abs_add_le _ _).trans (add_le_add (hT.trans (two_pow_le (m := 20) (by omega))) (hE.trans (two_pow_le (m := 20) (by omega))))))
    rw [abs_le]; omega)
  have := abs_le.1 (q (r.abs_spell N.shift N.top) (abs_signed r (first := N.shift + N.top)))
  have := abs_le.1 (q (r'.abs_spell N.shift N.top) (abs_signed r' (first := N.shift + N.top)))
  have Z := zero_of_le (z.2.sub z'.2) (by omega) (by omega)
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_left, sub_eq_zero] at Z
  have u := split_inj Z l l'
  have v := mul_left_cancel₀ (two_pow_pos (14 - N.top)).ne' (sub_left_inj.1 (sub_left_inj.1 u.2))
  rw [v, ← T] at T'
  by_cases k < N.shift
  · exact r.inj r' u.1 (by omega) (by omega)
  by_cases k < N.shift + N.top
  · exact r.inj r' (first := N.shift) (n := N.top) (by omega) (by omega) (by omega)
  · exact signed_inj r r' (add_left_cancel (T' ▸ v)) (by omega) (by omega)
theorem Norm.inner_one (sz : N.sized) {share Format} (hk : N.name = "inner") (hs : ∀ x ∈ share, ∀ n ∈ Ex.names x, n.key ≠ "inner" ∧ n.key ≠ "inner/x") : (N.inner B i share).One D Format := by
  intro W W' e he _ _ _ same0 h h' k hk'
  have sz' := of_decide_eq_true sz
  have same (n : Nm) (m : n.key ≠ "inner" ∧ n.key ≠ "inner/x") : W' n = W n := same0 _ (by cases n; cases share <;> simp_all [Norm.inner, Norm.table, tab, cell])
  have same' : planes W' ⟨.cell, i, N.name ++ "/scale"⟩ = planes W ⟨.cell, i, N.name ++ "/scale"⟩ := by unfold planes; rw [same _ (by simp [hk])]
  obtain ⟨r, z⟩ := tab_at h
  obtain ⟨r', z'⟩ := tab_at h'
  have T := clamp_top r (zero_append.1 z).1
  have T' := clamp_top r' (zero_append.1 z').1
  values [Norm.inner, tab, Norm.times, Norm.scale, Norm.table, same', same ⟨.cell, i, "middle"⟩ (by simp)] at r z r' z' hk' T T' ⊢
  have a := N.laid sz r (f := N.shift) (by omega) (r.spell 0 N.shift) (abs_signed r) T rfl
  have a' := N.laid sz r' (f := N.shift) (by omega) (r'.spell 0 N.shift) (abs_signed r') T' rfl
  have := abs_le.1 a.1
  have := abs_le.1 a'.1
  have Z := zero_of_le (z.2.1.sub z'.2.1) (by omega) (by omega)
  rw [sub_sub_sub_cancel_left, sub_eq_zero] at Z
  have c := a'.2.trans (Z ▸ a.2.symm)
  have u := split_inj Z (r.spell 0 N.shift) (r'.spell 0 N.shift)
  by_cases k < N.shift
  · exact r.inj r' u.1 (by omega) (by omega)
  by_cases k < N.shift + 14
  · exact r.inj r' c (by omega) (by omega)
  by_cases k < N.shift + 14 + N.excess + 1
  · exact signed_inj r r' (mul_left_cancel₀ (two_pow_pos (14 - N.top)).ne' (by linarith [u.2])) (by omega) (by omega)
  cases share with
  | none => simp at hk'; omega
  | some x =>
    values [Option.elim, c, x.val_congr e fun n m => same n (hs x rfl n m)] at r z r' z' hk'
    have := r.spell (N.shift + 14 + N.excess + 1) 26
    have := r'.spell (N.shift + 14 + N.excess + 1) 26
    have y := (z.2.2.2.sub z'.2.2.2).sub ((z.2.2.1.sub z'.2.2.1).mul_left (x.val W e))
    rw [sub_sub_sub_cancel_right _ _ (_ - 7), mul_sub] at y
    have := zero_of_le y (by omega) (by omega)
    exact r.inj r' (first := N.shift + 14 + N.excess + 1) (n := 26) (by omega) (by omega) (by omega)
end KL.Ints
