-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IntsLay.lean: clamps, codes and curves lay an integer in one way. -/
import KL.IntsRules
namespace KL.Ints
open Finset Function Spec Nemotron
variable {W W' : World} {e : Env} {t : Cell} {w : ℕ}

def planes (W : World) (n : Nm) (l : List ℕ) (k : ℕ) : ℤ := W n (k :: l)
@[simp] theorem bits_cell (i key ixs) : (cell i key ixs).bits W e = planes W ⟨.cell, i, key⟩ (vals e ixs) := rfl
@[simp] theorem ixs_cell (i key ixs) : (cell i key ixs).ixs = ixs := rfl
@[simp] theorem val_held (i key ixs) : (held i key ixs).val W e = W ⟨.cell, i, key⟩ (vals e ixs) := rfl
@[simp] theorem val_weight (i key ixs) : (weight i key ixs).val W e = W.weights i key (vals e ixs) := rfl
@[simp] theorem val_wordOf (i key) : (wordOf i key).val W e = word (W.weights i) key := by simp [wordOf, word]
@[simp] theorem val_pow2 (n) : (pow2 n).val W e = 2 ^ n := rfl
@[simp] theorem val_is (v n) : (is v n).val W e = if e v = n then 1 else 0 := by simp [is]
def Zero (l : List Ex) (W : World) (e : Env) : Prop := ∀ a ∈ l, prime ∣ a.val W e
@[simp] theorem zero_nil : Zero [] W e := by simp [Zero]
@[simp] theorem zero_cons {a l} : Zero (a :: l) W e ↔ prime ∣ a.val W e ∧ Zero l W e := by simp [Zero]
@[simp] theorem zero_append {k l} : Zero (k ++ l) W e ↔ Zero k W e ∧ Zero l W e := by simp [Zero, or_imp, forall_and]
theorem tab_at {n inner zero within} (h : (tab t n inner zero within).own.At W e) : Bits (t.bits W e) n ∧ Zero zero W e := ⟨h.bitsOf (.head _), h.zero⟩
theorem whole_at {R : Rules} (h : R.At W e) {i key ixs} (m : whole i key ixs ∈ R.within) : |W ⟨.cell, i, key⟩ (vals e ixs)| ≤ 2 ^ 94 := abs_le.2 (h.within _ m)
theorem round_eq {x q : ℤ} {b first n} (h : Bits b w) (hx : 2 ^ n * q = x + 2 ^ (n - 1) - spell b first n) (hw : first + n ≤ w := by omega) : q = round x n :=
  (h.floor (first := first) (by linarith) hw).symm

/-! ## Clamps -/
def signed (b : ℕ → ℤ) (first n : ℕ) : ℤ := spell b first (n + 1) - 2 ^ (n + 1) * b (first + n)
@[simp] theorem val_beyond (first n) : (beyond t first n).val W e = signed (t.bits W e) first n := by simp [beyond, signed]
theorem signed_inj {b b' first n k} (h : Bits b w) (h' : Bits b' w) (hx : signed b' first n = signed b first n) (h1 : first ≤ k) (h2 : k < first + n + 1)
    (hw : first + n + 1 ≤ w := by omega) : b' k = b k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [h.bit (n := n + 1) (x := signed b first n) (y := -b (first + n)) (by simp [signed, sub_eq_add_neg]) (by omega),
    h'.bit (n := n + 1) (x := signed b' first n) (y := -b' (first + n)) (by simp [signed, sub_eq_add_neg]) (by omega), hx]
theorem abs_signed {b first n} (h : Bits b w) (hw : first + n + 1 ≤ w := by omega) : |signed b first n| ≤ 2 ^ n := by
  have := h.spell first n
  rcases h (first + n) (by omega) with h | h <;> rw [signed, spell_succ, h, pow_succ, abs_le] <;> omega
theorem clamp_top {top bits first n} (h : Bits (t.bits W e) w) (z : Zero (clampRules t top bits first n) W e)
    (hw : top + bits ≤ w ∧ first + n + 1 ≤ w ∧ bits ≤ 20 ∧ n ≤ 20 := by omega) :
    spell (t.bits W e) top bits = max 0 (min (spell (t.bits W e) top bits + signed (t.bits W e) first n) (2 ^ bits - 1)) := by
  simp only [clampRules, zero_cons, Ex.val_mul, Ex.val_sub, Cell.val_plane, Cell.val_number, Ex.val_num] at z
  have a := h.spell top bits
  have b := h.spell first n
  have := two_pow_le hw.2.2.1
  have := two_pow_le hw.2.2.2
  rw [signed, spell_succ, pow_succ]
  rcases h (first + n) (by omega) with s | s <;> rw [s] at z ⊢
  · have := never (A := 2 ^ 20) (B := 2 ^ 20) z.2.1 (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    omega
  · have := never (A := 2 ^ 20) (B := 2 ^ 20) z.1 (by norm_num) (by rw [abs_le]; omega)
    omega
theorem clamp_eq {low T E y : ℤ} {n top} (h0 : 0 ≤ low ∧ low < 2 ^ n) (h : T = max 0 (min (T + E) (2 ^ top - 1))) (hy : y = low + 2 ^ n * T + 2 ^ n * E) :
    clamp y n top = low + 2 ^ n * T := by
  have := floor_eq (x := y) (q := T + E) (by rw [hy]; ring) h0.1 h0.2
  rw [clamp, this.1, this.2, ← h]
theorem clamp_range (y : ℤ) (n top) : 0 ≤ clamp y n top ∧ clamp y n top < 2 ^ (n + top) := by
  have := Int.emod_nonneg y (two_pow_pos n).ne'
  have := Int.emod_lt_of_pos y (two_pow_pos n)
  have := two_pow_pos top
  have := two_pow_pos n
  rw [clamp, pow_add]
  generalize hm : max 0 (min (y / 2 ^ n) (2 ^ top - 1)) = m
  have : 0 ≤ m ∧ m ≤ 2 ^ top - 1 := by omega
  constructor <;> nlinarith

/-! ## Codes -/
def Code.ok (code : Code) : Bool := ∀ q ∈ code, q.2.length = 11 ∧ -128 ≤ q.1 + (q.2.map (min 0)).sum ∧ q.1 + (q.2.map (max 0)).sum ≤ 128
theorem fine_ok : codeFine.ok := by decide
theorem finest_ok : codeFinest.ok := by decide
theorem Code.abs_feature {code : Code} (ok : code.ok) (n : ℤ) {j} (hj : j < code.length) : |code.feature n j| ≤ 128 := by
  have := of_decide_eq_true ok (code.getD j default) (by simp [hj])
  have := weigh_le (bit_bits n 11) (first := 0) (code.getD j default).2 (by omega)
  rw [Code.feature, abs_le]; omega
theorem Code.val_rule {code : Code} (ok : code.ok) {f first} {n : ℤ} (hf : e f < code.length) (h : ∀ k < 11, t.bits W e (first + k) = bit n k) :
    (code.rule f t first).val W e = code.feature n (e f) := by
  have := of_decide_eq_true ok (code.getD (e f) default) (by simp [hf])
  simp only [Code.rule, Ex.val_upTo, Ex.val_mul, val_is, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, hf, if_true, Ex.val_add, Ex.val_num, Cell.val_form, Code.feature]
  rw [weigh_congr (b' := bit n) (first' := 0) _ fun k hk => by rw [h k (by omega), zero_add]]

/-! ## Curves -/
def Plane.under (low n : ℕ) : Plane → Bool | .low i => i < low | .gate i => i < n | _ => true
def Form.size (f : Form) : ℤ := |f.1| + (f.2.map fun q => |q.2|).sum
def Form.reads (f : Form) (low n : ℕ) : Bool := f.2.all (·.1.under low n)
def Curve.ok (c : Curve) : Bool := ∀ n < c.gates.length, (c.gates.getD n default).reads c.low n ∧ (c.gates.getD n default).size ≤ 1000
theorem exp_ok : exp.ok := by decide +kernel
theorem sigmoid_ok : sigmoid.ok := by decide +kernel
theorem Form.congr {f : Form} {p p' low n} (r : f.reads low n) (h : ∀ q, q.under low n → p q = p' q) : f.val p = f.val p' :=
  congrArg (f.1 + List.sum ·) (List.map_congr_left fun q m => by rw [h _ (List.all_eq_true.1 r q m)])
theorem Form.abs_val {f : Form} {p low n} (r : f.reads low n) (h : ∀ q, q.under low n → p q = 0 ∨ p q = 1) : |f.val p| ≤ f.size := by
  refine abs_add_le' le_rfl ?_
  have := List.all_eq_true.1 r
  generalize f.2 = l at *
  induction l with
  | nil => simp
  | cons q l ih => exact abs_add_le' (by rcases h _ (this q (by simp)) with h | h <;> simp [h]) (ih fun q m => this q (by simp [m]))
variable {c : Placed}
@[simp] theorem Placed.val_form (f) : (c.form t f).val W e = f.val fun p => t.bits W e (c.place p) := by simp [Placed.form, Form.val, comp_def]
theorem Placed.place_lt {p : Plane} {n} (h : p.under c.low n) (hn : n ≤ c.gates.length) : c.place p < c.last := by
  cases p <;> simp only [Plane.under, decide_eq_true_eq, place, last] at * <;> omega
theorem Placed.abs_form (h : Bits (t.bits W e) w) (hw : c.last ≤ w) {f : Form} {n} (r : f.reads c.low n) (hn : n ≤ c.gates.length) :
    |f.val fun p => t.bits W e (c.place p)| ≤ f.size := Form.abs_val r fun _ q => h _ ((place_lt q hn).trans_le hw)
theorem Placed.abs_argument (h : Bits (t.bits W e) w) (hw : c.last ≤ w) {n} (hn : c.far ≤ n ∧ c.under ≤ n) :
    |(c.argument t).val W e + c.offset| ≤ 2 ^ c.low + 2 ^ c.low * 2 ^ n := by
  simp only [last, place] at hw
  simp only [argument, overOf, underOf, place, Ex.val_sub, Ex.val_add, Ex.val_mul, val_pow2, Cell.val_number, Cell.val_plane, Ex.val_num, sub_add_cancel]
  refine abs_add_le' (h.abs_spell _ _) (abs_mul_le (abs_of_pos (two_pow_pos _)).le ?_)
  have := h.spell (c.first + c.low + 2) c.far
  have := h.spell (c.first + c.low + 2 + c.far) c.under
  have := h.le (k := c.first + c.low) (by omega)
  have := h.le (k := c.first + c.low + 1) (by omega)
  have := two_pow_le hn.1
  have := two_pow_le hn.2
  rw [abs_le]; omega
theorem Placed.lays (ok : c.ok) (h : Bits (t.bits W e) w) (hw : c.last ≤ w) (hn : c.far ≤ 60 ∧ c.under ≤ 60) (z : Zero (c.rules t) W e) {x}
    (hx : x = (c.argument t).val W e + c.offset) : (c.overOf t).val W e = max (x / 2 ^ c.low - 1) 0 ∧ (c.underOf t).val W e = max (-(x / 2 ^ c.low) - 1) 0 ∧
    ∀ p : Plane, p.under c.low c.gates.length → t.bits W e (c.place p) = c.plane x (c.gate x c.gates.length) p := by
  have hw' := hw
  simp only [last, place] at hw'
  simp only [argument, place, Ex.val_sub, Ex.val_add, Ex.val_mul, val_pow2, Cell.val_number, Cell.val_plane, Ex.val_num, sub_add_cancel] at hx
  simp only [rules, zero_append, zero_cons, Ex.val_sub, Ex.val_mul, Ex.val_one, Cell.val_plane] at z
  obtain ⟨⟨⟨z1, z2, -⟩, z3⟩, z4⟩ := z
  simp only [place] at z1 z2
  have z3 : prime ∣ (1 - t.bits W e (c.first + c.low + 1)) * (c.underOf t).val W e := by
    split_ifs at z3 with u
    · simp [underOf, u]
    · simpa [place] using z3
  have o : 0 ≤ (c.overOf t).val W e ∧ (c.overOf t).val W e < 2 ^ c.far := by simpa [overOf] using h.spell (c.first + c.low + 2) c.far
  have u : 0 ≤ (c.underOf t).val W e ∧ (c.underOf t).val W e < 2 ^ c.under := by simpa [underOf] using h.spell (c.first + c.low + 2 + c.far) c.under
  have := h.le (k := c.first + c.low) (by omega)
  have := h.le (k := c.first + c.low + 1) (by omega)
  have := two_pow_le hn.1
  have := two_pow_le hn.2
  have := never (A := 1) (B := 1) z1 (by rw [abs_le]; omega) (by rw [abs_le]; omega)
  have := never (A := 1) (B := 2 ^ 60) z2 (by rw [abs_le]; omega) (by rw [abs_le]; omega)
  have := never (A := 1) (B := 2 ^ 60) z3 (by rw [abs_le]; omega) (by rw [abs_le]; omega)
  have win := h.floor hx
  refine ⟨by omega, by omega, ?_⟩
  have base (n) (g : ℕ → ℤ) (hg : ∀ i < n, t.bits W e (c.place (.gate i)) = g i) (p : Plane) (hp : p.under c.low n) : t.bits W e (c.place p) = c.plane x g p := by
    cases p with
    | low i => exact h.bit hx (by simpa [Plane.under] using hp)
    | above => simp only [place, Curve.plane]; omega
    | below => simp only [place, Curve.plane]; omega
    | gate i => exact hg i (by simpa [Plane.under] using hp)
  suffices ∀ n ≤ c.gates.length, ∀ i < n, t.bits W e (c.place (.gate i)) = c.gate x n i from base _ _ (this _ le_rfl)
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    intro hn i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [Curve.gate, update_of_ne hi.ne, ih (by omega) i hi]
    · have k := of_decide_eq_true ok i hn
      have s := abs_le.1 (abs_form h hw k.1 (by omega))
      have z := z4 _ (List.mem_map.2 ⟨i, List.mem_range.2 hn, rfl⟩)
      simp only [Ex.val_sub, Ex.val_mul, Ex.val_one, Cell.val_plane, val_form, Ex.val_ofNat] at z
      have := h.le (k := c.place (.gate i)) (by simp only [place]; omega)
      have := never (A := 2000) (B := 2000) z (by rw [abs_le]; omega) (by rw [abs_le]; omega)
      rw [Curve.gate, update_self, ← Form.congr k.1 (base i _ (ih (by omega)))]
      omega
theorem Placed.value (ok : c.ok) (h : Bits (t.bits W e) w) (hw : c.last ≤ w) (hn : c.far ≤ 60 ∧ c.under ≤ 60) (z : Zero (c.rules t) W e) {f : Form}
    (r : f.reads c.low c.gates.length) : (f.val fun p => t.bits W e (c.place p)) = c.toCurve.value f ((c.argument t).val W e) :=
  Form.congr r (lays ok h hw hn z rfl).2.2
theorem Placed.one (ok : c.ok) (h : Bits (t.bits W e) w) (h' : Bits (t.bits W' e) w) (hw : c.last ≤ w) (hn : c.far ≤ 60 ∧ c.under ≤ 60) (z : Zero (c.rules t) W e)
    (z' : Zero (c.rules t) W' e) (hx : (c.argument t).val W' e = (c.argument t).val W e) {k} (h1 : c.first ≤ k) (h2 : k < c.last) : t.bits W' e k = t.bits W e k := by
  obtain ⟨a, b, d⟩ := lays ok h hw hn z rfl
  obtain ⟨a', b', d'⟩ := lays ok h' hw hn z' (congrArg (· + c.offset) hx.symm)
  have same (p : Plane) (hp) : t.bits W' e (c.place p) = t.bits W e (c.place p) := (d' p hp).trans (d p hp).symm
  have a := a'.trans a.symm
  have b := b'.trans b.symm
  simp only [overOf, underOf, Cell.val_number, last, place] at a b hw h2
  by_cases k < c.first + c.low
  · simpa [place, h1] using same (.low (k - c.first)) (by simp [Plane.under]; omega)
  by_cases q : k = c.first + c.low
  · exact q ▸ same .above rfl
  by_cases q : k = c.first + c.low + 1
  · exact q ▸ same .below rfl
  by_cases k < c.first + c.low + 2 + c.far
  · exact h.inj h' a (by omega) (by omega)
  by_cases q : k < c.first + c.low + 2 + c.far + c.under
  · exact h.inj h' b (by omega) (by omega)
  · simpa [place, not_lt.1 q] using same (.gate (k - (c.first + c.low + 2 + c.far + c.under))) (by simp [Plane.under]; omega)

/-! ## What expressions read -/
@[simp] theorem names_add (a b : Ex) : (a + b).names = a.names ++ b.names := rfl
@[simp] theorem names_mul (a b : Ex) : (a * b).names = a.names ++ b.names := rfl
@[simp] theorem names_sub (a b : Ex) : (a - b).names = a.names ++ b.names := rfl
@[simp] theorem names_sum (v) (a : Ex) : (Ex.sum v a).names = a.names := rfl
@[simp] theorem names_leaf (n l) : (Ex.leaf n l).names = [n] := rfl
@[simp] theorem names_tie (a b) : (Ex.tie a b).names = [] := rfl
@[simp] theorem names_num (c) : (Ex.num c).names = [] := rfl
@[simp] theorem names_ofNat (n : ℕ) : (no_index (OfNat.ofNat n) : Ex).names = [] := rfl
@[simp] theorem names_held (i key l) : (held i key l).names = [⟨.cell, i, key⟩] := rfl
@[simp] theorem names_weight (i key l) : (weight i key l).names = [⟨.weight, i, key⟩] := rfl
@[simp] theorem names_is (v n) : (is v n).names = [] := rfl
@[simp] theorem names_pow2 (n) : (pow2 n).names = [] := rfl
@[simp] theorem names_plane (k) : (t.plane k).names = [t.table] := rfl
theorem names_form {f : Form} {n} (h : n ∈ (c.form t f).names) : n = t.table := by
  obtain ⟨x, l⟩ := f
  induction l with
  | nil => cases h
  | cons q l ih => exact (List.mem_cons.1 h).elim id ih
theorem names_number {first k n} (h : n ∈ (t.number first k).names) : n = t.table := by
  rw [Cell.number] at h
  generalize List.map _ _ = l at h
  induction l generalizing first with
  | nil => cases h
  | cons q l ih => exact (List.mem_cons.1 h).elim id ih
end KL.Ints
