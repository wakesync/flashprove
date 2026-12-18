-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IntsScan.lean: a quick check of any curve, on all settings of the planes that its gates read. -/
import KL.IntsFillCurve
namespace KL.Ints
open Finset Function Spec Nemotron
variable {c : Curve} {x : ℤ} {free : ℕ}

theorem bit_test (x : ℤ) {n j} (h : j < n) : bit x j = if (x % 2 ^ n).toNat.testBit j then 1 else 0 := by
  have e : bit (x % 2 ^ n) j = bit x j := by rw [← spell_bit, ← (bit_bits x n).bit_spell h, zero_add]
  obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg x (two_pow_pos n).ne')
  rw [← e, hy, Int.toNat_natCast, bit, show (y : ℤ) / 2 ^ j % 2 = (y / 2 ^ j % 2 : ℕ) by push_cast; rfl]
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; split_ifs <;> omega
/-- The gates read no plane under free. -/
def Curve.skips (c : Curve) (free : ℕ) : Bool := free ≤ c.low ∧ ∀ k < c.gates.length, (c.gates.getD k default).within free c.low k
theorem Curve.of_look (ok : c.ok) {last} (r : c.skips free)
    (h : run (look ((x / 2 ^ free % 2 ^ (c.low - free)).toNat * 2 ^ free) (c.at x .above) (c.at x .below)) last c.gates 0 0) :
    c.Gated x ∧ ∃ p, last p ∧ ∀ f : Form, f.within free c.low c.gates.length → f.val (c.at x) = f.val p := by
  obtain ⟨hl, r⟩ := of_decide_eq_true r
  generalize hy : (x / 2 ^ free % 2 ^ (c.low - free)).toNat = y at h
  have same {g n} (hg : ∀ k < n, c.at x (.gate k) = if g.testBit k then 1 else 0) (f : Form) (hf : f.within free c.low n) : f.val (c.at x) = f.val (look (y * 2 ^ free) (c.at x .above) (c.at x .below) g) := by
    refine congrArg (f.1 + List.sum ·) (List.map_congr_left fun q m => congrArg _ ?_)
    have := List.all_eq_true.1 hf q m
    rcases q with ⟨k | _ | _ | k, _⟩ <;> simp only [Plane.under, Plane.from, decide_eq_true_eq, and_true] at this
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le this.2
      simp only [Curve.at, Curve.plane, look, ← bit_div, Nat.testBit_mul_two_pow, Nat.le_add_right, decide_true, Bool.true_and, Nat.add_sub_cancel_left]
      rw [← hy]; exact bit_test _ (by omega)
    exacts [rfl, rfl, hg k this]
  suffices H : ∀ fs n g, c.gates.drop n = fs → n ≤ c.gates.length → (∀ k < n, c.at x (.gate k) = if g.testBit k then 1 else 0) → (∀ k, n ≤ k → g.testBit k = false) →
      run (look (y * 2 ^ free) (c.at x .above) (c.at x .below)) last fs n g → (∀ k < c.gates.length, n ≤ k → 0 ≤ (c.gates.getD k default).val (c.at x) ∧ (c.gates.getD k default).val (c.at x) ≤ 3) ∧
      ∃ p, last p ∧ ∀ f : Form, f.within free c.low c.gates.length → f.val (c.at x) = f.val p from (H _ 0 0 rfl (by omega) (by simp) (by simp) h).imp_left fun a k m => a k m (by omega)
  intro fs; induction fs with
  | nil => intro n g d le hg _ h; obtain rfl := le.antisymm (List.drop_eq_nil_iff.1 d); exact ⟨by omega, _, h, same hg⟩
  | cons f fs ih =>
    intro n g d _ hg z h
    have lt : n < c.gates.length := by by_contra q; rw [List.drop_eq_nil_iff.2 (by omega)] at d; cases d
    rw [List.drop_eq_getElem_cons lt, List.cons.injEq, ← List.getD_eq_getElem _ default] at d
    have e : c.at x (.gate n) = (c.gates.getD n default).val (c.at x) / 2 := Curve.gate_eq ok x lt
    rw [run, ← d.1, ← same hg _ (r n lt)] at h
    have step (g') (h1 : ∀ k ≠ n, g'.testBit k = g.testBit k) (h2 : c.at x (.gate n) = if g'.testBit n then 1 else 0) (h3) (h) :=
      (ih (n + 1) g' d.2 lt (fun k m => if q : k = n then q ▸ h2 else by rw [h1 k q, hg k (by omega)]) (fun k m => by rw [h1 k (by omega), z k (by omega)]) h).imp_left
        fun a k (m : k < c.gates.length) (m' : n ≤ k) => if q : n = k then q ▸ h3 else a k m (by omega)
    split at h
    iterate 2 exact step g (fun _ _ => rfl) (by rw [z n le_rfl, if_neg nofun]; omega) (by omega) h
    iterate 2 exact step _ (fun k q => by simp [Nat.testBit_two_pow_of_ne q.symm]) (by rw [if_pos (by simp)]; omega) (by omega) h
    cases h
/-- The form with its planes under free at their least (pick = min) or most (pick = max). -/
def Form.edge (f : Form) (free : ℕ) (pick : ℤ → ℤ → ℤ) : Form := (f.1 + ((f.2.filter (!·.1.from free)).map fun q => pick 0 q.2).sum, f.2.filter (·.1.from free))
theorem Form.edge_le (f : Form) : (f.edge free min).val (c.at x) ≤ f.val (c.at x) ∧ f.val (c.at x) ≤ (f.edge free max).val (c.at x) := by
  obtain ⟨a, l⟩ := f
  simp only [edge, val]
  induction l with
  | nil => simp
  | cons q l ih =>
    by_cases g : q.1.from free
    · simp only [List.filter_cons, g, Bool.not_true, Bool.false_eq_true, if_false, if_true, List.map_cons, List.sum_cons]; omega
    · obtain ⟨k | _ | _ | k, d⟩ := q <;> try exact (g rfl).elim
      simp only [List.filter_cons, g, Bool.not_false, Bool.false_eq_true, if_false, if_true, List.map_cons, List.sum_cons]
      rcases bit_bits x (k + 1) k k.lt_succ_self with b | b <;> simp only [show c.at x (.low k) = bit x k from rfl, b] <;> omega
theorem Form.edge_within {f : Form} {low n pick} (r : f.reads low n) : (f.edge free pick).within free low n :=
  List.all_eq_true.2 fun q m => have m := List.mem_filter.1 m; decide_eq_true ⟨List.all_eq_true.1 r q m.1, m.2⟩
/-- Forms with their least and largest values. -/
abbrev Spans := List (Form × ℤ × ℤ)
def Spans.test (l : Spans) (free : ℕ) : (Plane → ℤ) → Bool := let l := l.map fun q => (q.1.edge free min, q.1.edge free max, q.2); fun p => l.all fun q => q.2.2.1 ≤ q.1.val p ∧ q.2.1.val p ≤ q.2.2.2
def Curve.reads (c : Curve) (l : Spans) : Bool := c.ok ∧ ∀ q ∈ l, q.1.reads c.low c.gates.length
/-- Under these flags the gates stay in 0..3 and the forms in their spans. -/
def Curve.scan (c : Curve) (free : ℕ) (above below : ℤ) (l : Spans) : Bool :=
  c.reads l && c.skips free && (List.range (2 ^ (c.low - free))).all fun y => run (look (y * 2 ^ free) above below) (l.test free) c.gates 0 0
/-- The same at one argument, with the offset. -/
def Curve.spot (c : Curve) (x : ℤ) (l : Spans) : Bool := c.reads l && c.skips 0 && run (look (x % 2 ^ c.low).toNat (c.plane x 0 .above) (c.plane x 0 .below)) (l.test 0) c.gates 0 0
def Curve.Keeps (c : Curve) (x : ℤ) (l : Spans) : Prop := c.Gated x ∧ ∀ q ∈ l, q.2.1 ≤ q.1.val (c.at x) ∧ q.1.val (c.at x) ≤ q.2.2
variable {l : Spans}
theorem Curve.keeps (r : c.reads l) (s : c.skips free) (h : run (look ((x / 2 ^ free % 2 ^ (c.low - free)).toNat * 2 ^ free) (c.at x .above) (c.at x .below)) (l.test free) c.gates 0 0) : c.Keeps x l := by
  obtain ⟨ok, r⟩ := of_decide_eq_true r
  obtain ⟨g, p, t, v⟩ := of_look ok s h
  refine ⟨g, fun q m => ?_⟩
  have t := of_decide_eq_true (List.all_eq_true.1 t _ (List.mem_map_of_mem m))
  have e := q.1.edge_le (c := c) (x := x) (free := free)
  rw [v _ (Form.edge_within (r q m)), v _ (Form.edge_within (r q m))] at e
  exact ⟨t.1.trans e.1, e.2.trans t.2⟩
theorem Curve.of_scan (h : c.scan free (c.at x .above) (c.at x .below) l) : c.Keeps x l := by
  simp only [scan, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  refine keeps h.1.1 h.1.2 (h.2 _ ?_)
  have := Int.emod_lt_of_pos (x / 2 ^ free) (two_pow_pos (c.low - free))
  exact (Int.toNat_lt (Int.emod_nonneg _ (two_pow_pos _).ne')).2 (by exact_mod_cast this)
theorem Curve.of_spot (h : c.spot x l) : c.Keeps x l := by
  simp only [spot, Bool.and_eq_true] at h
  exact keeps h.1.1 h.1.2 (by simpa [Curve.plane] using h.2)
theorem Curve.within (h : c.scan free 0 0 l) (hx : x / 2 ^ c.low = 0) : c.Keeps x l := of_scan (by simpa [Curve.plane, hx] using h)
theorem Curve.above (h : c.scan free 1 0 l) (hx : 0 < x / 2 ^ c.low) : c.Keeps x l := of_scan (by simpa [Curve.plane, hx, hx.not_gt] using h)
theorem Curve.below (h : c.scan free 0 1 l) (hx : x / 2 ^ c.low < 0) : c.Keeps x l := of_scan (by simpa [Curve.plane, hx, hx.not_gt] using h)
theorem Curve.everywhere (h : c.scan free 0 0 l ∧ c.scan free 1 0 l ∧ c.scan free 0 1 l) (x) : c.Keeps x l := by
  rcases lt_trichotomy (x / 2 ^ c.low) 0 with g | g | g
  exacts [below h.2.2 g, within h.1 g, above h.2.1 g]
/-- The lowest plane that a gate reads. -/
def Curve.lowest (c : Curve) : ℕ := (c.gates.flatMap (·.2)).foldl (fun m q => match q.1 with | .low i => min m i | _ => m) c.low
theorem Curve.value_eq (f : Form) : c.value f x = f.val (c.at (x + c.offset)) := rfl
end KL.Ints
