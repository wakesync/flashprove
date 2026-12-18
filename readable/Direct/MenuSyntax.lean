-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Free variables, sums and heads of rules (KL.Spec.Masks). -/
import KL.SpecMask
import KL.IntsRules
import KL.NemRules
namespace KL.Spec
variable {K : Masks} {a b : Ex} {u v : Var} {vs : List Var} {t : Cell} {n : Nm} {ixs l : List Ix} {f k : ℕ} {c : ℤ} {cs : List ℤ} {B : Batch}
/-- The variables of indices. -/
def varsOf (ixs : List Ix) : List Var := (Ex.leaf ⟨.cell, 0, ""⟩ ixs).free
namespace Free
theorem nil : varsOf [] = [] := rfl
theorem on : varsOf (.on vs :: l) = vs ++ varsOf l := rfl
theorem num : varsOf (.num k :: l) = varsOf l := rfl
theorem append : varsOf (ixs ++ l) = varsOf ixs ++ varsOf l := List.flatMap_append
theorem each : varsOf (Nemotron.each vs) = vs := by induction vs <;> simp_all [Nemotron.each, on, nil]
theorem tok : varsOf (Nemotron.tok B vs) = varsOf B.token ++ vs := by rw [Nemotron.tok, append, each]
theorem token : varsOf B.token = [B.card, B.slot, B.span, pos] := rfl
theorem leaf : (Ex.leaf n ixs).free = varsOf ixs := rfl
theorem plane : (t.plane k).free = varsOf t.ixs := rfl
theorem number' : (Ex.num c).free = [] := rfl
theorem cast : ((c : ℤ) : Ex).free = [] := rfl
theorem ofNat : (no_index (OfNat.ofNat k) : Ex).free = [] := rfl
theorem add : (a + b).free = a.free ++ b.free := rfl
theorem add' : (Ex.add a b).free = a.free ++ b.free := rfl
theorem mul : (a * b).free = a.free ++ b.free := rfl
theorem mul' : (Ex.mul a b).free = a.free ++ b.free := rfl
theorem sub : (a - b).free = a.free ++ b.free := rfl
theorem neg : (-a).free = a.free := rfl
theorem tie {x y} : (Ex.tie x y).free = x.vars ++ y.vars := rfl
theorem var : (KL.var v).vars = [v] := rfl
theorem const : (KL.num k).vars = [] := rfl
theorem shift : (KL.shift k v).vars = [v] := rfl
theorem inSum : v ∈ (Ex.sum u a).free ↔ v ∈ a.free ∧ v ≠ u := by simp [Ex.free]
theorem sums : v ∈ (a.sums vs).free ↔ v ∈ a.free ∧ v ∉ vs := by induction vs <;> simp_all [inSum]; tauto
theorem total {l : List Ex} : v ∈ (Ex.total l).free ↔ ∃ a ∈ l, v ∈ a.free := by unfold Ex.total; induction l <;> simp_all [add', number']
theorem upTo {g} : v ∈ (Ex.upTo k g).free ↔ ∃ j < k, v ∈ (g j).free := by simp [Ex.upTo, total]
theorem form : v ∈ (t.form f cs).free ↔ cs ≠ [] ∧ v ∈ varsOf t.ixs := by
  induction cs generalizing f <;> simp_all [Cell.form, add, mul, number', plane]
theorem number : v ∈ (t.number f k).free ↔ 0 < k ∧ v ∈ varsOf t.ixs := by simp [Cell.number, form, pos_iff_ne_zero]
theorem ones : v ∈ (Nemotron.ones t f k).free ↔ 0 < k ∧ v ∈ varsOf t.ixs := by simp [Nemotron.ones, form, pos_iff_ne_zero]
end Free
namespace Masks
@[simp] theorem sums_num : K.sums (.num c) = .num c := rfl
@[simp] theorem sums_cast : K.sums (c : ℤ) = c := rfl
@[simp] theorem sums_ofNat : K.sums (no_index (OfNat.ofNat k)) = OfNat.ofNat k := rfl
@[simp] theorem sums_leaf : K.sums (.leaf n ixs) = .leaf n ixs := rfl
@[simp] theorem sums_plane : K.sums (t.plane k) = t.plane k := rfl
@[simp] theorem sums_tie {x y} : K.sums (.tie x y) = .tie x y := rfl
@[simp] theorem sums_add : K.sums (a + b) = K.sums a + K.sums b := rfl
@[simp] theorem sums_mul : K.sums (a * b) = K.sums a * K.sums b := rfl
@[simp] theorem sums_sub : K.sums (a - b) = K.sums a - K.sums b := rfl
@[simp] theorem sums_neg : K.sums (-a) = -K.sums a := rfl
@[simp] theorem sums_sum : K.sums (.sum v a) = .sum v (K.masked v (K.sums a)) := rfl
@[simp] theorem sums_total {l : List Ex} : K.sums (.total l) = .total (l.map K.sums) := by unfold Ex.total; induction l <;> simp_all [sums]
@[simp] theorem sums_upTo {g} : K.sums (.upTo k g) = .upTo k fun j => K.sums (g j) := by simp [Ex.upTo, Function.comp_def]
@[simp] theorem sums_form : K.sums (t.form f cs) = t.form f cs := by induction cs generalizing f <;> simp_all [Cell.form]
@[simp] theorem sums_number : K.sums (t.number f k) = t.number f k := sums_form
@[simp] theorem sums_pow2 : K.sums (Ints.pow2 k) = Ints.pow2 k := rfl
@[simp] theorem sums_held {i s} : K.sums (Ints.held i s ixs) = Ints.held i s ixs := rfl
@[simp] theorem sums_weight {i s} : K.sums (Ints.weight i s ixs) = Ints.weight i s ixs := rfl
@[simp] theorem sums_is : K.sums (Ints.is v k) = Ints.is v k := rfl
@[simp] theorem sums_weights {i s} : K.sums (Nemotron.weights i s ixs) = Nemotron.weights i s ixs := rfl
@[simp] theorem sums_ones : K.sums (Nemotron.ones t f k) = Nemotron.ones t f k := sums_form
theorem masked_none (h : K.find v = none) : K.masked v a = a := by rw [masked, h]; rfl
theorem val_masked {W e} : (K.masked v a).val W e = (K.masked v 1).val W e * a.val W e := by unfold masked; cases K.find v <;> simp
theorem sums_sums (h : ∀ v ∈ vs, K.find v = none) : K.sums (a.sums vs) = (K.sums a).sums vs := by
  induction vs <;> simp_all [masked_none]
/-- No mask has an axis with one of these names. -/
def Lacks (K : Masks) (names : List ℕ) : Prop := ∀ q ∈ K.axes, q.1.name ∉ names
theorem Lacks.find {names} (h : K.Lacks names) (m : v.name ∈ names := by simp) : K.find v = none :=
  List.find?_eq_none.2 fun q i e => h q i (of_decide_eq_true e ▸ m)
theorem head_add : K.head (a + b) = none := rfl
theorem head_sub : K.head (a - b) = none := rfl
theorem head_sum : K.head (.sum v a) = none := rfl
theorem head_num : K.head (.num c) = none := rfl
theorem head_ofNat : K.head (no_index (OfNat.ofNat k)) = none := rfl
theorem head_pow2 : K.head (Ints.pow2 k) = none := rfl
theorem head_form : K.head (t.form f cs) = none := by cases cs <;> rfl
theorem head_number : K.head (t.number f k) = none := head_form
theorem head_total {l} : K.head (.total l) = none := by cases l <;> rfl
theorem head_upTo {g} : K.head (.upTo k g) = none := head_total
theorem head_leaf (h : ¬K.stored n) : K.head (.leaf n ixs) = none := if_neg h
theorem head_plane (h : ¬K.stored t.table) : K.head (t.plane k) = none := if_neg h
theorem head_mul (h : K.head b = none) : K.head (a * b) = none := by cases a <;> cases b <;> first | rfl | exact h
theorem head_mul' (h : ¬a matches .num _) : K.head (a * b) = none := by cases a <;> first | rfl | simp at h
theorem head_mul_mul {d} : K.head (a * (b * d)) = none := by cases a <;> rfl
theorem head_number_mul (h : 0 < k) : K.head (t.number f k * b) = none := by
  obtain _ | k := k; · cases h
  rw [Cell.number, List.range_succ_eq_map]; rfl
end Masks
open Lean.Parser.Tactic in
/-- Unfolds membership in free variables. -/
macro "free_simp" "[" l:simpLemma,* "]" loc:(location)? : tactic => `(tactic| simp only [List.subset_def, Free.nil, Free.on, Free.num, Free.append, Free.each, Free.tok,
  Free.leaf, Free.plane, Free.number', Free.cast, Free.ofNat, Free.add, Free.add', Free.mul, Free.mul', Free.sub, Free.neg, Free.tie, Free.var, Free.const,
  Free.shift, radix_vars', Free.inSum, Free.sums, Free.total, Free.upTo, Free.form, Free.number, Free.ones, Ints.cell, Ints.held, Ints.weight, Ints.wordOf, Ints.pow2, Ints.is,
  Nemotron.weights, List.mem_append, List.mem_cons, List.not_mem_nil, List.forall_mem_cons, List.exists_mem_cons_iff, List.exists_mem_nil, List.mem_map,
  or_false, false_or, and_true, true_and, false_and, and_false, exists_false, not_or, ne_eq, or_self, Nat.ofNat_pos, zero_lt_one,
  false_imp_iff, implies_true, $l,*] $[$loc]?)
open Lean.Parser.Tactic in
/-- Proves inclusions and equivalences between free variables, from those in the context. -/
macro "frees" "[" l:simpLemma,* "]" : tactic => `(tactic| ((free_simp [$l,*]) <;> first | tauto | grind [List.subset_def]))
example (h : a.free ⊆ varsOf t.ixs) : ∀ v, v ∈ (t.number 0 3 * (2 - a) + Ints.wordOf 1 "x" * t.number f k).free ↔ v ∈ varsOf t.ixs := by frees []
example : (Ex.sums [u, v] (Ints.held 0 "" (Nemotron.tok B [u, v]) * Ints.weight 1 "" (Nemotron.each (vs ++ [u, v])))).free ⊆ varsOf (Nemotron.tok B vs) := by frees []
end KL.Spec
