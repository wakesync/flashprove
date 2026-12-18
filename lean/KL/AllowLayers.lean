-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowLayers.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.AllowDenseWorld
import KL.AllowWideWorld
/-! Every layer above 0 has the rules of layer 1 under other names. So the kernel runs the checks that compare names on layers 0 and 1 only. -/
namespace Allow.Layers
open KL KL.Spec Function
variable {j : ℕ}
def layer (j : ℕ) : ℕ → ℕ | 0 => 0 | l + 1 => j + 1 + l
def name (j : ℕ) (n : Nm) : Nm := ⟨n.kind, layer j n.layer, n.key⟩
def ex (j : ℕ) : Ex → Ex
  | .num c => .num c | .leaf n ixs => .leaf (name j n) ixs | .tie a b => .tie a b
  | .add a b => .add (ex j a) (ex j b) | .mul a b => .mul (ex j a) (ex j b) | .sum v a => .sum v (ex j a)
def named {α : Type} (j : ℕ) (l : List (Nm × α)) : List (Nm × α) := l.map fun x => (name j x.1, x.2)
def rules (j : ℕ) (R : Rules) : Rules := ⟨R.zero.map (ex j), R.bits, named j R.within⟩
def table (j : ℕ) (T : Allow.WideRooms.Table) : Allow.WideRooms.Table := (named j T.1, T.2.map fun x => (ex j x.1, x.2))
theorem layer_inj {a b} : layer j a = layer j b ↔ a = b := by cases a <;> cases b <;> simp only [layer] <;> omega
theorem name_inj {a b} : name j a = name j b ↔ a = b := by cases a; cases b; simp [name, layer_inj]
theorem ex_inj {a b} : ex j a = ex j b ↔ a = b := by induction a generalizing b <;> cases b <;> simp [ex, name_inj, *]
theorem interval_eq (T a) : Allow.WideRooms.interval (table j T) (ex j a) = Allow.WideRooms.interval T a := by
  induction a with
  | num | tie => rfl
  | leaf n ixs =>
    simp only [ex, Allow.WideRooms.interval, table, named, List.find?_map, comp_def, name_inj]
    cases List.find? _ T.1 <;> rfl
  | add a b p q | mul a b p q => simp only [ex, Allow.WideRooms.interval, p, q, ex_inj]
  | sum v a p =>
    have e (x) : ex j x = .sum v (ex j a) ↔ x = .sum v a := ex_inj (b := .sum v a)
    simp only [ex, Allow.WideRooms.interval, p]
    simp only [table, List.find?_map, comp_def, e]
    cases List.find? _ T.2 <;> rfl
theorem dense_sub {R S R' S' : Rules} (h : Allow.DenseRooms.sub R S) (r : R' = rules j R) (s : S' = rules j S) : Allow.DenseRooms.sub R' S' := by
  subst r s
  simp only [Allow.DenseRooms.sub, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, rules, named, List.forall_mem_map] at h ⊢
  exact ⟨⟨fun a m => List.mem_map_of_mem (h.1.1 a m), h.1.2⟩, fun a m => List.mem_map.2 ⟨a, h.2 a m, rfl⟩⟩
theorem wide_sub {R S R' S' : Rules} (h : Allow.WideRooms.sub R S) (r : R' = rules j R) (s : S' = rules j S) : Allow.WideRooms.sub R' S' := by
  subst r s
  simp only [Allow.WideRooms.sub, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, rules, named, List.forall_mem_map] at h ⊢
  exact ⟨⟨fun a m => (h.1.1 a m).imp List.mem_map_of_mem fun k => List.mem_map.2 ⟨_, k, rfl⟩, h.1.2⟩, fun a m => List.mem_map.2 ⟨a, h.2 a m, rfl⟩⟩
section
open Allow.DenseRooms
/-- The part of `splits` that compares no layers. -/
def blindDense (keys : List String) (R : Rules) (xs : List (Masks × Room)) : Bool :=
  ((xs.map (·.2.key)).Nodup && xs.all fun x => x.2.key ∈ keys && x.2.a.free.all (· ∈ x.2.axes) &&
    (x.1.sums x.2.a).names.all (fun n => !(n.kind = .cell ∧ n.key ∈ keys)) && (x.1.head x.2.a).isNone) && ((defsOf R).map (·.1)).Nodup &&
  (defsOf R).all fun d => d.1 ∉ keys && d.1 ∉ rootKeys && d.2.2.free.all (· ∈ d.2.1) && d.2.2.names.all (·.kind = .weight)
theorem dense_splits {keys R R' xs others others'} {xs' : List (Masks × Room)} (h : splits keys 1 R xs others) (b : blindDense keys R' xs' = true)
    (sp : xs'.map (fun x => x.1.sums (spelled (j + 1) x.2)) = xs'.map fun x : Masks × Room => spelled (j + 1) x.2) (r : R' = rules j R)
    (s : Rules.all (others' :: defRules (j + 1) R' :: xs'.map (rulesOf (j + 1))) = rules j (.all (others :: defRules 1 R :: xs.map (rulesOf 1)))) :
    splits keys (j + 1) R' xs' others' := by
  simp only [splits, Allow.DenseRooms.ok, blindDense, Bool.and_eq_true, List.all_eq_true] at h b ⊢
  exact ⟨⟨⟨⟨⟨b.1.1.1, fun x m => ⟨b.1.1.2 x m, decide_eq_true (List.map_inj_left.1 sp x m)⟩⟩, dense_sub h.1.1.1.2 r s⟩, b.1.2⟩, h.1.2⟩, b.2⟩
end
section
open Allow.WideRooms
/-- The part of `splits` that compares no layers. -/
def blindWide (keys : List String) (R : Rules) (xs : List (Masks × Room)) : Bool :=
  ((xs.map (·.2.key)).Nodup && xs.all fun x => x.2.key ∈ keys && x.2.a.free.all (· ∈ x.2.axes) &&
    (x.1.sums x.2.a).names.all (fun n => !(n.kind = .cell ∧ n.key ∈ keys)) && (x.1.head x.2.a).isNone) && ((defsOf R).map (·.1)).Nodup &&
  (defsOf R).all fun d => d.1 ∉ keys && d.1 ∉ rootKeys && d.2.2.free.all (· ∈ d.2.1) && d.2.2.names.all (·.kind = .weight)
theorem wide_splits {keys R R' xs others others'} {xs' : List (Masks × Room)} (h : splits keys 1 R xs others) (b : blindWide keys R' xs' = true)
    (sp : xs'.map (fun x => x.1.sums (spelled (j + 1) x.2)) = xs'.map fun x : Masks × Room => spelled (j + 1) x.2) (r : R' = rules j R)
    (s : Rules.all (others' :: defRules (j + 1) R' :: xs'.map (rulesOf (j + 1))) = rules j (.all (others :: defRules 1 R :: xs.map (rulesOf 1)))) :
    splits keys (j + 1) R' xs' others' := by
  simp only [splits, Allow.WideRooms.ok, blindWide, Bool.and_eq_true, List.all_eq_true] at h b ⊢
  exact ⟨⟨⟨⟨⟨b.1.1.1, fun x m => ⟨b.1.1.2 x m, decide_eq_true (List.map_inj_left.1 sp x m)⟩⟩, wide_sub h.1.1.1.2 r s⟩, b.1.2⟩, h.1.2⟩, b.2⟩
end
end Allow.Layers
