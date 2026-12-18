-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowDenseWorld.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.AllowDenseRooms
/-! A world for a family's one-time rules: gauged lines by their definitions, the limbs of given roots, and the rooms' advice. -/
namespace Allow.DenseRooms
open KL KL.Spec KL.Ints Finset Function
open KL.Nemotron (each vals_each)
variable {W : World} {e : Env} {i : ℕ} {D : Data}
/-- The rules that define a cell: its key, its axes and its negative. -/
def defsOf (R : Rules) : List (String × List Var × Ex) := R.zero.filterMap fun
  | .add (.leaf ⟨.cell, j, k⟩ ixs) r => some (k, (Ex.leaf ⟨.cell, j, k⟩ ixs).free, r) | _ => none
def defRules (i : ℕ) (R : Rules) : Rules := { zero := (defsOf R).map fun d => .add (.leaf ⟨.cell, i, d.1⟩ (each d.2.1)) d.2.2 }
abbrev rootKeys : List String := ["q/root", "k/root"]
structure Ready (T : Tensors) (root : Tensors) (n : ℕ) (R : ℕ → Rules) (U : World) : Prop where
  based : Based boundData U
  weights : U.weights = T
  defs : ∀ i < n, (defRules i (R i)).Hold U
  roots : ∀ i < n, ∀ k ∈ rootKeys, ∀ l, U ⟨.cell, i, k⟩ l = (root i k l.tail + 2 ^ 40) / 128 ^ l.headD 0 % 128
/-- The rules of a layer consist of definitions, rooms and the others. -/
def splits (keys : List String) (i : ℕ) (R : Rules) (xs : List (Masks × Room)) (others : Rules) : Bool :=
  ok keys i xs && sub R (.all (others :: defRules i R :: xs.map (rulesOf i))) && ((defsOf R).map (·.1)).Nodup && rootKeys.all (· ∉ keys) &&
  (defsOf R).all fun d => d.1 ∉ keys && d.1 ∉ rootKeys && d.2.2.free.all (· ∈ d.2.1) && d.2.2.names.all (·.kind = .weight)
theorem val_names {U W : World} : ∀ (a : Ex) e, (∀ n ∈ a.names, U n = W n) → a.val U e = a.val W e := by
  intro a; induction a with
  | num | tie => intros; rfl
  | leaf n ixs => intro e h; exact congrFun (h n (.head _)) _
  | add a b p q | mul a b p q => intro e h; have h := List.forall_mem_append.1 h; simp only [Ex.val, p e h.1, q e h.2]
  | sum v a p => exact fun e h => sum_congr rfl fun _ _ => p _ h
theorem passes {T root : Tensors} {n keys} {R others : ℕ → Rules} {xs : ℕ → List (Masks × Room)} (small : ∀ i k l, 2 * |T i k l| < prime)
    (s : ∀ i < n, splits keys i (R i) (xs i) (others i)) (good : ∀ U, Ready T root n R U → ∀ i < n, (∀ x ∈ xs i, Good x.1 x.2 U) ∧ (others i).Hold U) :
    (Rules.all ((List.range n).map R)).Passes boundData T := by
  simp only [splits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at s
  let W : World := fun m l => if m.kind = .weight then T m.layer m.key l else if m.kind = .cell then
      ((defsOf (R m.layer)).find? (·.1 = m.key)).elim ((root m.layer m.key l.tail + 2 ^ 40) / 128 ^ l.headD 0 % 128)
        fun d => (prime / 2 - d.2.2.val (ofWeights T) (envAt d.2.1 l)) % prime - prime / 2
    else (boundData.find? (·.1 = m)).elim 0 fun q => if List.Forall₂ (· ≤ ·) l q.2.1 then q.2.2 l else 0
  have based : Based boundData W := ⟨fun m l => by
    simp only [W]; split_ifs
    · exact small ..
    · cases (defsOf (R m.layer)).find? _ <;> simp only [Option.elim, prime_val]
      · generalize _ / (128 : ℤ) ^ l.headD 0 = y; rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_eq_max_neg]; omega
    · cases f : boundData.find? _ <;> simp only [Option.elim, prime_val]; · norm_num
      split_ifs with c; swap; · norm_num
      have := Llama.data_le (List.mem_of_find?_eq_some f) c; omega, fun q m l hl => by
    rcases List.mem_pair.1 m with rfl | rfl <;> simp only [W, reduceCtorEq, if_false] <;> exact if_pos hl⟩
  have ready U (b : Based boundData U) (same : ∀ x, ¬(x.kind = .cell ∧ x.key ∈ keys) → U x = W x) : Ready T root n R U := by
    have w (x : Nm) (k : x.kind = .weight) : U x = ofWeights T x := (same x (by simp [k])).trans (funext fun _ => if_pos k)
    refine ⟨b, funext₂ fun _ _ => w _ rfl, fun i hi e he => ⟨List.forall_mem_map.2 fun d m => ?_, nofun, nofun⟩, fun i hi k m l => ?_⟩
    · obtain ⟨⟨⟨k, -⟩, free⟩, names⟩ := (s i hi).2 d m
      have found : (defsOf (R i)).find? (·.1 = d.1) = some d := by
        cases f : (defsOf (R i)).find? (·.1 = d.1) with
        | none => simpa using List.find?_eq_none.1 f d m
        | some y => rw [List.inj_on_of_nodup_map (s i hi).1.1.2 (List.mem_of_find?_eq_some f) m (of_decide_eq_true (List.find?_some f :))]
      simp only [Ex.val, same ⟨.cell, i, d.1⟩ fun h => k h.2, W, reduceCtorEq, if_false, if_true, found, Option.elim_some, vals_each]
      rw [val_names (U := U) _ _ fun x m => w x (names x m), Ex.val_free (e := envAt _ _) (e' := e) _ fun v m => envAt_map (free v m), prime_val]; omega
    · have : (defsOf (R i)).find? (·.1 = k) = none := List.find?_eq_none.2 fun d u x => ((s i hi).2 d u).1.1.2 (of_decide_eq_true x ▸ m)
      simp only [same ⟨.cell, i, k⟩ fun h => (s i hi).1.2 k m h.2, W, reduceCtorEq, if_false, if_true, this, Option.elim_none]
  obtain ⟨U, b, same, h⟩ := fill (keys := keys) (xs := xs) (n := n) based (by simp [boundData]) (fun i hi => (s i hi).1.1.1.1) fun U b same i hi => (good U (ready U b same) i hi).1
  have r := ready U b same
  exact ⟨U, b, r.weights, .all (List.forall_mem_map.2 fun i hi => have hi := List.mem_range.1 hi; hold_sub (s i hi).1.1.1.2
    (.all (List.forall_mem_cons.2 ⟨(good U r i hi).2, List.forall_mem_cons.2 ⟨r.defs i hi, List.forall_mem_map.2 (h i hi)⟩⟩)))⟩
theorem Ready.root {T root n R U} (r : Ready T root n R U) (hi : i < n) {k} (m : k ∈ rootKeys) {l} (b : -2 ^ 40 ≤ root i k l ∧ root i k l < 3 * 2 ^ 40) :
    ∑ j ∈ range 6, 128 ^ j * U ⟨.cell, i, k⟩ (j :: l) - 2 ^ 40 = root i k l := by
  simp only [r.roots i hi k m, List.tail_cons, List.headD_cons, digits_sum]; omega
end Allow.DenseRooms
