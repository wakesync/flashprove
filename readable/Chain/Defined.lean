-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cells that are defined by earlier ones have values. -/
import KL.FarFillPairs
import KL.SpecRoom
noncomputable section
open scoped Classical
namespace Readable.Chain
open KL KL.Spec Finset Function
theorem exists_fixed (rank : Nm → ℕ) (T : World → World) (h : ∀ V U n, (∀ m, rank m < rank n → V m = U m) → T V n = T U n) :
    ∃ V, T V = V := by
  have step k : ∀ j n, rank n < k → rank n < j → T^[k] 0 n = T^[j] 0 n := by
    induction k with
    | zero => nofun
    | succ k ih =>
      rintro (_ | j) n a b; · cases b
      rw [iterate_succ_apply', iterate_succ_apply']; exact h _ _ n fun m c => ih j m (by omega) (by omega)
  exact ⟨fun n => T^[rank n + 1] 0 n, funext fun n =>
    (h _ _ n fun m c => step _ _ m (Nat.lt_succ_self _) c).trans (by rw [iterate_succ_apply'])⟩
def varsOf (ixs : List Spec.Ix) : List Var := ixs.flatMap fun | .on vs => vs | .num _ => []
def AllVars (l : List Var) (S : Var → Prop) : Prop := ∀ v ∈ l, S v
/-- It reads only such tensors and variables. -/
def Within (p : Nm → Prop) (S : Var → Prop) (x : Spec.Ex) : Prop :=
  ∀ V U e e', (∀ n, p n → V n = U n) → (∀ v, S v → e v = e' v) → x.val V e = x.val U e'
namespace Within
variable {p : Nm → Prop} {S : Var → Prop} {a b : Spec.Ex} {t : Spec.Cell}
theorem num {c} : Within p S (.num c) := fun _ _ _ _ _ _ => rfl
theorem ofNat {n} : Within p S (OfNat.ofNat n) := num
theorem leaf {n ixs} (h : p n) (g : AllVars (varsOf ixs) S) : Within p S (.leaf n ixs) := fun _ U _ _ x y =>
  (congrFun (x n h) _).trans ((Spec.Ex.leaf n ixs).val_free (W := U) fun v m => y v (g v m))
theorem tie {x y : Aff} (g : AllVars (x.vars ++ y.vars) S) : Within p S (.tie x y) := fun _ U _ _ _ y =>
  (Spec.Ex.tie ..).val_free (W := U) fun v m => y v (g v m)
theorem add (h : Within p S a) (g : Within p S b) : Within p S (a + b) :=
    fun _ _ _ _ x y => congrArg₂ (· + ·) (h _ _ _ _ x y) (g _ _ _ _ x y)
theorem mul (h : Within p S a) (g : Within p S b) : Within p S (a * b) :=
    fun _ _ _ _ x y => congrArg₂ (· * ·) (h _ _ _ _ x y) (g _ _ _ _ x y)
theorem neg (h : Within p S a) : Within p S (-a) := num.mul h
theorem sub (h : Within p S a) (g : Within p S b) : Within p S (a - b) := h.add g.neg
theorem summed {v} (h : Within p (fun u => u = v ∨ S u) a) : Within p S (.sum v a) := fun _ _ _ _ x y =>
  sum_congr rfl fun _ _ => h _ _ _ _ x fun u m => by by_cases c : u = v; exacts [by simp [c], by simp [c, y u (m.resolve_left c)]]
theorem total {α} {l : List α} {f} (h : ∀ z ∈ l, Within p S (f z)) : Within p S (.total (l.map f)) := fun _ _ _ _ x y => by
  simp only [Ex.val_total, List.map_map]; exact congrArg _ (List.map_congr_left fun z m => h z m _ _ _ _ x y)
variable (h : p t.table) (g : AllVars (varsOf t.ixs) S)
include h g
theorem plane {k} : Within p S (t.plane k) := leaf h g
theorem number {f n} : Within p S (t.number f n) := fun _ _ _ _ x y => by
  simp only [Cell.val_number]; exact spell_congr fun _ _ => plane h g _ _ _ _ x y
theorem lin {f : Lin} {n} : Within p S (f.ex t n) := fun _ _ _ _ x y => by
  simp only [Lin.val_ex]; exact congrArg f.val (funext fun _ => plane h g _ _ _ _ x y)
theorem never {r : Never} {n} : Within p S (r.ex t n) := total fun _ _ => (lin h g).mul (lin h g)
end Within
macro "within" : tactic => `(tactic| repeat' with_reducible first
  | intro _ | exact Within.num | exact Within.ofNat | apply Within.sub | apply Within.add | apply Within.mul | apply Within.neg
  | apply Within.summed | apply Within.total | apply Within.leaf | apply Within.tie | apply Within.plane | apply Within.number
  | apply Within.lin | apply Within.never | split)
def bothSides : Spec.Ex → String × List Spec.Ix × Spec.Ex | .add (.leaf n ixs) (.mul _ y) => (n.key, ixs, y) | z => ("", [], z)
/-- The rule defines a cell of layer i by earlier tensors. -/
def Defines (rank : Nm → ℕ) (i : ℕ) (z : Spec.Ex) : Prop :=
  z = .leaf ⟨.cell, i, (bothSides z).1⟩ (bothSides z).2.1 - (bothSides z).2.2 ∧
  Within (rank · < rank ⟨.cell, i, (bothSides z).1⟩) (· ∈ varsOf (bothSides z).2.1) (bothSides z).2.2
/-- **The defined cells are small and keep their rules.** All others are as T says. -/
theorem exists_defined (rank : Nm → ℕ) (rules : ℕ → List Spec.Ex) {keys} (named : ∀ i, (rules i).map (bothSides · |>.1) = keys)
    (nodup : keys.Nodup) (all : ∀ i, ∀ z ∈ rules i, Defines rank i z) (T : World → World)
    (h : ∀ V U n, (∀ m, rank m < rank n → V m = U m) → T V n = T U n) : ∃ V : World,
    (∀ n, if n.kind = .cell ∧ n.key ∈ keys then ∀ l, 2 * |V n l| < prime else V n = T V n) ∧
    ∀ i, ∀ z ∈ rules i, ∀ e, Ok e → prime ∣ z.val V e := by
  let value (V : World) (z : Spec.Ex) (l) :=
    if a : ∃ e, Ok e ∧ vals e (bothSides z).2.1 = l then (bothSides z).2.2.val V a.choose else 0
  obtain ⟨V, fix⟩ := exists_fixed rank (fun V n => ((rules n.layer).find? fun z => n.kind = .cell ∧
      (bothSides z).1 = n.key).elim (T V n)
    fun z l => (value V z l).bmod prime.toNat) fun V U ⟨k, i, key⟩ c => by
      cases e : List.find? _ _; · exact h V U _ c
      obtain ⟨rfl, rfl⟩ := of_decide_eq_true (List.find?_some e :)
      funext l; simp only [Option.elim, value]; split; swap; · rfl
      rw [(all i _ (List.mem_of_find?_eq_some e)).2 V U _ _ c fun _ _ => rfl]
  replace fix n := congrFun fix n
  refine ⟨V, fun n => ?_, fun i z m e o => ?_⟩
  · rw [← named n.layer]; have := fix n
    cases e : List.find? _ _ <;> rw [e] at this
    · exact (if_neg fun c => let ⟨z, m, u⟩ := List.mem_map.1 c.2; List.find?_eq_none.1 e z m (by simp [c.1, u])).mpr this.symm
    have c := of_decide_eq_true (List.find?_some e :)
    refine (if_pos ⟨c.1, c.2 ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some e)⟩).mpr fun l => ?_
    rw [← this, Option.elim]; generalize value _ _ _ = x
    have := @Int.bmod_lt x prime.toNat (by decide); have := @Int.le_bmod x prime.toNat (by decide)
    generalize x.bmod _ = x at *
    rw [show ((prime.toNat : ℕ) : ℤ) = prime from rfl, prime_val] at *; rcases abs_cases x with h | h <;> rw [h.1] <;> omega
  · have := fix ⟨.cell, i, (bothSides z).1⟩
    cases f : List.find? _ _ <;> rw [f] at this; · simpa using List.find?_eq_none.1 f z m
    cases List.inj_on_of_nodup_map (named i ▸ nodup) m (List.mem_of_find?_eq_some f) (of_decide_eq_true (List.find?_some f
        :)).2.symm
    have a : ∃ e', Ok e' ∧ vals e' (bothSides z).2.1 = vals e (bothSides z).2.1 := ⟨e, o, rfl⟩
    rw [(all i z m).1, Ex.val_sub, Ex.val_leaf, ← this, (all i z m).2 V V e a.choose (fun _ _ => rfl) fun v u => ?_]
    · simp only [Option.elim, value, dif_pos a]; exact Int.dvd_bmod_sub_self
    obtain ⟨_ | _, p, q⟩ := List.mem_flatMap.1 u; swap; · cases q
    exact radix_inj o a.choose_spec.1 (List.map_inj_left.1 a.choose_spec.2 _ p).symm v q
end Readable.Chain
