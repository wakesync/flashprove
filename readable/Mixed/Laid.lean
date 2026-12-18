-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The layout of the function with all kinds, as the format and the batch read it. -/
import Floats.Laid
import Protocol.Mixed.Shape
namespace Readable
open KL Bridge Model Direct Bfloat
namespace Mixed
variable [M : Mixed]
abbrev kinds := (M.sizes.plan M.frame).shapes
abbrev more : List (String × List ℕ) := [("all/tenants", [volume tenants.rows])]
abbrev entries := laid kinds more oracles
abbrev weightsIn (w : List ℕ → F) : Spec.Tensors := tensors .weight (entries ++ guardLaid) w
theorem lying : Laying (Bfloat.weightNames kinds more) oracles (layout oracles) [4] M.cards quarter entries := laying (mixed_named _) (by simp)
/-- The goal of the model's commit proof is the format of these. -/
theorem whole_iff (b : Spec.Branch) (w) : Whole (Bfloat.laidOut kinds more oracles) [b] w ↔ b.Format (weightsIn w) := lying.whole_iff b w
theorem guard_both (s) : tensors .guard (entries ++ guardLaid) s = guardIn s := funext₃ fun i key l => by
  have : entries.find? (·.n = ⟨.guard, i, key⟩) = none := List.find?_eq_none.2 fun x m e =>
    nomatch (lying.named m).1.symm.trans (congrArg (·.kind) (of_decide_eq_true e))
  simp only [guardIn, tensors, Bridge.read, List.find?_append, this, Option.none_or]
def endSizes : List (String × List ℕ) := Bfloat.endSizes ++ more
theorem named_end {q} (m : q ∈ endSizes) : (q.1, ⟨.weight, 0, q.1⟩, q.2 ++ [4]) ∈ Bfloat.weightNames kinds more :=
  List.mem_append_left _ (List.mem_map.2 ⟨q, m, by simp⟩)
theorem named_layer {i q} (h : i < layers) (m : q ∈ kinds i) :
    (s!"layer{i}/{q.1}", ⟨.weight, i, q.1⟩, q.2.map (·.top + 1) ++ [4]) ∈ Bfloat.weightNames kinds more :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 h, List.mem_map.2 ⟨q, m, rfl⟩⟩)
/-- The tests on sizes. -/
def Fit : Prop := fits kinds more oracles ∧ 4 * M.cards ∣ M.rowLength ∧ M.frame.bound = false
/-- u has, by name, the limbs that the stack holds. -/
def Lays (w : List ℕ → F) (u : String → ℕ → ℕ → F) : Prop := ∀ (i j : ℕ) o x k, oracles[i]? = some o → o.2[j]? = some x →
  (layout oracles)[i]? = some k → ∀ n < volume x.rows * volume x.columns, ∀ l < 4, u x.name n l = limbsIn k o.2 M.cards Bfloat.run w j n l
structure Flat (T : Spec.Tensors) (u : String → ℕ → ℕ → F) : Prop where
  small : ∀ i key l, 2 * |T i key l| < Spec.prime
  layer : ∀ i < layers, ∀ q ∈ kinds i, Limbs (u s!"layer{i}/{q.1}") (T i q.1) (q.2.map (·.top))
  ends : ∀ q ∈ endSizes, Limbs (u q.1) (T 0 q.1) (tops q.2)
variable (fit : Fit)
include fit
/-- **What the function reads** of tensor j of oracle i. -/
theorem limbs_read {i j : ℕ} {o x k n sizes} (ho : oracles[i]? = some o) (hx : o.2[j]? = some x) (hk : (layout oracles)[i]? = some k)
    (m : (x.name, n, sizes ++ [4]) ∈ Bfloat.weightNames kinds more) : KL.volume (tops sizes) = volume x.rows * volume x.columns ∧ ∀ w,
    Limbs (limbsIn k o.2 M.cards Bfloat.run w j) (weightsIn w n.layer n.key) (tops sizes) := by
  obtain ⟨_, _, a, b, -, c⟩ := lying.read (p := prime) (fitted fit.1) rfl ho hx hk
  cases a.symm.trans ((fitted fit.1).found rfl m).1
  rw [show tops (sizes ++ [4]) = tops sizes ++ [3] from List.map_append] at b c
  refine ⟨by simpa [Readable.volume_append, KL.volume] using b, fun w is h l lt => ?_⟩
  have q : Bfloat.run = 4 * quarter := by
    rw [quarter, Nat.div_div_eq_div_mul, ← Nat.mul_div_assoc _ fit.2.1, Nat.mul_div_mul_left _ _ four_pos]
  rw [weightsIn, c, if_pos (List.rel_append h (.cons (Nat.le_of_lt_succ lt) .nil)), ZMod.coe_valMinAbs, flat_limb h,
    limbsIn, q, Nat.mul_div_cancel_left _ four_pos, ← Kept.limb_entry _ _ _ _ _ _ lt, getElem!_def, hx]; rfl
theorem rows_cut {i j : ℕ} {o x k} (ho : oracles[i]? = some o) (hx : o.2[j]? = some x) (hk : (layout oracles)[i]? = some k) :
    volume x.rows = M.cards * k.tensors[j]!.rows ∧ ∃ n sizes, (x.name, n, sizes ++ [4]) ∈ Bfloat.weightNames kinds more := by
  obtain ⟨n, _, a, -, b, -⟩ := lying.read (p := prime) (fitted fit.1) rfl ho hx hk
  have m := mem_lookup a; refine ⟨b, n, ?_⟩
  rcases List.mem_append.1 m with u | u; swap; obtain ⟨_, -, u⟩ := List.mem_flatMap.1 u
  all_goals obtain ⟨_, -, e⟩ := List.mem_map.1 u; exact ⟨_, by rwa [← (Prod.mk.inj (Prod.mk.inj e).2).2] at m⟩
theorem named_limbs {w u} (h : Lays w u) {name n sizes} (m : (name, n, sizes ++ [4]) ∈ Bfloat.weightNames kinds more) :
    Limbs (u name) (weightsIn w n.layer n.key) (tops sizes) := fun is hi l lt => by
  obtain ⟨-, o, a, x, b, rfl : x.name = name⟩ := (fitted fit.1).found rfl m
  obtain ⟨i, u, rfl⟩ := List.getElem_of_mem a; obtain ⟨j, b⟩ := List.getElem?_of_mem b
  have k := List.getElem?_eq_getElem (u.trans_le all_laid); have a := List.getElem?_eq_getElem u
  obtain ⟨v, r⟩ := limbs_read fit a b k m
  rw [r w is hi l lt, h i j _ x _ a b k _ (v ▸ KL.flat_lt hi) l lt]
theorem flat {w u} (h : Lays w u) : Flat (weightsIn w) u := ⟨fun _ _ _ => least_small (p := prime) (by decide +kernel) _,
  fun _ hi _ m => by have := named_limbs fit h (named_layer hi m); rwa [tops, List.map_map] at this,
  fun _ m => (named_limbs fit h (named_end m) :)⟩
theorem once : ((entries ++ guardLaid).map (·.n)).Nodup := lying.nodup (fitted fit.1)
variable {a b : ℕ} (room : M.rowLength ≤ a + 1 ∧ M.cards * (stackFrame oracles).rows.sum ≤ b + 1)
include room
theorem onto : Onto HashCore.F128.p128 [a, b] (entries ++ guardLaid) [] 0 [] := fun T small =>
  let ⟨w, x, y⟩ := lying.onto (p := HashCore.F128.p128) (fitted fit.1) (by decide +kernel)
    ⟨columns_le.trans room.1, room.2⟩ T small; ⟨w, x, y, by simp⟩
end Mixed
end Readable
