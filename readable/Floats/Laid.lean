-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The layout of bf16 numbers, as the format, the doors and the tests on constants read it. -/
import Direct.LaidFloats
import Direct.LaidBooking
import Direct.Limbs
namespace Readable
open KL Bridge Model Direct
theorem Kept.limb_entry (k : Kept) (cards run number columns n) {l} (h : l < 4) : k.limb cards run number columns 4 (4 * n + l) =
    (k.entry cards (4 * run) number columns n).modifyHead (· + run * l) := by
  simp only [limb, entry, entryOf, cellOf, cut_up h, List.modifyHead_cons]; congr 1; ring
theorem flat_limb {shape is l} (h : In is shape) : KL.flat (shape ++ [3]) (is ++ [l]) = 4 * KL.flat shape is + l := by
  induction h with
  | nil => simp [KL.flat]
  | cons _ _ ih => simp only [List.cons_append, KL.flat, ih, Readable.volume_append]; simp [KL.volume]; ring
theorem top_each (vs : List Var) : (Nemotron.each vs).map (·.top) = vs.map (·.top) := by
  simp [Nemotron.each, Spec.Ix.top, KL.tops]
/-- The tensor t has these limbs, by entry. -/
def Limbs (u : ℕ → ℕ → F) (t : List ℕ → ℤ) (shape : List ℕ) : Prop :=
  ∀ is, In is shape → ∀ l < 4, t (is ++ [l]) = u (KL.flat shape is) l
namespace Bfloat
variable [M : Bfloat]
abbrev kinds := Bf16.words M.frame
abbrev entries := laid kinds [] oracles
abbrev weightsIn (w : List ℕ → F) : Spec.Tensors := tensors .weight (entries ++ guardLaid) w
abbrev quarter := M.rowLength / 4 / M.cards
theorem lying : Laying (weightNames kinds []) oracles layout [4] M.cards quarter entries := laying words_named nofun
/-- The goal of the model's commit proof is the format of these. -/
theorem whole_iff (b : Spec.Branch) (w) : Whole (laidOut kinds [] oracles) [b] w ↔ b.Format (weightsIn w) := lying.whole_iff b w
theorem guard_both (s) : tensors .guard (entries ++ guardLaid) s = guardIn s := funext₃ fun i key l => by
  have : entries.find? (·.n = ⟨.guard, i, key⟩) = none := List.find?_eq_none.2 fun x m e =>
    nomatch (lying.named m).1.symm.trans (congrArg (·.kind) (of_decide_eq_true e))
  simp only [guardIn, tensors, Bridge.read, List.find?_append, this, Option.none_or]
def endSizes : List (String × List ℕ) := let lines := volume embeddingLines; let width := M.frame.width
  [("embedding/lines", [lines, width]), ("head/lines", [lines, width]), ("head/unused", [lines]), ("last/numbers", [2, 4]),
    ("last/gain", [width])]
theorem named_end {q} (m : q ∈ endSizes) : (q.1, ⟨.weight, 0, q.1⟩, q.2 ++ [4]) ∈ weightNames kinds [] :=
  List.mem_append_left _ (List.mem_map.2 ⟨q, m, by simp⟩)
theorem named_layer {i q} (h : i < layers) (m : q ∈ kinds i) :
    (s!"layer{i}/{q.1}", ⟨.weight, i, q.1⟩, q.2.map (·.top + 1) ++ [4]) ∈ weightNames kinds [] :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 h, List.mem_map.2 ⟨q, m, rfl⟩⟩)
/-- The tests on sizes. -/
def Fit : Prop := fits kinds [] oracles ∧ 4 * M.cards ∣ M.rowLength
abbrev run := M.rowLength / M.cards
/-- u has, by name, the limbs that the stack holds. -/
def Lays (w : List ℕ → F) (u : String → ℕ → ℕ → F) : Prop := ∀ (i j : ℕ) o x k, oracles[i]? = some o → o.2[j]? = some x →
  layout[i]? = some k → ∀ n < volume x.rows * volume x.columns, ∀ l < 4, u x.name n l = limbsIn k o.2 M.cards run w j n l
structure Flat (T : Spec.Tensors) (u : String → ℕ → ℕ → F) : Prop where
  small : ∀ i key l, 2 * |T i key l| < Spec.prime
  layer : ∀ i < layers, ∀ q ∈ kinds i, Limbs (u s!"layer{i}/{q.1}") (T i q.1) (q.2.map (·.top))
  ends : ∀ q ∈ endSizes, Limbs (u q.1) (T 0 q.1) (tops q.2)
variable (fit : Fit)
include fit
/-- **What the function reads** of tensor j of oracle i. -/
theorem limbs_read {i j : ℕ} {o x k n sizes} (ho : oracles[i]? = some o) (hx : o.2[j]? = some x) (hk : layout[i]? = some k)
    (m : (x.name, n, sizes ++ [4]) ∈ weightNames kinds []) : KL.volume (tops sizes) = volume x.rows * volume x.columns ∧ ∀ w,
    Limbs (limbsIn k o.2 M.cards run w j) (weightsIn w n.layer n.key) (tops sizes) := by
  obtain ⟨_, _, a, b, -, c⟩ := lying.read (p := prime) (fitted fit.1) rfl ho hx hk
  cases a.symm.trans ((fitted fit.1).found rfl m).1
  rw [show tops (sizes ++ [4]) = tops sizes ++ [3] from List.map_append] at b c
  refine ⟨by simpa [Readable.volume_append, KL.volume] using b, fun w is h l lt => ?_⟩
  have q : run = 4 * quarter := by
    rw [quarter, Nat.div_div_eq_div_mul, ← Nat.mul_div_assoc _ fit.2, Nat.mul_div_mul_left _ _ four_pos]
  rw [weightsIn, c, if_pos (List.rel_append h (.cons (Nat.le_of_lt_succ lt) .nil)), ZMod.coe_valMinAbs, flat_limb h,
    limbsIn, q, Nat.mul_div_cancel_left _ four_pos, ← Kept.limb_entry _ _ _ _ _ _ lt, getElem!_def, hx]; rfl
theorem rows_cut {i j : ℕ} {o x k} (ho : oracles[i]? = some o) (hx : o.2[j]? = some x) (hk : layout[i]? = some k) :
    volume x.rows = M.cards * k.tensors[j]!.rows ∧ ∃ n sizes, (x.name, n, sizes ++ [4]) ∈ weightNames kinds [] := by
  obtain ⟨n, _, a, -, b, -⟩ := lying.read (p := prime) (fitted fit.1) rfl ho hx hk
  have m := mem_lookup a; refine ⟨b, n, ?_⟩
  rcases List.mem_append.1 m with u | u; swap; obtain ⟨_, -, u⟩ := List.mem_flatMap.1 u
  all_goals obtain ⟨_, -, e⟩ := List.mem_map.1 u; exact ⟨_, by rwa [← (Prod.mk.inj (Prod.mk.inj e).2).2] at m⟩
theorem named_limbs {w u} (h : Lays w u) {name n sizes} (m : (name, n, sizes ++ [4]) ∈ weightNames kinds []) :
    Limbs (u name) (weightsIn w n.layer n.key) (tops sizes) := fun is hi l lt => by
  obtain ⟨-, o, a, x, b, rfl : x.name = name⟩ := (fitted fit.1).found rfl m
  obtain ⟨i, u, rfl⟩ := List.getElem_of_mem a; obtain ⟨j, b⟩ := List.getElem?_of_mem b
  have k := List.getElem?_eq_getElem (u.trans_le all_laid); have a := List.getElem?_eq_getElem u
  obtain ⟨v, r⟩ := limbs_read fit a b k m
  rw [r w is hi l lt, h i j _ x _ a b k _ (v ▸ KL.flat_lt hi) l lt]
theorem flat {w u} (h : Lays w u) : Flat (weightsIn w) u := ⟨fun _ _ _ => least_small (p := prime) (by decide +kernel) _,
  fun _ hi _ m => by have := named_limbs fit h (named_layer hi m); rwa [tops, List.map_map] at this,
  fun _ m => (named_limbs fit h (named_end m) :)⟩
/-- The sets of the format have their tensors. -/
theorem sets_lie {X : Bf16.Whole} (e : X.Z = M.frame) (v : X.ends.lines = volume embeddingLines) : ∀ q ∈ X.sets,
    ∃ x ∈ freed (entries ++ guardLaid), x.n = ⟨.weight, q.layer, q.key⟩ ∧ KL.tops x.axes = q.ixs.map (·.top) ++ [3] := by
  have k i s : (X.among i s).layer = i ∧ (X.among i s).key = s.1 ∧ (X.among i s).ixs = s.2 := by
    unfold Bf16.Whole.among; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  have a := lying.axes (fitted fit.1) all_laid
  refine List.forall_mem_append.2 ⟨List.forall_mem_flatMap.2 fun i h => List.forall_mem_map.2 fun s m => ?_,
      List.forall_mem_map.2 ?_⟩
  · simpa [k, tops, Function.comp_def] using a _ (named_layer (List.mem_range.1 (e ▸ h :)) (e ▸ m :))
  · replace a q m := a _ (named_end (q := q) m)
    simp only [endSizes, List.forall_mem_cons] at a
    simp only [k, Bf16.lastShapes, Bf16.Whole.endShapes, List.cons_append, List.nil_append, List.forall_mem_cons]
    refine ⟨a.2.2.2.1, ?_, ?_, ?_, ?_, nofun⟩
    exacts [by simpa [top_each, tops, e] using a.2.2.2.2.1, by simpa [top_each, tops, e, v] using a.1,
      by simpa [top_each, tops, e, v] using a.2.1, by simpa [top_each, tops, v] using a.2.2.1]
theorem once : ((entries ++ guardLaid).map (·.n)).Nodup := lying.nodup (fitted fit.1)
variable {a b : ℕ} (room : M.rowLength ≤ a + 1 ∧ M.cards * stackFrame.rows.sum ≤ b + 1)
include room
theorem onto : Onto HashCore.F128.p128 [a, b] (entries ++ guardLaid) [] 0 [] := fun T small =>
  let ⟨w, x, y⟩ := lying.onto (p := HashCore.F128.p128) (fitted fit.1) (by decide +kernel)
    ⟨columns_le.trans room.1, room.2⟩ T small; ⟨w, x, y, by simp⟩
end Bfloat
end Readable
