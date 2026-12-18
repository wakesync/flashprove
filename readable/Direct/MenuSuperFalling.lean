-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The weight of a key by its gap. -/
import Direct.MenuPieces
import Direct.Twins.MenuHybrid
import KL.SuperRules
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Super
open KL KL.Spec Model Readable.Menu
open KL.Menu (Depth)
open KL.Super KL.Super.Attention Readable.Menu.Hybrid
open KL.Super.AttentionRules (atTop gateRule fallen inStep)
variable [Setting] [Booked] {K : Masks} {Z : Zone} {D : Dict} {p : Part.V} {c : Spec.Cell} {g : List Axes} {S : Berth K Z D p.grid c g} {H : Known} {x : Both}
omit [Setting] [Booked] in
theorem zip_weigh (b : ℕ → ℤ) {cs : List ℤ} {k} (first) (l : cs.length ≤ k) : (cs.zipWith (· * ·) ((List.range k).map fun i => b (first + i))).sum = weigh b first cs := by
  induction cs generalizing k first with
  | nil => rfl
  | cons z cs ih =>
    obtain _ | k := k; · cases l
    simp [List.range_succ_eq_map, weigh, ← ih (k := k) (first + 1) (by simpa using l), Function.comp_def, add_assoc, add_comm 1]
omit [Setting] [Booked] in
theorem zip_append {α} (f : ℤ → α → ℤ) (cs : List ℤ) (l l' : List α) :
    (cs.zipWith f (l ++ l')).sum = ((cs.take l.length).zipWith f l).sum + ((cs.drop l.length).zipWith f l').sum := by
  induction l generalizing cs <;> cases cs <;> simp [add_assoc, *]
def stepPlanes (t : Grid.V) : List Tensor.V := (List.range 7).map (fun i => t.run (10 + i) 1) ++ (List.range 17).map fun i => t.run (47 + i) 1
omit [Booked] in
theorem zoned_inStep {t} (s : SitsOn Z x D t c) (w : 64 ≤ t.table.width) {cs : List ℤ} (l : cs.length ≤ 24) : Zoned Z x D (pick.V (stepPlanes t) cs) ((inStep c cs).val x.W) := by
  have one f k (le : f + k ≤ 64) : List.Forall₂ (Zoned Z x D) ((List.range k).map fun i => t.run (f + i) 1) ((List.range k).map fun i e => c.bits x.W e (f + i)) := by
    simpa [List.forall₂_same] using fun i hi => (Zoned.run (first := f + i) (k := 1) s (by omega)).congr fun _ _ _ _ => by simp
  refine (Zoned.pick (List.rel_append (one 10 7 (by omega)) (one 47 17 (by omega)))).congr fun _ e _ _ => ?_
  simp only [inStep, Ex.val_add, Cell.val_form, ← zip_weigh _ 10 (List.length_take_le 7 cs), ← zip_weigh _ (k := 17) 47 (show (cs.drop 7).length ≤ 17 by simp; omega),
    zip_append, List.zipWith_map_right, List.length_map, List.length_range]
/-- What a part without names tells. -/
theorem Tends.known {t} {S : Berth K Z D t c g} {l R P post} (h : Tends S H l [] R P post) (s : S.Has x) (k : H x) : post x := h.post x s k fun v m => by
  have q n (e : v.name = some n) : False := List.not_mem_nil ((h.tell []).names.subset (List.mem_filterMap.2 ⟨v, m, e⟩))
  cases v <;> first | trivial | exact (q _ rfl).elim
/-- The entry rules, and the stored weight. -/
theorem Does.falling (n) (e : p.start = "") (F : Fielded p (pieceFields steps ++ [("gates", 17)]) 0) (o : K.stored n) :
    Does (falling.V p) fun y l => ∃ l₁ l₂, l = l₁ ++ l₂ ∧ Tends S H l₁ [] { zero := steps.entry c 0 ++ (List.range 17).map (gateRule c) } {}
      (fun x => (Zoned Z x D y.1 ((steps.value c 0).val x.W) ∧ FormOn p.grid y.1) ∧ Zoned Z x D y.2.1 ((atTop c).val x.W) ∧ FormOn p.grid y.2.1) ∧
      Tends S H l₂ [n] { zero := [.leaf n c.ixs - fallen c] } {} (S.Named · n y.2.2) := by
  have w : 64 ≤ p.grid.table.width := F.width
  have e1 : Grid.field.V p.grid (p.start ++ "offset") = p.grid.run 0 31 := F.field _ (by decide)
  have e2 : Grid.field.V p.grid (p.start ++ "gates") = p.grid.run 47 17 := F.field _ (by decide)
  have e3 : Grid.field.V p.grid "gates" = p.grid.run 47 17 := by rw [← e2, e]; rfl
  unfold Hybrid.falling.V Model.gates.V
  rw [e1, e2, e3, slice_run (by omega), bits_run (by omega), bits_run (by omega)]
  refine Does.bind (Tending.pieces (S := S) (H := H) F.left (by decide +kernel)) fun y l0 T0 => ?_
  have z : (Attention.gates.map fun q => (q.1 : Tensor.V) + pick.V (stepPlanes p.grid) q.2).zip ((List.range 17).map fun i => p.grid.run (47 + i) 1) =
      (List.range 17).map fun i => (((Attention.gates.getD i (0, [])).1 : Tensor.V) + pick.V (stepPlanes p.grid) (Attention.gates.getD i (0, [])).2, p.grid.run (47 + i) 1) := rfl
  refine Does.bind (m := List.forM ((Attention.gates.map fun q => (q.1 : Tensor.V) + pick.V (stepPlanes p.grid) q.2).zip _) _) (Q := fun _ l => Tends S (fun _ => True) l [] { zero := (List.range 17).map (gateRule c) } {} fun _ => True) ?_ fun _ l1 T1 => ?_
  · rw [z, List.forM_eq_forM, List.forM_map]
    refine Tending.forM fun i m => .bit _ ⟨.mul, fun v => ?_⟩ fun x s _ => ?_
    · frees [inStep]
    · have lt := List.mem_range.1 m
      exact ((Zoned.intCast.add (zoned_inStep s.2 w (show (Attention.gates.getD i (0, [])).2.length ≤ 24 by revert i; decide +kernel))).sub
        ((Zoned.ofNat (k := 2)).mul (.run s.2 (by omega)))).congr fun _ _ _ _ => by simp [inStep]
  have w' : 0 + steps.widest + steps.last ≤ p.grid.table.width := le_trans (by decide) w
  have pk {x vs} (s : S.Has x) (k : H x) : Zoned Z x D (pick.V y.2 vs) ((steps.pick c 0 (vs.getD · 0)).val x.W) := (T0.known s k).1 ▸ s.2.pick w' fun _ _ => rfl
  let φ (x : Both) := (steps.pick c 0 (coarse.getD · 0)).val x.W
  let ψ (x : Both) := (.num (-122) + inStep c fine + steps.pick c 0 (lifts.getD · 0) : Spec.Ex).val x.W
  refine Does.bind (Tending.spare (S := S) (H := H) rfl φ fun x s k => (pk s k).1) fun a l2 T2 =>
    Does.bind (Tending.spare (S := S) (H := fun x => H x ∧ S.Local x a (φ x)) rfl ψ fun x s k =>
      (((Zoned.ofNat (k := 122)).neg.add (zoned_inStep s.2 w (by decide))).add (pk s k.1)).1) fun b l3 T3 =>
    Does.bind (Tending.store (S := S) (H := fun x => H x ∧ S.Local x a (φ x) ∧ S.Local x b (ψ x)) rfl n (fallen c) o (by frees [fallen, inStep, Nemotron.Pieces.pick])
      fun x s k => ?_) fun u l4 T4 => .pure ⟨l0 ++ l1, l2 ++ (l3 ++ l4), by simp, ?_, ?_⟩
  · rw [show K.sums (fallen c) = fallen c by simp [fallen, inStep, Nemotron.Pieces.pick]]; exact (k.2.1.on.mul k.2.2.on).1
  · refine (T0.append (T1.mono (fun _ _ _ => trivial) (fun x s k _ => ?_) .rfl .rfl .rfl)).mono (fun _ _ => id) (fun _ _ _ => id) .rfl .rfl .rfl
    obtain ⟨-, e, k⟩ := k; rw [e]
    exact ⟨k, s.2.marker (k := 0) w' (by decide), form_markers (by decide) _ (.head _)⟩
  · exact (T2.append (T3.append (T4.mono (fun _ _ k => ⟨k.1.1, k.1.2, k.2⟩) (fun _ _ _ => id) .rfl .rfl .rfl))).mono (fun _ _ => id) (fun _ _ _ => id) .rfl .rfl .rfl
end Readable.Direct.Super
