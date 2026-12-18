-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The marks of state space blocks by groups. -/
import Direct.MenuMambaMarks
import Direct.MenuFarDeal
import KL.ReachMambaPlace
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Mamba
open KL KL.Spec Model Readable.Menu Readable.Menu.Hybrid
open Function (update)
open Finset (range mem_range sum_congr)
open KL.Super.Hybrid (head)
open KL.Reach (Deal room)
open KL.Reach.MambaRules (datum_val)
open Nemotron (tok)
variable [Setting] [Booked] [M : Outline] [Hybrid.Bounds] [Super.Hybrid.Shape] [C : Classy room] [Deal] {i : ℕ} {K : Masks} {Z : Zone} {H : Known} {m : Menu.View}
theorem marking_by_groups [Kit K] (G : @Geo _ _ _ _ (far i) C) (d : ∀ x, H x → Based Reach.MambaRules.data x.W) : letI := far i
    ∀ [Zn Z] [Kinded Z m], Marking K Z H m i := by
  intro _ _
  have no : K.find Nemotron.Axis.mark = none := Kit.lacks.find (by simp)
  have B' := fun {z : Spec.Ex} (e : ∀ v, v ∈ z.free ↔ v ∈ Spec.varsOf (tok room [Reach.MambaRules.up, head, KL.Super.Axis.edge])) =>
    (Exactly.tok (B := room) (fun q j k => (Kit.lacks (K := K)) q j (by simp at k ⊢; omega)) [(Reach.MambaRules.up, gA), (head, hA), edgeD] fun _ => .rfl).congr e
  have ne v : (v = room.card ∨ v = room.slot ∨ v = room.span ∨ v = Spec.pos) ∨ v = Reach.MambaRules.up ∨ v = head ∨ v = Super.Axis.edge → v ≠ Nemotron.Axis.mark := by
    rintro ((rfl | rfl | rfl | rfl) | rfl | rfl | rfl) <;> exact fun c => absurd (congrArg (·.name) c) (by first | decide | simp)
  have yes : Hybrid.far = true := (@Geo.far _ _ _ _ (far i) C G).symm
  have size : M.spans = 256 := C.spans.1.symm
  have e : edgeDigits = [("top", 8192, keyChunks, Hybrid.Bounds.order), ("upper", 1024, [spanDigits[0]!], List.range spanDigits[0]!.size),
      ("high", 32, [spanDigits[1]!], List.range 32), ("low", 1, [Model.key], List.range 32)] := by
    rw [edgeDigits, if_pos yes, if_neg (by omega), far_axes.2.2.2.2.2.2]; rfl
  refine @marking_of _ _ _ _ _ _ (far i) C G _ _ _ _ _ _ _ 4 _ _ (by simp [e]) (by simp [markFields, e, offset, List.range_succ]) (by simp [markFields, e, offset])
    rfl ?_ fun x η k o => ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨⟨.sub rfl, B' ?_⟩, .sub rfl, B' ?_⟩ <;> free_simp [Free.token, Reach.MambaRules.marksAt, Reach.MambaRules.heads, datum, Reach.MambaRules.edges, Reach.MambaRules.numbered,
      Super.MambaRules.age, Super.MambaRules.length, Reach.MambaRules.own, Super.MambaRules.stateAt] <;> intro v <;> have := ne v <;> grind
  have at' (j) (m : j ∈ range (Nemotron.Axis.mark.top + 1)) : (datum "scan/beyond" [Nemotron.Axis.mark]).val x.W (update η Nemotron.Axis.mark j) = (if 8 ≤ j then 1 else 0) ∧
      (datum "mamba/count" [Nemotron.Axis.mark]).val x.W (update η Nemotron.Axis.mark j) = j := have u := o.update (Nat.le_of_lt_succ (mem_range.1 m))
    ⟨(datum_val (d x k) u _ _ _).trans (by simp [KL.Mamba.truth]), (datum_val (d x k) u _ _ _).trans (by simp)⟩
  rw [Masks.sums_sub, Masks.sums_sub, Masks.sums_sum, Masks.sums_sum, Masks.masked_none no, Masks.masked_none no, Ex.val_sub, Ex.val_sub, Ex.val_sum, Ex.val_sum]
  refine ⟨congrArg₂ _ (sum_congr rfl fun j lt => ?_) rfl, congrArg₂ _ (sum_congr rfl fun j lt => ?_) rfl⟩
  · simp only [Masks.sums_add, Masks.sums_mul, datum, Masks.sums_leaf, Ex.val_add, Ex.val_mul]; erw [(at' j lt).1]
    simp [List.range_succ, yes, markFields, e, offset, size, show 256 ≤ 32 * j ↔ 8 ≤ j by omega, add_assoc]; rfl
  · simp only [Masks.sums_mul, datum, Masks.sums_leaf, Ex.val_mul]; erw [(at' j lt).2]
    simp [List.range_succ, e, add_assoc]; exact .inl rfl
end Readable.Direct.Mamba
