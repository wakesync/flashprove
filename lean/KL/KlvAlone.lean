-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KlvAlone.lean: one-time programs that read neither check matrices nor the index run without them. -/
import KL.KlvThin
namespace KL.Klv
open KL.File KL.Hash KL.Act KL.Run HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
def flat (made : List (ℕ × ℕ × Made)) : Bool := made.all (!·.2.2 matches .matrix ..)
/-- No draw makes a check matrix. -/
def _root_.KL.Ops.plain : Ops → Bool
  | .reject | .check _ => true
  | .draw _ _ made o => flat made && o.plain
  | .send _ _ o | .commit _ _ _ o | .query _ _ _ _ _ _ o | .define _ _ _ o | .ghost _ _ o | .routine _ _ o => o.plain
def Kept.alone (k : Kept) : Bool := (∀ A ∈ [k.model, k.link, k.guard, k.guardLink], ∀ b, (pick A b).ops.plain) ∧ ∀ i ∈ k.papers.guard.part.book.base, i ∉ k.papers.index.made.map (·.1)
/-- What the one-time programs need of kinds and index. -/
def Kept.kinds (k : Kept) : Kinds := if k.alone then [] else k.papers.kinds
def Kept.index (k : Kept) : Index := if k.alone then {} else k.papers.index
theorem maker_flat {made} (h : flat made) (K K' c) : maker K c made = maker K' c made := by
  unfold maker; split; rfl
  refine List.map_congr_left fun q m => ?_
  have := List.all_eq_true.1 h q m
  obtain ⟨_, _, x⟩ := q; cases x <;> first | rfl | cases this
theorem rounds_plain {α : Type} (K K' log works tree keep) {out : Held → α} {o : Ops} (h : o.plain) : rounds log (maker K) works tree out (trim keep o).1 = rounds log (maker K') works tree out (trim keep o).1 := by
  induction o <;> funext s i j <;> simp only [Ops.plain, Bool.and_eq_true] at h <;> simp only [trim]
  case reject => rfl
  case check => rfl
  all_goals rename_i ih
  case draw => simp only [rounds, Held.draw, ih h.2, maker_flat (List.all_eq_true.2 fun q m => List.all_eq_true.1 h.1 q (List.mem_of_mem_filter m)) K K']
  case define => split; swap; exact congrFun₃ (ih h) ..
                 cases Word.asRow .. <;> simp only [Option.elim, rounds, ih h]
  case ghost => split; swap; exact congrFun₃ (ih h) ..
                simp only [rounds, ih h]
  case routine => split; swap; exact congrFun₃ (ih h) ..
                  simp only [rounds, ih h]
  all_goals simp only [rounds, ih h]
theorem start_apart {I : Index} {part : KL.Part} (h : ∀ i ∈ part.book.base, i ∉ I.made.map (·.1)) (K K' need) : start K I need part = start K' {} need part := by
  funext D rows z ans
  simp only [start]
  rw [List.map_congr_left fun i m => by
    rw [show List.lookup i (maker K _ _) = none from List.lookup_eq_none_iff.2 fun q u => by
      unfold maker at u; split at u; cases u
      obtain ⟨x, y, rfl⟩ := List.mem_map.1 u
      simpa using fun e : i = x.1 => h i (List.mem_of_mem_filter m) (e ▸ List.mem_map_of_mem (List.mem_of_mem_filter y))]]
  rfl
theorem tied_apart {T T' : Papers} {I : Index} {h : Half} {A} (a : ∀ b, (pick A b).ops.plain) (b : ∀ i ∈ h.part.book.base, i ∉ I.made.map (·.1)) (log l) : tied T log I h l A = tied T' log {} h l A := by
  funext o; simp only [tied, rounds_plain T.kinds T'.kinds _ _ _ _ (a _), start_apart b T.kinds T'.kinds]
theorem once_of {T T' I I' h A log} (e : tied T log I h false A = tied T' log I' h false A) : once T log I h A = once T' log I' h A := by funext; rw [once, once, e]
/-- **They give the same heads.** -/
theorem Kept.tied_lean (k : Kept) {T : Papers} (e : T.kinds = k.kinds) (log) : (∀ l, ∀ A ∈ [k.model, k.link], tied T log {} k.papers.model l A = tied k.papers log {} k.papers.model l A) ∧
    ∀ l, ∀ A ∈ [k.guard, k.guardLink], tied T log k.index k.papers.guard l A = tied k.papers log k.papers.index k.papers.guard l A := by
  unfold kinds at e; unfold index; split at e <;> rename_i y
  · rw [if_pos y]; obtain ⟨a, b⟩ := of_decide_eq_true y
    exact ⟨fun _ A m => tied_apart (a A (by simp at m ⊢; tauto)) (I := {}) (fun _ _ => List.not_mem_nil) .., fun _ A m => (tied_apart (a A (by simp at m ⊢; tauto)) b ..).symm⟩
  · rw [if_neg y]; exact ⟨fun _ _ _ => by unfold tied; rw [e], fun _ _ _ => by unfold tied; rw [e]⟩
end KL.Klv
