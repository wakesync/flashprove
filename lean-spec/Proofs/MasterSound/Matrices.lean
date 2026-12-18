-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.MasterSound.Check

/-! Master formats are the implementation's roots, and its `Weighs` gives the page's `Agrees`. -/

noncomputable section
open scoped ENNReal
namespace Proofs.MasterSound
open Statements
open KL.Bond (Rows rowsOf)
open KL.Bridge (tensors Entry)
variable {files : ParsedVerifierDescription}

/-- A master format and a half of the implementation's papers list the same sizes, which aren't empty. -/
structure Lists (M : ReferenceFormat) (h : KL.Klv.Half) : Prop where
  frame : M.label = h.frame
  code : M.code = h.code
  rows : M.rows = h.rows
  tails : M.tails = h.tail
  some : 0 < h.rows ∧ h.tail < h.code.len

theorem lists (E : SameWeightsVerifierDescription files) : Lists E.reference (E.contents.half false) :=
  ⟨rfl, rfl, rfl, rfl, (sizes E).spare, (sizes E).guardTail⟩

/-- The implementation's root of a comparison. -/
def rootOf (E : MasterComparison files) : Option KL.Bond.Root := Option.map (·.contents) E

theorem lists_told (E : MasterComparison files) :
    Lists E.master (KL.Cards.Rooted.told (files.contents 0).schedules (rootOf E) false) := by
  have z := Proofs.Setup.sizes (files.rooms.setup 0)
  obtain _ | E := E
  · exact ⟨rfl, rfl, rfl, rfl, z.rows, z.tail⟩
  · exact lists E

theorem Lists.arrayOf_matrixOf {M h} (l : Lists M h) (x : Rows) :
    arrayOf (Proofs.Setup.matrixOf M.rows (M.code.len - M.tails) x) = KL.clip h.shape x := by
  obtain ⟨_, _, _, _, _⟩ := M
  obtain ⟨-, c, r, t, a, b⟩ := l
  dsimp only at c r t; subst c r t
  exact Proofs.Setup.arrayOf_matrixOf a (Nat.sub_pos_of_lt b) x

theorem Lists.clip_arrayOf {M h} (l : Lists M h) (matrix : M.Secret) : KL.clip h.shape (arrayOf matrix) = arrayOf matrix := by
  rw [KL.Klv.Half.shape, ← l.code, ← l.rows, ← l.tails]; exact Proofs.Setup.clip_arrayOf _

open Classical in
/-- The implementation's extractor of rows depends only on the master format. -/
def masterExtractor (M : ReferenceFormat) (C : Commitment) (log : Trace) : Option M.Secret :=
  if some : ∃ h, Lists M h then (rowsOf some.choose C log).map (Proofs.Setup.matrixOf _ _) else none

theorem Lists.extracts {M h} (l : Lists M h) {C log x} (mem : x ∈ rowsOf h C log) :
    ∃ matrix ∈ masterExtractor M C log, arrayOf matrix = x := by
  have some : ∃ h, Lists M h := ⟨h, l⟩
  have k := some.choose_spec
  refine ⟨Proofs.Setup.matrixOf _ _ x, ?_, (l.arrayOf_matrixOf x).trans (KL.Bond.rows_clip mem)⟩
  rw [masterExtractor, dif_pos some, KL.Cards.Rooted.rows_same (k.frame.symm.trans l.frame) (k.code.symm.trans l.code)
    (k.rows.symm.trans l.rows) (k.tails.symm.trans l.tails)]
  exact Option.mem_map_of_mem _ mem

theorem tensors_filter (kind) (laid : List Entry) (w : Rows) :
    tensors kind (laid.filter (·.n.kind = kind)) w = tensors kind laid w :=
  KL.Bridge.tensors_only (L := ⟨[], [laid.filter (·.n.kind = kind)]⟩) (L' := ⟨[], [laid]⟩)
    (by simp [KL.Bridge.Layout.only]) 0 w

theorem headD_eq {α : Type} (l : List α) (d) : l.headD d = l.getD 0 d := by cases l <;> rfl

theorem agrees_none {secret matrix} : @MasterComparison.Agrees files none secret matrix ↔ secret = arrayOf matrix := by
  rw [MasterComparison.Agrees, if_pos (by rfl)]

theorem agrees_of_weighs (E : MasterComparison files) {matrix : E.master.Secret} {w : Rows}
    (h : KL.Cards.Rooted.Weighs (files.contents 0).schedules (files.contents 0).layout (rootOf E) (arrayOf matrix) w) :
    E.Agrees w matrix := by
  obtain _ | E := E
  · exact agrees_none.2 h
  rw [MasterComparison.Agrees, if_neg (by simp)]
  intro layer name listed
  obtain ⟨framed, agree, -⟩ := h
  suffices tensors .weight ((files.contents 0).layout.laid.getD 0 []) w layer name =
      tensors .weight (E.contents.layout.laid.getD 0 []) (arrayOf matrix : Rows) layer name by
    rw [← headD_eq, ← headD_eq] at this
    exact (congrFun₂ (Check.tensors_eq _ _) _ _).trans (this.trans
      (congrFun₂ ((Check.tensors_eq _ _).trans (tensors_filter .weight _ _)) _ _).symm)
  obtain full | ⟨t, mem, rfl, rfl⟩ := listed
  · have all := (of_decide_eq_true framed).2
    rw [if_neg (by simpa using (Surface.full_iff E).1 full)] at all
    exact congrFun₂ ((agree 0).tensors (KL.Bond.each (of_decide_eq_true all).1 rfl 0)) _ _
  · obtain ⟨mem, kind⟩ := List.mem_filter.1 mem
    replace kind : t.n.kind = .weight := of_decide_eq_true kind
    have := agree 0 t (headD_eq _ _ ▸ mem) kind
    funext l
    simp only [tensors, ← kind]
    exact congrArg ZMod.valMinAbs (congrFun this l)

end Proofs.MasterSound
