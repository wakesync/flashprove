-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What evaluation shows of inputs and of their key. -/
import Direct.Formed
import Direct.Fits
import Protocol.ForProofs.Veils
namespace Readable
open KL Model
/-- The model of a line-up in integers. -/
@[reducible] def Inputs.model (x : Inputs) : Option Model := let spans := x.terms.rows / 32; match x.lineup with
  | .ten settings => some { x with settings, cards := 8, spans, slots := x.slots / 8 / if x.packed then spans else 1 }
  | .every S .. => some { x with settings := S.1, cards := 8, spans := spans / 8 }
  | _ => none
/-- The class of a line-up, and its lines. -/
def Inputs.menu (x : Inputs) : Option (Menu.Class × String) := let spans := x.terms.rows / 32; let file := x.choices "words"
  match x.lineup with
  | .menu ⟨.made host lines⟩ ⟨some cells⟩ => some ({ x with host, cells, cards := 8, spans, slots := x.slots / 8 / spans, file }, lines)
  | .menu ⟨.far host lines⟩ ⟨some cells⟩ => some ({ x with host, cells, cards := 8, spans := 256, slots := 2, chunks := spans / 256, file }, lines)
  | _ => none
@[reducible] def Inputs.floats (x : Inputs) (frame : Bf16.Frame) (n : ℕ) : Bfloat := let spans := x.terms.rows / 32
  { x with frame, cards := 8, spans, atOnce := 1024 * n, slots := x.slots / 8 / if x.packed then spans else 1 }
@[reducible] def Inputs.chained (x : Inputs) (frame : Bf16.Frame) (piece : ℕ) (setting : KL.Far.Setting) : Far :=
  { x with frame, piece, setting, cards := 8, spans := frame.turns / 32, atOnce := 0, slots := x.slots * (x.terms.rows / frame.turns) / 8 }
@[reducible] def Inputs.mixed (x : Inputs) (frame : Bf16.Frame) (sizes : Bf16.Mix.Sizes) (n : ℕ) : Mixed :=
  { x with frame, sizes, cards := 8, spans := x.terms.rows / 32, slots := x.slots / 8, atOnce := 1024 * n }
/-- M is the function of a line-up in bf16: for short requests, for long ones, with all kinds. -/
def Inputs.IsExact (x : Inputs) (M : Bfloat) : Prop := ∃ b e n, x.lineup = .exact M.frame b e n ∧ M = x.floats M.frame n
def Inputs.IsFar (x : Inputs) (M : Far) : Prop :=
  ∃ b e, x.lineup = .far M.frame b e M.piece M.setting ∧ M = x.chained M.frame M.piece M.setting
def Inputs.IsHybrid (x : Inputs) (M : Mixed) : Prop := ∃ b e n, x.lineup = .hybrid M.frame M.sizes b e n ∧ M = x.mixed M.frame M.sizes n
def Inputs.InFloats (x : Inputs) (M : Bfloat) : Prop := x.IsExact M ∨ ∃ F, x.IsFar F ∧ M = F.toBfloat
/-- Its layout fits. -/
def Inputs.fits (x : Inputs) : Bool := x.model.any fun M : Model => (modelFits ∧ guardFits) ∧ evenlyCut ∧ M.terms.vocabulary = dims.tokens ∧ 0 < M.terms.vocabulary
instance (C : Committed) : Decidable C.Sized := by unfold Committed.Sized; infer_instance
instance (C : Committed) : Decidable C.Rare := by unfold Committed.Rare; infer_instance
/-- The places that random columns hide, and those that commit proof and link read. -/
def Key.places (K : Key) (g : Bool) : ℕ × ℕ × ℕ := let C := K.side g; (C.skipped, C.commit.counts.first, C.link.counts.first)
/-- A batch reads at most so many places of a copy, and the first key of a set just so many. -/
def Key.tested (x : Inputs) (most : ℕ) (places : Bool → ℕ × ℕ × ℕ) (first : Bool) (K : Key) : Bool := let b := K.batch.counts; let lists := K.batch.laid.filterMap listOf
  (K.small ∧ K.hides ∧ K.verdicts ≤ 2 ^ 127 ∧ ∀ g, (K.side g).Sized ∧ (K.side g).Rare) ∧ (max b.first b.second ≤ most ∧ (first → b.first = most) ∧ ∀ g, K.places g = places g) ∧
  (lists.map fun q => (q.1, q.2.1)) = (if x.packed then [false, true].map ([K.slots, K.spans], ·) else []) ∧ (∀ q ∈ lists, ∀ j < K.spans, q.2.2[j]! = 0) ∧
  K.spans ∉ [0, 48, 64] ∧ x.terms.question ≠ 0 ∧ x.terms.heats = 0 ∧ (x.terms.prompted.isSome → ¬x.packed)
end Readable
