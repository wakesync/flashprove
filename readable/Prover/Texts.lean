-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The provers of whole texts. f.V is the text f on plain values, with the steps of these pages at its hints. -/
import Prover.Words
import Direct.Twins.Batch
import Direct.Twins.CommitProof
import Direct.Twins.ClassProof
import Direct.Twins.Link
import Direct.Twins.Long
import Direct.Twins.Short
import Direct.Twins.LongBatch
import Direct.Twins.Spread
import Direct.Twins.ClassBatch
import Direct.CommitNames
import Direct.IndexStart
import Floats.FormatTwins
import Floats.Body
import Mixed.Twins.Format
import Mixed.Stages
import Prover.MixedVacancies
import Chain.Body
import Direct.Tested
noncomputable section
namespace Readable.Direct
open Model
/-- At the start the prover has the rows of its commitments. -/
def Mind.start (words : ℕ → Option Rows) : Mind := { get := Function.update 0 "rows" fun id => (words id).elim 0 (·.value) }
inductive Role
  | link (f : Frame) | twin (f : Frame) (n : ℕ) | commit (x : Readable.Inputs) (safeguard : Bool) | batch (x : Readable.Inputs)
variable [Setting]
abbrev indexFrom (file : ℕ) := startIndex.V file ⟨⟨[2], Setting.start KL.indexZ⟩, none⟩
abbrev committing [Outline] (f : Frame) (width file : ℕ) (oracles format) :=
  stackSteps.V (f.stackV 1 width) (indexFrom file) file (proveFormat.V f (plainly oracles) format fun _ _ => pure ()) 1 none
abbrev tiling (K : Menu.Class) (Y lines file) := V.classOnly (pure wordsLeaf) >>= fun w =>
  stackSteps.V ((K.laid Y).1.stackV 1 512) (indexFrom file) file (Menu.Class.proved.V K Y lines) 1 (w, (K.laid Y).2.2.plain)
abbrev paging (K : Menu.Class) (Y file) := checkedByReaders.V (Menu.Class.proof.V K Y K.ends ((K.once.laid Y).1.copy.stackV 1 512)
  ((@guardFrame K.ends).copy.stackV 8 (@guardWidth K.ends)) (indexFrom file) file)
abbrev limbRows [Bfloat] (all : List (String × List Shape)) := (all.map (·.2)).zip (Bfloat.layout all)
abbrev inLimbs [Outline] (f : Frame) (file : ℕ) (seating stages) := checkedByReaders.V
  (proveBatch.V (f.copy.stackV 1 1024) (guardFrame.copy.stackV 8 guardWidth) (indexFrom file) seating stages file none 4)
/-- Seats, stages and their sizes. -/
inductive Functions (x : Readable.Inputs) : (M : Model) → V Seating.V → (Seating.V → RV (List Planned.V)) → (Stages.V → Stages.V) → Prop
  | short [M : Model] {s} : M ∈ x.model → x.lineup = .ten s → Functions x M shortSeating.V shortPlan.V id
  | long {short} [M : Model] {s plan atOnce} : short ∈ x.model → x.lineup = .every s plan atOnce → M = @longModel short plan →
      Functions x M Long.spread.V (longPlan.V plan atOnce) ({ · with widest := 264, lastMasks := @longMasks short })
/-- **The provers.** -/
inductive Hinted : Role → {β : Type} → V β → Prop
  | link (f : Frame) : Hinted (.link f) (proveLink.V (f.stackV 1 1) (Frame.oracles.V f))
  | twin (f : Frame) (n) : Hinted (.twin f n) (proveTwin.V (f.copy.stackV 1 1) ({ f with n }.stackV 8 1) (Frame.oracles.V f))
  | model [M : Model] {x} : M ∈ x.model → Hinted (.commit x false) (committing modelFrame 512 x.modelFile modelRows Format.model.V)
  | guard [M : Model] {x} : M ∈ x.model →
      Hinted (.commit x true) (committing guardFrame guardWidth x.guardFile [guardRows] guardFormat.V)
  | floats [M : Bfloat] {x} : x.InFloats M → Hinted (.commit x false) (stackSteps.V (Bfloat.stackFrame.stackV 1 1024) (indexFrom x.modelFile)
      x.modelFile (proveFormat.V Bfloat.stackFrame (plainly (limbRows Bfloat.oracles)) Format.floats.V fun _ _ => pure ()) 4 none)
  | mixed [M : Mixed] {x} {f : Frame} : x.IsHybrid M → f = Bfloat.stackFrame Mixed.oracles → Hinted (.commit x false) (stackSteps.V (f.stackV 1 1024)
      (indexFrom x.modelFile) x.modelFile (proveFormat.V f (plainly (limbRows Mixed.oracles)) Format.mixed.V Format.joinVacancies.V) 4 none)
  | floatsGuard [M : Bfloat] {x} : (x.InFloats M ∨ ∃ H, x.IsHybrid H ∧ M = H.toBfloat) →
      Hinted (.commit x true) (committing guardFrame guardWidth x.guardFile [guardRows] guardFormat.V)
  | tiled {x K Y lines} : (K, lines) ∈ x.menu → K.once.shapes = .ok Y → Hinted (.commit x false) (tiling K.once Y lines x.modelFile)
  | classGuard [M : Outline] {x K lines} : (K, lines) ∈ x.menu → M = K.outline Menu.allChannels →
      Hinted (.commit x true) (committing guardFrame guardWidth x.guardFile [guardRows] guardFormat.V)
  | batch [M : Model] {x seating plan sizes} : Functions x M seating plan sizes → Hinted (.batch x) (checkedByReaders.V
      (proveBatch.V (modelFrame.copy.stackV 1 512) (guardFrame.copy.stackV 8 guardWidth) (indexFrom x.batchFile) seating
        (fun Q own d S => stages.V Q (plan Q) own d (sizes S)) x.batchFile none 1))
  | exact [M : Bfloat] {x} : x.IsExact M → Hinted (.batch x) (inLimbs Bfloat.stackFrame x.batchFile Bfloat.seating.V Bfloat.body.V)
  | chained [M : Far] {x} : x.IsFar M → Hinted (.batch x) (inLimbs Bfloat.stackFrame x.batchFile Chain.seating.V Chain.body.V)
  | housed [M : Mixed] {x} : x.IsHybrid M →
      Hinted (.batch x) (inLimbs (Bfloat.stackFrame Mixed.oracles) x.batchFile Bfloat.seating.V Mixed.body.V)
  | classBatch {x K Y lines} : (K, lines) ∈ x.menu → K.once.shapes = .ok Y → Hinted (.batch x) (paging K Y x.batchFile)
omit [Setting] in
/-- **The words** of a class's provers, by the model's rows. The verifier doesn't see them. -/
inductive Role.Words : Role → (Values → Values) → Prop
  | tiled {x K Y lines} : (K, lines) ∈ x.menu → K.once.shapes = .ok Y → Words (.commit x false) (K.wordsIn Y)
  | classBatch {x K Y lines} : (K, lines) ∈ x.menu → K.once.shapes = .ok Y → Words (.batch x) (K.wordsIn Y)
end Readable.Direct
