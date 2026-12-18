-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Setup.Defs

/-! Whole slots, for files that need not be a setup, and for any meaning. -/

noncomputable section
open scoped Classical
open Statements HashCore.F128

namespace Proofs.Setup.Whole
variable (F : KL.Final.Files) (x : Option (KL.Says.Further × String)) (model : ConstrainedModel) (M : KL.Klv.Meaning)

/-- There is one placement. -/
@[reducible] def unique (T : KL.Klv.Papers) : Unique (BatchLayout (batchShapeOf T false)) where
  default := PlacementEq.trivial _ fun _ => by simp [batchShapeOf]
  uniq p := PlacementEq.ext fun i _ => PlacementEq.start_one p rfl i

theorem describe_eq (p) : ((parametersOf ⟨F, x, false⟩ model).describe p).1 ++ ((parametersOf ⟨F, x, false⟩ model).describe p).2 = (F.schedules.guarded M).describe () := by
  show F.schedules.describe ++ BatchLayout.bytes p = F.schedules.describe
  rw [(PlacementEq.bytes_one p rfl).2, List.append_nil]

theorem arrays_eq (p string j) : (parametersOf ⟨F, x, false⟩ model).arrays p string j =
    if j ∈ (F.schedules.guarded M).batch.book.base
    then (F.schedules.guarded M).feed string ((F.schedules.guarded M).batchData ()) j else 0 :=
  congrFun₂ (ReadingEq.public_eq F.schedules M true F.schedules.part F.schedules.data) string j

variable (q : F.schedules.terms.question ≠ 0)
include q

theorem wellFormed_iff (t : model.model.tokens = F.schedules.terms.vocabulary) (f : model.model.firstToken = F.schedules.terms.start) (a b) :
    (parametersOf ⟨F, x, false⟩ model).WellFormed a b ↔
      (KL.Ends.request a b).scoreClass < 42 ∧ (∀ n ∈ a.tail, n < 2 ^ 32) ∧ (KL.Ends.request a b).Valid F.schedules.terms := by
  rw [PlacementEq.takes_iff q false]
  show _ ∧ _ ∧ DecodedRequest.Fits _ model.model.tokens _ model.model.firstToken ↔ _
  rw [t, f]; rfl

theorem bitsReadArrays_eq (p slot verdict) :
    (parametersOf ⟨F, x, false⟩ model).bitsArrays p slot verdict = (F.schedules.guarded M).reading () slot verdict := by
  funext i index
  show (if i = F.schedules.told then (verdict : ZMod p128) else if F.schedules.own.idxOf i = 9 ∧ index.headD 0 = slot then 1 else 0) =
    Function.update (F.schedules.terms.unveil F.schedules.own slot) F.schedules.told (fun _ => (verdict : ZMod p128)) i index
  rw [Function.update_apply]
  by_cases t : i = F.schedules.told; · simp [t]
  simp only [if_neg t, KL.Ends.Terms.unveil, KL.Ends.Terms.leaves, PlacementEq.keys_is q]
  generalize F.schedules.own.idxOf i = k
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [KL.Ends.unveilOwn]

theorem clientArrays_eq (noise : noiseAt = KL.Ends.noiseAt) (heats : F.schedules.terms.heats = 0) (p) {slot}
    (lt : slot < F.schedules.slots) (a b) :
    (parametersOf ⟨F, x, false⟩ model).clientArrays p slot a b = (F.schedules.guarded M).input () slot a b := by
  show _ = (F.schedules.terms.inputs F.schedules.own a b).map (· slot)
  rw [← KL.Ends.Terms.packed_one]; unfold KL.Ends.Terms.packedInputs; dsimp only; rw [apply_ite (Option.map _)]
  letI := Classical.propDecidable ((batchShapeOf F.schedules false).WellFormedFor (request a b))
  refine if_ctx_congr (PlacementEq.takes_iff q false a b).symm
    (fun v => congrArg some (funext₂ fun i l => congrArg Int.cast ?_)) fun _ => rfl
  refine (PlacementEq.own_eq noise q heats false _ _ ((PlacementEq.takes_iff q _ a b).1 v) _ _ _ fun _ => rfl).trans ?_
  simp [KL.Ends.Request.ownIn, batchShapeOf, lt, not_le.2 lt, KL.Klv.Papers.own]

end Proofs.Setup.Whole
