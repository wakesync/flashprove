-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RoomsInBatchCore.lean: an honest side's argument for one client in a shared batch, at the mode that the client's text picks; its completeness and privacy, and a binding lemma. -/
import KL.FinalRoomsServe
import KL.FinalInBatch

/-! # One client in a shared batch, at the mode of its text

For an honest side of the compiler (Honest) and a function that picks a mode from the client's text: the argument whose prover proves the client's whole batch at that mode,
its completeness (ByModeInBatch.complete) and privacy (ByModeInBatch.hides), after KL/ByMode (one request alone) and KL/SharedBatchCore (one fixed mode);
and InBatch.bindsFor‡, KL/SharedBatchBridge's binding for a relation whose admission may follow the instance. -/

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
open VerifiableInference CommitAndProve

/-! ## The argument of an honest side, one client in a batch at the mode that its text picks -/

namespace FlashProve.Compiler
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report Ix Pf : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  (honest : Honest protocol Secrets Tape Report) (pick : List Token × List Token → T.Mode) (wrap : T.Mode → ProofFiles → Pf)

/-- The prover of the whole batch at the mode of the client's text: a fresh tape, the name 0 in every slot, and the files of the client's number. It keeps no state. -/
def Honest.proveInBatch (key : Secrets × T.Randomness) (x : PlacedRequest) (others : Company) : RandomizedOracleAlgorithm Pf := do
  let tape ← honest.seededTape (pick (x.prompt, x.output))
  let files ← (honest.prove (pick (x.prompt, x.output)) key.1 key.2 tape (x.batch others) fun _ => littleEndian 32 0).asExperimentStep
  pure (wrap (pick (x.prompt, x.output)) (files (honest.slot tape x.slot)).1)
end FlashProve.Compiler
