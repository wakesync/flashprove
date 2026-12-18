-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WholeAloneRecast.lean: KL/WholeAlone‡ for a service whose files are written anew. After KL/WholeRecast. -/
import KL.WholeRecast
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Whole.Alone
open Kits VerifiableInference Ride Star Function WithLinks CommitAndProve
local notation "Text" => List Token × List Token
variable {Report Ix Pf M F : Type} (A : Node Report) (R : Recast (proofsOnly A.T.Mode (List ProofFiles) Report) M (List ProofFiles) F) (seat : Text → M)
  (finish : R.Known → M → ProofFiles × LinkFiles → DeterministicOracleAlgorithm Pf)
/-- The committer also runs the public programs of the start. -/
def commitAnew (x : A.Secrets) : RandomizedOracleAlgorithm (Commitment × R.Known × A.Secrets × A.T.Randomness × List A.later.Fresh) :=
  ((A.service x).recast (R.withLinks _)).start.bind fun begun => (drawMany A.later.draw A.budget.links).bind fun ahead => .done (begun.1, begun.2.2.1, x, begun.2.2.2.2.2.2.1, ahead)
/-- The prover proves at the mode that the start names, and writes its files anew. -/
def proveAnew (key : R.Known × A.Secrets × A.T.Randomness × List A.later.Fresh) (x : Text × ℕ) : RandomizedOracleAlgorithm Pf :=
  (A.honest.proveOnCopy A.later (R.mode key.1 (seat x.1)) key.2 x.2 [x.1] 0).bind fun made => (finish key.1 (seat x.1) made).asExperimentStep
def argumentAnew (rule : HashRule) (secrets : Ix → A.Secrets) (V : Commitment → Text × ℕ → Pf → OracleAlgorithm 256 Bool) : Argument 256 Ix (Text × ℕ) Unit Commitment (R.Known × A.Secrets × A.T.Randomness × List A.later.Fresh) Pf where
  C i := ((commitAnew A R (secrets i)).underRule rule).toCommitAndProve
  P key x _ := ((proveAnew A R seat finish key x).underRule rule).toCommitAndProve
  V := V
variable (Report F) in
def deskAnew {N : Type} (read : M → List ProofFiles → Option F → Option Bytes → Pf) : Desk ((Ride.Linked N Report).as (Option M) (List ProofFiles) (Option (F ⊕ List ProofFiles))) Unit (Text × ℕ) Pf where
  link _ := none
  linkOf move := move.elim (some ()) fun _ => none
  kit _ := ()
  copy x := x.2
  mode x := some (seat x.1)
  request x := ⟨0, x.1.1, x.1.2⟩
  id commitment _ := commitment
  proof published x file own := read (seat x.1) published (file.bind Sum.getLeft?) (own.join.bind (·.2))
  back made request := (request.elim ([], []) fun r => (r.prompt, r.output), made ())
end FlashProve.Compiler.Whole.Alone
