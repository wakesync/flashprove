-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WholeRecast.lean: the argument of KL/WholeCore for services whose files are written anew. The last proof follows KL/WholeSealed. -/
import KL.WholeSealed
import KL.RecastAll
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Whole
open Kits hiding marks
open VerifiableInference Ride Star Function WithLinks CommitAndProve
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
variable {Report N X Ix Pf F : Type} {m : ℕ} (node : Fin (m + 1) → Node Report) (draw : RA N) (write : ∀ i, N → (node i).T.Randomness → (node i).T.Randomness) {M : Fin (m + 1) → Type}
  (R : ∀ i, Recast (proofsOnly (node i).T.Mode (List ProofFiles) Report) (M i) (List ProofFiles) F) (part : Option (F ⊕ List ProofFiles) → (Ride.Linked Unit Report).Part → (Ride.Linked Unit Report).Part)
abbrev anew := Recast.all (I := Ride.Linked Unit Report) (T := fun i => Option (node i).T.Mode) (fun i => (R i).withLinks (List ProofFiles)) part
/-- **The committer** also runs the public programs of the start. -/
def commitAnew (x : ∀ i, (node i).Secrets) : RA (Commitment × (∀ i, (R i).Known) × Keys node) := ((beside node draw write x).recast (anew node R part)).start.bind fun begun =>
  (each fun i => drawMany (node i).later.draw (node i).budget.links).bind fun ahead => .done ((begun.2.1 0).1, begun.2.2.1, fun i => (x i, (begun.2.2.2.2.1 i).2.2.1, ahead i))
variable (seat : ClientRequest → Σ i, M i) (finish : ∀ i, (R i).Known → M i → ProofFiles × LinkFiles → DeterministicOracleAlgorithm Pf)
/-- **The prover** proves at the mode that the start names, and writes its files anew. -/
def proveAnew (key : (∀ i, (R i).Known) × Keys node) (request : ClientRequest) (copy : ℕ) : RA Pf :=
  (proveAt node (fun words => ⟨_, (R _).mode (key.1 _) (seat words).2⟩) Prod.mk key.2 request copy).bind fun made => (finish _ (key.1 _) (seat request).2 made.2).asExperimentStep
variable (ask : X → ClientRequest) (copy : X → ℕ) (join : ClientRequest → ℕ → X)
def argumentAnew (rule : HashRule) (secrets : Ix → ∀ i, (node i).Secrets) (V : Commitment → X → Pf → OracleAlgorithm 256 Bool) : Argument 256 Ix X Unit Commitment ((∀ i, (R i).Known) × Keys node) Pf where
  C i := ((commitAnew node draw write R part (secrets i)).underRule rule).toCommitAndProve
  P key x _ := ((proveAnew node R seat finish key (ask x) (copy x)).underRule rule).toCommitAndProve
  V := V
variable (Report F) in
/-- A session is a batch of one request; its proof is read off the first files, the batch's new file and the client's. -/
def deskAnew (read : (Σ i, M i) → List ProofFiles → Option F → Option Bytes → Pf) :
    Desk (((Ride.Linked Unit Report).all fun _ : Fin (m + 1) => Unit).as (Σ i, Option (M i)) (Fin (m + 1) → Commitment × List ProofFiles) (Option (F ⊕ List ProofFiles))) (Fin (m + 1)) X Pf where
  link i := ⟨i, none⟩
  linkOf move := move.2.elim (some move.1) fun _ => none
  kit x := (seat (ask x)).1
  copy := copy
  mode x := ⟨_, some (seat (ask x)).2⟩
  request := ask
  id _ published := (published 0).1
  proof published x file own := let place := seat (ask x); read place (published place.1).2 (file.bind Sum.getLeft?) (own.join.bind (·.2))
  back made request := let words := request.getD ⟨0, [], []⟩; join words (made (seat words).1)
end FlashProve.Compiler.Whole
