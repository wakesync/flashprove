-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRootWhole.lean: definitions and steps under 6 for a setup under a root. The told commitment is the root's ID; a proof brings the setup's own commitment and its twin. -/
import KL.GlueBoundServe
import KL.FinalOwnStar
import KL.FinalOwnTies
import KL.FinalRoot
import KL.FinalRootWholeCore
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open scoped ENNReal Classical
/-- The first files of a service with one root, and its own commitment. -/
abbrev FirstFiles : Type := (List ProofFiles × List Ride.Made) × Commitment
namespace FirstFiles
variable (files : FirstFiles)
def made : Ride.Made := files.1.2.headD (default, [])
def root : Commitment := files.made.1
/-- The own commitment, with the files that klo reads. -/
def tie (request : List Token × List Token) : Commitment × Bond.Given := let own := files.1.1.headD CodeToy.Argument.noFiles; let file := (files.made.2.getD · [])
  (files.2, request.1, request.2, (⟨own.weights, own.names, file 2, file 3, files.root, file 0, file 1⟩, none, none), [file 4])
end FirstFiles
section
variable (setup : Setup) (root : Bond.Root)
/-- The root lists all tensors, as every root does but one of rows alone. -/
def ListsAll : Prop := ¬root.alone ∨ root.whole setup.layout
end
variable {setup : Setup} {provider : Provider setup} (tie : Tied provider false)
def Tied.only : ∀ guard, Option (Tied provider guard) | false => some tie | true => none
namespace Tied
/-- For each index a safeguard, a routine, the root's rows and the twin's tables. -/
abbrev Holdings : Type := ∀ weights : setup.Weights, Σ safeguard, OwnRoots provider tie.only safeguard weights
end Tied
namespace Twinned
open Proof
theorem tensorsOfRoot {root} (all : ListsAll setup root) {rows} {w w' : setup.Weights} (a : OfTheRoot setup root rows w) (b : OfTheRoot setup root rows w') :
    setup.layout.branch w.1 = setup.layout.branch w'.1 ∧ setup.layout.at .weight w.1 w.1 = setup.layout.at .weight w'.1 w'.1 :=
  have k {w : setup.Weights} (a : OfTheRoot setup root rows w) := all.elim (fun named => And.intro (Rooted.whole a named).4 (Rooted.whole a named).5) (Rooted.listed a)
  ⟨(k a).1.trans (k b).1.symm, (k a).2.trans (k b).2.symm⟩
theorem sameValid {w w' : setup.Weights} (same : setup.layout.branch w.1 = setup.layout.branch w'.1 ∧ setup.layout.at .weight w.1 w.1 = setup.layout.at .weight w'.1 w'.1) : setup.ValidOutput w = setup.ValidOutput w' := by
  unfold PublicFiles.ValidOutput PublicFiles.Weights.function PublicFiles.Weights.tensors; rw [same.1, same.2]
variable {tie} {safeguard weights} (own : OwnRoots provider tie.only safeguard weights)
variable (holdings : tie.Holdings)
omit holdings in
theorem rootCommits {base} (t : Bound setup base false) (z : t.Hands) (d σ h) : ∃ coins, ((t.wide.rider.part.salted.release [] ((t.wide.rider.committer z d).salted σ)).evaluate (endRule.on h)).commitment =
    (commitRoot setup t.root ⟨z.2.rows, z.2.equal.1⟩ coins).evaluate h := by
  let S := t.kernel; let c := (S.workers _ z.2.tables S.bareKinds id id).committers (t.wide.mix z) (t.wide.join (fun _ _ => 0, fun _ _ => 0) d)
  have k := Committed.release_commitment (h := endRule.on h) (S.indexScheme.dress S.spun.safeguard).salted S.index.pieces (((c.safeguard _ rfl).dress _).salted σ)
  rw [show (drawString S.index.pieces).evaluate (endRule.on h) = [] by rw [show S.index.pieces = [] from t.form.2.2]; rfl] at k
  exact ⟨_, k.trans (evaluate_underRule ..).symm⟩
omit holdings in
theorem rootMade {T : ServiceTypes} {G V X : Type} {Tape} {P : T.Mode → Protocol T.Weights G V} {honest : Honest P X Tape ℕ} {ι} {R : ι → Ride.Rider (P honest.first).Name X T.Randomness} {i l x r h e}
    (m : e ∈ ((Ride.roots honest R (i :: l) x r).run h).support) (z) : ∃ o s, (e.headD z).1 = (((R i).part.salted.release ((R i).pick s) ((R i).root x o)).evaluate h).commitment := by
  obtain ⟨owns, a, b⟩ := Ride.mem_bind m
  rw [Ride.run_step, PMF.mem_support_pure_iff] at b; subst b
  simp only [List.mapM_cons, bind, pure, through_run_bind, RandomizedOracleAlgorithm.run, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at a
  obtain ⟨_, ⟨o, -, rfl⟩, os, -, rfl⟩ := a
  refine ⟨o, (drawString (P honest.first).randomString).evaluate h, ?_⟩
  simp only [Ride.makeAll, Ride.Rider.make, List.mapM_cons, evaluate_bind, evaluate_pure, List.headD_cons]
end Twinned
end KL.Final
