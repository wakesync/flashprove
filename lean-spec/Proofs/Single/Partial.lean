-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Goals.SingleTheorem
import Proofs.Single.One

open scoped Proofs.Conditions

/-! Single requests at components that aren't partial. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Single
open Statements Proofs.Prover Proofs.Argument Proofs.Blind Proofs.Steps Proofs.Serves
open Proofs.Witnesses (requestsOf)
variable {files : ParsedVerifierDescription} {contents marks}

abbrev Total (marks : Fin (files.last + 1) → Bool) (p : files.iop.BatchLayout) (l : List ClientRequest) : Prop := marks p.1 = false ∧ files.iop.Admitted p l

theorem faithful_of {s H} (m : H ∈ files.singleProvers contents marks s) : files.Faithful := by
  obtain ⟨plans, -⟩ | ⟨plans, -⟩ := m <;> exact plans.faithful

theorem single_pass {s H} (m : H ∈ files.singleProvers contents marks s) : BatchesPass H s (admittedTexts (Total marks)) := by
  obtain ⟨plans, rfl, rfl⟩ | ⟨plans, T, alone, classes, rfl, rfl, witnesses, rfl⟩ := m
  · exact (own_pass plans).mono fun _ _ => And.right
  have := plans.faithful
  have O := files.full_outputsAgree; have V := files.full_verdictsAgree
  let D := Own.narrowed plans fun _ : Unit => T
  obtain ⟨staff, of, -⟩ := Witnesses.staff_exists O V ⟨s.1⟩ D.accepted (Own.filled_all plans (fun _ => T) ()) D.admitted (Long.fits_nil D) (fun _ => []) (files.placementEquiv (alone default))
  have k := Own.patched_same (Good := Own.Right plans fun _ : Unit => T) (Own.partial_others plans).choose (fun _ => witnesses) witnesses alone classes
  exact pass_of_same k.committers k.online ((pass_of_staff O V of D.admitted alone classes s).1.mono fun _ _ a => D.total _ _ _ a.1 a.2)

theorem fewer {I A B} {sim : ServiceSimulator I A B} {Z leak a a' k n m ε} (z : ZeroKnowledgeBy sim Z leak ⟨a, k, n, m⟩ ε) (le : ∀ p l, a' p l → a p l) : ZeroKnowledgeBy sim Z leak ⟨a', k, n, m⟩ ε :=
  fun run => z { run with fits := fun v b e => le _ _ (run.fits v b e) }

attribute [local irreducible] drawSalts withWorkFallback in
theorem first_alone {P : HolographicProtocol} (H : HonestProvers P) (alone s) : firstService { H with alone } s = firstService H s := rfl

attribute [local irreducible] ZeroKnowledgeBy firstService in
theorem single_first (contents marks) : ∃ sim, ∀ s, ∀ H ∈ files.singleProvers contents marks s, ∀ n, ∀ k ≤ H.onlineRunsPerCopy,
    ZeroKnowledgeBy sim (firstService (coded H) s) (firstLeak (coded H) s) ⟨Total marks, k, n, k⟩ (firstBound k (n + k + 3 * 2 ^ 52) (most files)) := by
  obtain ⟨sim, zk⟩ := own_first (files := files) contents
  by_cases one : files.last = 0
  · refine ⟨sim, ?_⟩
    rintro s _ (⟨plans, e, rfl⟩ | ⟨plans, T, alone, classes, rfl, rfl, witnesses, rfl⟩) n k few
    · exact fewer (zk s plans e n k few) fun _ _ => And.right
    have := plans.faithful
    have none : plans.isPartial = fun _ => false := funext fun i => by
      obtain rfl := files.room_eq_zero i one; exact Bool.eq_false_iff.2 plans.accepted.1.sizes.1
    have planned := plans.accepted; rw [none] at planned
    obtain ⟨all, -⟩ := (Witnesses.witnessesExist_of files.outputsAgree files.verdictsAgree (.inr planned)).2.2 ⟨s.1⟩
    have z := zk s ⟨_, .inr planned, T, fun _ e string => e ▸ ⟨(witnesses string).1, fun p l a => (witnesses string).2 p l (plans.total _ _ _ (congrFun none _) a)⟩,
      all.alone, all.hasRoom, .inr planned, classes⟩ rfl n k few
    rw [← first_alone _ alone] at z
    exact fewer z fun _ _ => And.right
  obtain ⟨S, -, each⟩ := Services.any_staff (files := files) contents (U := fun _ => True) ⟨sim, trivial⟩ staffSim fun _ => trivial
  refine ⟨S, fun s H m => ?_⟩
  obtain ⟨plans, T, alone, classes, rfl, total, witnesses, rfl⟩ : ∃ (D : PartialProverDescription files) (T : Tables files) (alone classes : _), D.contents = contents ∧
      (∀ i, marks i = false → D.isPartial i = false) ∧ T.AreWitnesses contents s (D.Fits s) ∧ H = T.provers contents alone classes := by
    obtain ⟨plans, rfl, rfl⟩ | ⟨plans, T, alone, classes, a, rfl, b⟩ := m
    exacts [⟨⟨_, _, plans.accepted.resolve_left (one ·.1), fun _ p l => files.iop.Admitted p (withoutScores l), fun _ _ _ => id, fun _ _ _ _ => id⟩,
      plans.tables, _, _, rfl, fun _ _ => rfl, plans.areWitnesses s rfl, rfl⟩, ⟨plans, T, alone, classes, a, fun _ => id, b⟩]
  intro n k few
  have := plans.faithful
  let D := Own.narrowed plans fun _ : Unit => T
  obtain ⟨other, staff, rfl, of, same, places⟩ := each s.1 D.accepted (Own.filled_all plans (fun _ => T) ()) D.admitted (Long.fits_nil D) (alone default)
  have e := first_same (Own.patched_same (Good := Own.Right plans fun _ : Unit => T) (Own.partial_others plans).choose (fun _ => witnesses) witnesses alone scoreIn)
  refine (congrArg (ZeroKnowledgeBy _ · _ _ _) e).mpr ?_
  exact staff_first of same places D.admitted alone scoreIn s (fun _ _ => And.right) (fun p l a => D.total _ _ _ (total _ a.1) (scored_good p l a.2))
    (Keys.cheap_tables T (.inr plans.accepted) alone classes).indexer.bound n k k few

end Proofs.Single

