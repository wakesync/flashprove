-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Link.lean: a link renews the serving copy. Its plans, its prover, and completeness with a link. -/
import KL.LinkGiven
import KL.Complete
import KL.ZkForm
import FaceProof.LinkedProtocolComplete
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat

/-- Plans of the link by attempt and branch, the view of its first attempt, and at how many places it may read the given word. -/
structure Links where
  plans : Bool → List Plan
  view : View
  opens : ℕ
/-- The link in the place of the one-time program. It owes no rules. -/
def Programs.atLink (S : Programs) : Programs := { S with offline := S.link, once := { S.once with rules := S.once.rules.map fun _ => {} } }
def Plans.atLink (S : Programs) (H : Plans) (L : Links) : Plans :=
  { H with offline := L.plans, viewOnce := L.view, spare := 0, promisedOnce := (List.range S.once.rules.length).map (H.owed S false) }
/-- **The kernel's acceptance of the honest side of links**: that of a one-time proof, which shows the given word only by its answer and at few places. -/
noncomputable def Links.accepts (S : Programs) (H : Plans) (L : Links) : Bool :=
  (H.atLink S L).accepts S.atLink ∧ asked (S.link false).moves given ≤ L.opens ∧ ∀ q ∈ L.view.answers, q.2.1 = given → q.1 = givenAns

theorem Programs.atLink_start (S : Programs) (b) : S.atLink.start b = S.start b := by
  cases b
  · simp only [start, atLink, part, Bool.false_eq_true, if_false, List.map_map]; rfl
  · rfl
theorem Programs.atLink_accepts {S : Programs} (yes : S.accepts) (some : 0 < S.once.rules.length) : S.atLink.accepts := by
  obtain ⟨a, b, c, d, e, f⟩ := of_decide_eq_true yes
  have tie (x r) : S.atLink.ties (S.link x) r := by
    obtain ⟨g, h⟩ := of_decide_eq_true (f x).2.2.2.1
    obtain ⟨z, hz, g⟩ := (Option.any_eq_true _ _).1 g
    refine decide_eq_true ⟨(Option.any_eq_true _ _).2 ⟨z, by rw [atLink_start]; exact hz, decide_eq_true ⟨(of_decide_eq_true g).1, fun k hk =>
      ⟨((of_decide_eq_true g).2.1 k hk).1, fun _ => ⟨{}, List.mem_map_of_mem (List.getElem_mem some), nofun, nofun⟩⟩, by rw [atLink_start]; exact (of_decide_eq_true g).2.2⟩⟩, ?_⟩
    rw [last, atLink_start]; exact h
  refine decide_eq_true ⟨a, b, c, d, e, fun x => ⟨by rw [atLink_start]; exact (f x).1, ?_, tie x _, tie x _, (f x).2.2.2.2⟩⟩
  cases x
  exacts [List.forall_mem_map.2 fun _ _ => rfl, (f true).2.1]

noncomputable section
variable {p : ℕ} [Big p] (S : System p) (H : Plans) (W : Witness S) (L : Links) (T : ServiceTypes) (proof : T.Package → ProofFiles) (first : S.Mode)
def System.atLink : System p := { S with toPrograms := S.toPrograms.atLink }
def Witness.atLink : Witness S.atLink := ⟨W.branch, W.once, W.batch, W.admits, W.blank, W.side, W.side_lt⟩
namespace System
abbrev after : Plans := H.atLink S.toPrograms L
/-- **The prover of a link**: a copy behind a fresh tail, and the plan on the fresh tape with the given word's tail. -/
def linkProver (w : S.Weights) (drawn fresh : S.Drawn H) : Iop.LinkProver ℕ :=
  ⟨fun _ _ => column S.rows (S.wordOf (S.tailOf H fresh 1) w.1), fun _ => S.atLink.attemptOnce (S.after H L) (W.atLink S) false w (renew drawn fresh)⟩
end System
end
end KL
