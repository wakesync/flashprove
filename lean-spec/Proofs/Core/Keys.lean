-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Bridge
import Proofs.Core.Unfolded
import Proofs.Picked.Files

open scoped Proofs.Conditions

/-! The indexer's keys pass their checks under any labels. -/

noncomputable section
open scoped Classical
set_option maxRecDepth 20000
namespace Proofs.Core.Honest
open Statements Proofs.Steps Proofs.Front Proofs.Iop DeterministicAlgorithm

/-- The keys, if the indexer makes any. -/
theorem keys_eq {I : KeyedIOP ProverDescription} {spec test h keys} (m : keys ∈ (I.forSpec spec test).index.evaluate h) :
    test.evaluate h = true ∧ keys = (I.iop.commitKeys (ruledHash h), fun p => let made := I.iop.indexer.evaluate (ruledHash h) p; ((p, made), p, made.key)) := by
  rw [index_unfolded] at m
  replace m := (evaluate_bind ..).symm.trans m
  cases e : test.evaluate h <;> rw [e] at m
  · cases m
  refine ⟨rfl, (Option.some.inj (Eq.trans (Eq.symm ?_) m)).symm⟩
  refine (evaluate_workRuled ..).trans ?_
  iterate 3 refine (evaluate_bind ..).trans ?_
  rfl

variable {files : VerifierDescription} {V : ParsedVerifierDescription} (x : DomainSeparators) (h : Hash)

theorem index_at (p : V.iop.BatchLayout) : (V.iopWith x).index p = some (kernelIndex (V.rooms.setup p.1).kernel (V.placeEquiv p.1 p.2) (x.indexLabel p.1)) :=
  List.getElem?_mapIdx.trans (congrArg (Option.map _) (V.index_eq p))

theorem indexKey_passes (p : V.iop.BatchLayout) : ((V.iopWith x).keyPasses p ((V.iopWith x).indexer.evaluate (ruledHash h) p).key).evaluate h = true := by
  have string : (V.iopWith x).randomString = _ := (V.randomString_shared p.1).symm
  have k := ((V.sameIndexed p).indexer_eq (index_at x p) string (ruledHash h) (V.placeEquiv p.1 p.2)).1
  have u := KL.Guarded.Formed.honest (V.formed p.1).1 (V.contents p.1).schedules.describe.length (x.indexLabel p.1)
    (V.rooms.setup p.1).kernel.bareKinds id (ruledHash h) (V.placeEquiv p.1 p.2) (V.placeEquiv p.1 p.2)
  refine (decides_iff _).2 ?_
  rw [Check.at_bind, Check.at_liftM, Option.bind_some, k, index_at]
  exact congrArg Option.isSome (((V.sameIndexed p).take_iff string _ _ _).1 u.taken).1

theorem commitKeys_pass (is : Is files V) : let P := V.iopWith x
    (P.weights.keyPasses (P.commitKeys (ruledHash h)).1).evaluate h = true ∧ (P.safeguard.keyPasses (P.commitKeys (ruledHash h)).2).evaluate h = true := by
  let y : KL.Final.Picked := ⟨V.rooms.setup 0, _, _, ⟨_, _, (is.2 0).1⟩, x.label, x.label', x.proofLabel, x.proofLabel', [], [], [], x.commitIndexLabels⟩
  have k := Picked.sides_in V 0 y rfl
  have formed := Picked.formed_in y (V.formedOnce 0).2.1
  have a := (k.1.stamped formed ⟨rfl, rfl⟩ (ruledHash h)).passes
  have b := (k.2.stamped formed ⟨rfl, rfl⟩ (ruledHash h)).passes
  rw [reformed_encoding] at a b
  exact ⟨takes_iff.2 a, takes_iff.2 b⟩

theorem arrays_alone (g) (string) : (V.format g).arrays string = (V.format g).arrays [] := by
  cases g; · rfl
  funext j
  show publicArraysOf _ _ _ _ _ _ = publicArraysOf _ _ _ _ _ _
  unfold publicArraysOf
  cases l : List.lookup j _; · rfl
  erw [KL.Final.Proof.unfed (V.rooms.setup 0) j (List.mem_map_of_mem (f := (·.1)) (KL.mem_of_lookup l))]

theorem verify_alone {Secret} {S : Encoding Secret} (offline : ∀ b s, S.offline b s = S.offline b []) (link : ∀ b s, S.link b s = S.link b []) (g linking draw draw' key cm π) :
    (S.verify g linking draw key cm π).evaluate h = (S.verify g linking draw' key cm π).evaluate h := by
  have e (s) : S.checkString g linking s = S.checkString g linking [] := by
    unfold Encoding.checkString; simp only [offline _ s, link _ s]
  exact Bool.eq_iff_iff.2 (by simp only [verify_iff, e (draw.evaluate _), e (draw'.evaluate _)])

theorem format_alone (g b s) : let S := (V.format g).encoding; S.offline b s = S.offline b [] ∧ S.link b s = S.link b [] := by
  unfold CommitmentFormat.encoding CommitmentFormat.verifier CommitmentFormat.start CommitmentFormat.arraysAt
  simp only [arrays_alone g s, and_self]

theorem schemes_alone (linking draw draw' key cm π) : let P := V.iopWith x
    (P.weights.verify false linking draw key cm π).evaluate h = (P.weights.verify false linking draw' key cm π).evaluate h ∧
    (P.safeguard.verify true linking draw key cm π).evaluate h = (P.safeguard.verify true linking draw' key cm π).evaluate h :=
  ⟨verify_alone h (S := (V.iopWith x).weights) (fun b s => ((format_alone (V := V) false b s).1 :)) (fun b s => ((format_alone (V := V) false b s).2 :)) ..,
    verify_alone h (S := (V.iopWith x).safeguard) (fun b s => ((format_alone (V := V) true b s).1 :)) (fun b s => ((format_alone (V := V) true b s).2 :)) ..⟩

/-- The second row of indexerMakesKeys. -/
theorem keys_pass (pp : SeparatedParameters flashProveChecker flashProveTranslator) (h) : ∀ keys ∈ (oldArgument pp).index.evaluate h, ∀ p,
    ∀ check ∈ [pp.iop.keyPasses p (keys.2 p).2.2, pp.iop.weights.keyPasses keys.1.1, pp.iop.safeguard.keyPasses keys.1.2], check.evaluate h = true := by
  intro keys m
  obtain ⟨-, rfl⟩ := keys_eq m
  obtain ⟨V, chosen, -⟩ := reads pp
  suffices ∀ I, I = interp pp.description V pp.separators → ∀ p, ∀ check ∈ [I.iop.keyPasses p (I.iop.indexer.evaluate (ruledHash h) p).key,
    I.iop.weights.keyPasses (I.iop.commitKeys (ruledHash h)).1, I.iop.safeguard.keyPasses (I.iop.commitKeys (ruledHash h)).2], check.evaluate h = true from this _ (chosen.interpret _)
  rintro _ rfl p
  have k := commitKeys_pass pp.separators h chosen.is
  exact List.forall_mem_cons.2 ⟨indexKey_passes .., List.forall_mem_cons.2 ⟨k.1, List.forall_mem_singleton.2 k.2⟩⟩

end Proofs.Core.Honest
