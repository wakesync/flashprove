-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Base.RecastAfter
import Proofs.Framing.After

/-! The service that publishes the indexer's keys and opens the first slot alone. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Steps
open Statements Proofs.Prover Proofs.Framing
open Proofs.Wrapper (SameViews Couples)
open KL.Paths (sealedProofs Sealing Indexing)
open VerifiableInference (Recast ServiceTypes)
open FlashProve.Compiler (Protocol Honest endRule firstSlots)
variable {P : HolographicProtocol} (H : HonestProvers P) (secrets : P.Secrets)

abbrev Made (P : HolographicProtocol) := P.BatchLayout → CommittedIndex

def firstService : Service (P.interface.also (Made P)) :=
  { H.service secrets with
    start := do let made ← withWorkFallback P.indexer; let s ← (H.service secrets).start; pure (s.1, (s.2.1, made), s.2.2)
    ask s i a := do let e ← (H.service secrets).ask s i a; pure (e.1.map (Prod.map id (·.take 1)), e.2) }

def firstLeak (b : Batch P.BatchLayout) := (H.leakWithBits secrets b).map (Prod.map id (·.take 1))

variable (P) in
def publishing (J : VerifiableInference.Interface) : Recast J J.Mode (J.also (Made P)).Published J.BatchFile where
  Known := Made P
  start _ _ := (P.indexer.underOverride workFallback).toSrc
  shows := Prod.mk
  mode _ := id
  back := id
  back_mode _ _ := rfl
  file _ _ f := pure (f, id)
  part _ := id

variable {H secrets} {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  {Mode W G V : Type} {modes : FlashProve.Compiler.Modes (Mode × KL.Tag) W G V} {X : Sealing modes} {N : Indexing Mode KL.Tag} {named : T.Mode ≃ Mode × KL.Tag} {μ : P.BatchLayout → Mode}
  {Good : P.BatchLayout → Texts → Prop} {x : Secrets} {honest : Honest protocol Secrets Tape ℕ} (slot : ∀ mode (t : Tape mode) i, honest.slot t i = i)

include slot in
theorem couples_first {more h} (k : Keyed.RealizesAt H secrets Good x (Keyed.adding X N named μ more (ruledHash h)) honest.toStrategies honest.sample h) {limits : Limits P.BatchLayout}
    (suits : ∀ p requests, limits.admits p requests → ∀ tag, Suits H secrets Good (honest.relation x (named.symm (μ p, tag))) (protocol (named.symm (μ p, tag))).slots p requests) :
    ∃ R, Couples (firstService H secrets) ((also (plainWrapper μ) (Made P)).service
      ((((((honest.service x).trimming (firstSlots 1)).recast (adds X N named more)).underRule endRule).recast (publishing P _)).grading (scoring H secrets.1))) limits h R := by
  refine ⟨fun n s t => t.1.2.1.length = n ∧ t.1.2.2.2.1.length = n ∧ t.1.2.2.1.1.2.2 = N.run.evaluate (ruledHash h) ∧
    Related H secrets (Keyed.adding X N named μ more (ruledHash h) t.1.2.2.1.1.1 t.1.2.2.1.1.2.1) Good x honest.toStrategies h t.2 t.1.2.2.2.1 s t.1.2.2.2.2, ?_, ?_, ?_⟩
  · rw [Wrapper.Wrapper.run_start]; erw [recast_start, run_endRuled, recast_start, PMF.map_comp, PMF.map_comp]
    simp only [firstService, RandomizedAlgorithm.run_bind, withWorkFallback, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure]
    refine (start_coupled (add := Keyed.adding X N named μ more (ruledHash h)) (X := fun _ _ _ => True) (k.mono fun _ _ _ _ k => k.imp fun _ k => ⟨k, trivial⟩)).map fun a _ b _ r => ?_
    dsimp only [Function.comp]; erw [start_known X N named]
    exact ⟨r.1, Prod.ext r.2.1 (DeterministicAlgorithm.evaluate_toSrc ..).symm, rfl, rfl, rfl, r.2.2.1⟩
  · rintro n s ⟨⟨made, all, ⟨⟨c, first, _⟩, u'⟩, news, t⟩, setup⟩ p requests ⟨u, v, ⟨⟩, related⟩ _ admitted
    rw [Wrapper.Wrapper.run_batch]; erw [recast_batch, run_endRuled, recast_batch, PMF.map_comp, PMF.map_comp]
    refine (related.batch slot (suits p requests admitted _) _ (by erw [tag_eq]; exact texts_classed ..)).map_right fun a b r => ?_
    dsimp only [Function.comp, showing]; erw [file_added (more := more)]
    exact ⟨r.1, r.2.1, List.length_append.trans (congrArg (· + 1) u), List.length_append.trans (congrArg (· + 1) v), rfl, r.2.2.1⟩
  · rintro n s ⟨⟨made, all, k, news, t⟩, setup⟩ i ⟨⟩ ⟨u, v, e, related⟩ lt
    rw [Wrapper.Wrapper.run_bitCheck]; erw [recast_part, run_endRuled, recast_part, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    refine Coupled.pure ⟨?_, u, v, e, related⟩
    dsimp only; rw [related.bitChecks, List.getElem?_zipWith', List.getElem?_eq_getElem (u ▸ lt : i < all.length)]
    cases news[i]? <;> cases t.2[i]? <;> rfl

def firstSim {Y : Type} (μ : P.BatchLayout → Mode) (one : Y) (sim : VerifiableInference.ServiceSimulator ((shownProofs Mode).also Y) (List Bool × List ℕ) (List ℕ)) :=
  ((also (plainWrapper μ) (Made P)).under Y).simulator (((Recast.each (fun _ : Y => publishing P (shownProofs Mode)) one fun _ => rfl).simulator sim).grading classes)
    (fun _ _ (told : List (Option ℕ × ℕ)) => (told.map (·.1), told.map (·.1.isSome), told.map (·.2))) fun _ => id

theorem hides_first {Y : Type} {relation : Mode → List Token → List Token → Prop} {reports : Mode → List VerifiableInference.ClientRequest → List ℕ} {admits : P.BatchLayout → List ClientRequest → Prop}
    {admits' : Mode → List VerifiableInference.ClientRequest → Prop} {batches queries bitChecks u : ℕ} {ε : ℝ≥0∞}
    (related : ∀ p requests, admits p requests → ∀ text ∈ H.scored secrets.1 requests, relation (μ p) text.1 text.2 ↔ P.ValidOutput secrets.1 text.1 text.2)
    (admitted : ∀ p requests, admits p requests → admits' (μ p) (classed H secrets.1 requests))
    (verdicts : ∀ p requests, admits p requests → reports (μ p) (classed H secrets.1 requests) =
      (List.range (P.maxBatchSize p)).map (P.bitsAt p secrets.1 secrets.2 (H.scored secrets.1 requests)))
    (widest : Widest P secrets.1) (few : (withWorkFallback P.indexer).QueryBound u) {first : VerifiableInference.RandomizedOracleAlgorithm Y} {y : Hash → Y} (law : ∀ h, first.run h = PMF.pure (y h))
    {s : Y → VerifiableInference.Service (shownProofs Mode)} {one}
    (c : ∀ h, ∃ R, Couples (firstService H secrets) ((also (plainWrapper μ) (Made P)).service (((s (y h)).recast (publishing P _)).grading (scoring H secrets.1))) ⟨admits, batches, queries, bitChecks⟩ h R) {sim}
    (z : VerifiableInference.ZeroKnowledgeBy sim (.after first s) (tellsOf relation fun m l => (reports m l).take 1) ⟨admits', batches, queries + batches + u, bitChecks⟩ ε) :
    ZeroKnowledgeBy (firstSim μ one sim) (firstService H secrets) (firstLeak H secrets) ⟨admits, batches, queries, bitChecks⟩ ε := by
  refine ((SameViews.of_couples fun h => couples_under _ (s := fun y => ((s y).recast (publishing P _)).grading (scoring H secrets.1)) (law h) (c h)).zeroKnowledgeBy ..).2 ?_
  have z := Recast.hidesAfter (R := fun _ : Y => publishing P (shownProofs Mode)) (one := one) (same := fun _ => rfl) (limits := ⟨admits', batches, queries + batches, bitChecks⟩) (admits := admits') (a := u) (b := 0)
    (fun _ => rfl) (fun _ _ _ _ => id) (fun _ _ _ => rfl) (fun _ => ⟨fun _ _ => by
      rw [publishing, ← DeterministicAlgorithm.toSrc_toRandomized, RandomizedAlgorithm.queryBound_toSrc]; exact few, fun _ _ _ => trivial⟩) z
  have z := gradedAfter (scoring H secrets.1) z (admits := fun m l => admits' m (l.map ((scoring H secrets.1).tag m))) (fun _ _ => id) fun _ _ => trivial
  refine Wrapper.Wrapper.zeroKnowledgeBy _ _ _ ⟨fun p l a => ?_, le_rfl, le_rfl, .inl le_rfl⟩ (fun b a => ?_) z
  · exact (congrArg (admits' (μ p)) (tag_eq H secrets.1 (μ p) l)).mpr (admitted p l a)
  · unfold VerifiableInference.Labels.leak firstLeak HonestProvers.leakWithBits
    erw [tells_eq H secrets.1 widest b (μ b.mode) (related _ _ a), labels_eq H secrets.1 b (μ b.mode), verdicts _ _ a]
    simp only [PMF.pure_map]; rfl

end Proofs.Steps
