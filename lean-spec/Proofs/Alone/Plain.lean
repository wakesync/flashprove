-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Keyed.FromHeld
import Proofs.Prover.Hides

/-! A protocol whose batches have no index: the page's service shows the implementation's files, with the first proofs under their keys. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical ENNReal
namespace Proofs.Alone.Plain
open Statements Proofs.Prover
open VerifiableInference (ServiceTypes RandomizedOracleAlgorithm)
open FlashProve.Compiler (Protocol Strategies Honest bitsOf besideSetup endRule proofsOnly)
open Proofs.Wrapper (Wrapper SameViews Couples)
open VerifiableInference (Recast)

variable {P : HolographicProtocol} {H : HonestProvers P} {secrets : P.Secrets}
  {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  {μ : P.BatchLayout → T.Mode} {Good : P.BatchLayout → Texts → Prop} {x : Secrets}

theorem indexer_eq (plain : P.indices = []) (h p) : P.indexer.evaluate h p = {} := by
  rw [HolographicProtocol.indexer, plain]; rfl

variable (H secrets μ Good x) in
/-- The implementation publishes these files, and writes the same batches. -/
structure Writes (side : Strategies protocol Secrets Tape) (hash : Hash) (ρ : H.Tape) (ρ' : Option H.LinkTape) (releases : CommitOutput × CommitOutput) (r : T.Randomness) (l : SrcFiles) : Prop where
  release : ∀ mode, (side.release mode x r).evaluate (ruledHash hash) = (releases.1.commitment, [l])
  empty : l.client = []
  batch : ∀ p texts, Good p texts → Coupled (fun (τ : H.BatchTape × Salts) t =>
      let made := (P.proveBatch p {} releases texts (H.onlineProver p secrets ρ ρ' τ.1 texts) τ.2).evaluate (ruledHash hash)
      ∀ slot < P.maxBatchSize p, (side.prove (μ p) x r t texts fun _ => FlashProve.Compiler.littleEndian 32 0).evaluate (ruledHash hash) slot =
        ({ l with batch := made.1, client := (made.2 slot).1 }, (made.2 slot).2))
    (salted (H.sampleBatchTape p) 40 hash) ((side.seededTape (μ p)).run (ruledHash hash))

section
variable {Report : Type}
theorem batch_coupled (honest : Honest protocol Secrets Tape Report) (slot : ∀ mode (t : Tape mode) i, honest.slot t i = i)
    (plain : P.indices = []) {h : Hash} {state : H.State} {r setup p requests l}
    (serving : Writes H secrets μ Good x honest.toStrategies h state.ρ state.ρ' state.releases r l)
    (published : state.published = pageFiles setup l)
    (suits : Suits H secrets Good (honest.relation x (μ p)) (protocol (μ p)).slots p requests)
    (theirs : List VerifiableInference.ClientRequest)
    (texts : (theirs.map fun q => (q.prompt, q.output)) = H.scored secrets.1 requests) (bitChecks) :
    Coupled (fun (a : (IndexKey × Bytes) × (ℕ → ProofStrings) × H.State)
        (b : SrcBatchFile × (ℕ → ℕ × Option Bytes) × T.Randomness × List (SrcFiles × List Bytes × List Report)) =>
      a.1 = ({}, b.1.1.batch) ∧
      (∀ i < requests.length, a.2.1 i = pagePackage setup b.1 (h (bitsOf (tagged 9 b.1.1.batch))) (b.2.1 i)) ∧
      ∃ e, a.2.2 = { state with openings := state.openings ++ [pageEvidence setup e] } ∧ b.2.2 = (r, bitChecks ++ [e]))
      (((H.service secrets).batch state p requests).run h)
      (((honest.service x).batch (r, bitChecks) (μ p) theirs).run (ruledHash h)) := by
  refine (congrArg (Coupled _ · _) (run_batch (secrets := secrets) h state p requests)).mpr ?_
  simp only [Honest.service, Src.run_bind, Src.run_step, PMF.pure_bind, Src.run_pure, texts, slot]
  refine (serving.batch p _ suits.good).map fun τ _ t _ same => ?_
  rw [indexer_eq plain]
  dsimp only at same ⊢
  have name := fun i lt => Protocol.proved_name (protocol (μ p)) (honest.committers (μ p) x r)
    (honest.strategy (μ p) x r t (H.scored secrets.1 requests)) (fun _ => FlashProve.Compiler.littleEndian 32 0) (ruledHash h) (slot := i) lt
  unfold Strategies.prove at same ⊢
  generalize ((protocol (μ p)).prove _ _ _).evaluate (ruledHash h) = files at same name ⊢
  generalize (P.proveBatch p _ _ _ _ _).evaluate (ruledHash h) = made at same ⊢
  have shared : pageFiles setup { (files 0).1 with client := [] } = { state.published with batch := made.1 } := by
    rw [same 0 suits.some, published, ← serving.empty]; exact pageFiles_batch setup l made.1
  have file : (files 0).1.batch = made.1 := by rw [same 0 suits.some]
  refine ⟨Prod.ext rfl file.symm, fun i lt => ?_, _, ?_, rfl⟩
  · have lt := lt.trans_le suits.few
    simp only [handedOut, pagePackage, suits.iff]
    split
    · rw [Option.elim_some]; erw [shared]; rw [same i lt]
    · rw [Option.elim_none, if_pos (suits.slots ▸ lt), file, ruledHash_nine]
      erw [← name i (suits.slots ▸ lt)]
      rw [same i lt]
  · simp only [handedOut, pageEvidence]
    erw [shared]
    rw [List.map_congr_left (g := fun slot => (files slot).2) fun i m => by rw [same i (List.mem_range.1 m)], suits.slots]

variable (H secrets μ Good x) in
structure Related (side : Strategies protocol Secrets Tape) (h : Hash) (setup : Setups) (state : H.State)
    (s : T.Randomness × List (SrcFiles × List Bytes × List Report)) : Prop where
  serving : ∃ l, Writes H secrets μ Good x side h state.ρ state.ρ' state.releases s.1 l ∧ state.published = pageFiles setup l
  bitChecks : state.openings = s.2.map (pageEvidence setup)

variable {honest : Honest protocol Secrets Tape Report} {h : Hash} {setup : Setups}

theorem Related.batch (slot : ∀ mode (t : Tape mode) i, honest.slot t i = i) (plain : P.indices = []) {state s p requests}
    (k : Related H secrets μ Good x honest.toStrategies h setup state s)
    (suits : Suits H secrets Good (honest.relation x (μ p)) (protocol (μ p)).slots p requests)
    (theirs : List VerifiableInference.ClientRequest)
    (texts : (theirs.map fun q => (q.prompt, q.output)) = H.scored secrets.1 requests) :
    Coupled (fun (a : (IndexKey × Bytes) × (ℕ → ProofStrings) × H.State)
        (b : SrcBatchFile × (ℕ → ℕ × Option Bytes) × T.Randomness × List (SrcFiles × List Bytes × List Report)) =>
      a.1 = ({}, b.1.1.batch) ∧
      (∀ i < requests.length, a.2.1 i = pagePackage setup b.1 (h (bitsOf (tagged 9 b.1.1.batch))) (b.2.1 i)) ∧
      Related H secrets μ Good x honest.toStrategies h setup a.2.2 b.2.2 ∧ b.2.2.2.length = s.2.length + 1)
      (((H.service secrets).batch state p requests).run h) (((honest.service x).batch s (μ p) theirs).run (ruledHash h)) := by
  obtain ⟨l, serving, published⟩ := k.serving
  refine (batch_coupled honest slot plain serving published suits theirs texts s.2).mono
    fun a _ b _ ⟨file, packages, e, ea, eb⟩ => ⟨file, packages, ?_⟩
  rw [ea, eb]
  exact ⟨⟨⟨l, serving, published⟩, by simp [k.bitChecks]⟩, List.length_append⟩

end

section
variable {Mode : Type} (μ : P.BatchLayout → Mode)
abbrev face (Mode : Type) := proofsOnly Mode (List SrcFiles) ℕ
/-- The start also makes the first proofs anew. -/
def adding (Mode : Type) (more : Keyed.More) : Recast (face Mode) Mode (List SrcFiles × Setups) (face Mode).BatchFile :=
  ⟨Setups, fun c l => more c (firstFiles l), Prod.mk, fun _ => id, id, fun _ _ => rfl, fun _ _ f => pure (f, id), fun _ => id⟩
abbrev shown (Mode : Type) := (face Mode).as Mode (List SrcFiles × Setups) (face Mode).BatchFile

/-- The rewriting for the implementation's service of proofs alone. -/
@[reducible] def plainWrapper : Wrapper (shown Mode) P.interface where
  State := Setups
  mode := μ
  ask _ := ()
  start l := (pageFiles l.2 (firstFiles l.1), l.2)
  input file := some (bitsOf (tagged 9 file.1.batch))
  batch setup _ file digest := (({}, file.1.batch), pagePackage setup file digest, setup)
  part setup _ := pageEvidence setup

def plainSimulator {Y : Type} (sim : VerifiableInference.ServiceSimulator ((shown Mode).also Y) (List Bool × List ℕ) (List ℕ)) :
    ServiceSimulator P.interface (List (Option ℕ × ℕ)) (List ℕ) :=
  ((plainWrapper μ).under Y).simulator (sim.grading classes)
    (fun _ _ told => (told.map (·.1), told.map (·.1.isSome), told.map (·.2))) fun _ => id
end

section
variable {honest : Honest protocol Secrets Tape ℕ} (slot : ∀ mode (t : Tape mode) i, honest.slot t i = i) (plain : P.indices = []) {more h} (pasting : Keyed.Pasting P more (ruledHash h))
include slot plain pasting

theorem couples (k : Realizes (H.direct (P.commitKeys (ruledHash h))) secrets μ Good x honest.toStrategies honest.sample) {limits : Limits P.BatchLayout}
    (suits : ∀ p requests, limits.admits p requests → Suits H secrets Good (honest.relation x (μ p)) (protocol (μ p)).slots p requests) :
    ∃ R, Couples (H.service secrets) ((plainWrapper μ).service ((((honest.service x).recast (adding T.Mode more)).underRule endRule).grading (scoring H secrets.1))) limits h R := by
  refine ⟨fun _ s t => t.1.2.1.length = t.1.2.2.2.length ∧ Related H secrets μ Good x honest.toStrategies h t.2 s t.1.2.2, ?_, ?_, ?_⟩
  · rw [Wrapper.Wrapper.run_start]; erw [run_endRuled, recast_start, PMF.map_comp]
    rw [run_start, run_honest_start, PMF.map_comp]
    refine (k h).map fun a m r _ k => ?_
    obtain ⟨e, -, -⟩ := Keyed.first_lifted (H := H) pasting (salted_full m) k.shaped k.once
    have mark := releases_head (H := H.direct (P.commitKeys (ruledHash h))) (secrets := secrets) a.1 none a.2 a.2 (ruledHash h)
    dsimp only [Function.comp, startState, adding] at e ⊢
    rw [k.release, e]
    generalize ((H.direct (P.commitKeys (ruledHash h))).commitOutputs secrets a.1 none a.2 a.2).evaluate (ruledHash h) = bare at *
    have shows (s) : publishedStrings none (Keyed.lifted s true bare) = pageFiles s (srcFiles bare) := by
      simp only [pageFiles, srcFiles, mark]; rfl
    exact ⟨rfl, shows _, rfl, ⟨_, ⟨k.release, rfl, k.batch⟩, shows _⟩, rfl⟩
  · rintro n s ⟨⟨u, news, t⟩, setup⟩ p requests ⟨long, related⟩ _ admitted
    rw [Wrapper.Wrapper.run_batch]; erw [run_endRuled, recast_batch, PMF.map_comp]
    refine (related.batch slot plain (suits p requests admitted) _ (by erw [tag_eq]; exact texts_classed ..)).map_right fun a b r =>
      ⟨r.1, r.2.1, List.length_append.trans ((congrArg (· + 1) long).trans r.2.2.2.symm), r.2.2.1⟩
  · rintro n s ⟨⟨k, news, t⟩, setup⟩ i ⟨⟩ ⟨long, related⟩ _
    rw [Wrapper.Wrapper.run_bitCheck]; erw [run_endRuled, recast_part, PMF.pure_map, PMF.pure_map]
    refine Coupled.pure ⟨?_, long, related⟩
    dsimp only at long ⊢; rw [related.bitChecks, List.getElem?_map]
    by_cases lt : i < news.length
    · rw [List.getElem?_eq_getElem lt]; cases t.2[i]? <;> rfl
    · rw [List.getElem?_eq_none (not_lt.1 lt), List.getElem?_eq_none (long ▸ not_lt.1 lt)]; rfl
end

variable {Mode Y : Type} {μ : P.BatchLayout → Mode} {relation : Mode → List Token → List Token → Prop} {reports : Mode → List VerifiableInference.ClientRequest → List ℕ}
  {admits : P.BatchLayout → List ClientRequest → Prop} {admits' : Mode → List VerifiableInference.ClientRequest → Prop} {batches queries bitChecks : ℕ} {ε : ℝ≥0∞}
  (related : ∀ p requests, admits p requests → ∀ text ∈ H.scored secrets.1 requests, relation (μ p) text.1 text.2 ↔ P.ValidOutput secrets.1 text.1 text.2)
  (admitted : ∀ p requests, admits p requests → admits' (μ p) (classed H secrets.1 requests))
  (verdicts : ∀ p requests, admits p requests → reports (μ p) (classed H secrets.1 requests) =
    (List.range (P.maxBatchSize p)).map (P.bitsAt p secrets.1 secrets.2 (H.scored secrets.1 requests)))
  (widest : Widest P secrets.1) {first : RandomizedOracleAlgorithm Y} {y : Hash → Y} (one : ∀ h, first.run h = PMF.pure (y h))
include related admitted verdicts widest one

theorem hides_plain {s : Y → VerifiableInference.Service (shown Mode)}
    (c : ∀ h, ∃ R, Couples (H.service secrets) ((plainWrapper μ).service ((s (y h)).grading (scoring H secrets.1))) ⟨admits, batches, queries, bitChecks⟩ h R) {sim}
    (z : VerifiableInference.ZeroKnowledgeBy sim (.after first s) (tellsOf relation reports) ⟨admits', batches, queries + batches, bitChecks⟩ ε) :
    ZeroKnowledgeBy (plainSimulator μ sim) (H.service secrets) (H.leakWithBits secrets) ⟨admits, batches, queries, bitChecks⟩ ε := by
  refine ((SameViews.of_couples fun h => couples_under _ (s := fun y => (s y).grading (scoring H secrets.1)) (one h) (c h)).zeroKnowledgeBy ..).2 ?_
  have z := gradedAfter (scoring H secrets.1) z (admits := fun m l => admits' m (l.map ((scoring H secrets.1).tag m))) (fun _ _ => id) fun _ _ => trivial
  exact Wrapper.Wrapper.zeroKnowledgeBy _ _ _ ⟨fun p l a => (congrArg (admits' (μ p)) (tag_eq H secrets.1 (μ p) l)).mpr (admitted p l a), le_rfl, le_rfl, .inl le_rfl⟩
    (leaks_plain related verdicts widest) z

end Proofs.Alone.Plain
