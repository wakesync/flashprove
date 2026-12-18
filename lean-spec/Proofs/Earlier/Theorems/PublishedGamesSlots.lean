-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.CompareBoxes
import Statements.Code.PublishedBoxes
import Proofs.Earlier.Page.PublishedGamesSlots
import Proofs.Family.Expand
import Proofs.Family.PublishedGamesSlots
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
open KL
open KL.Eval (Scored)

/-! **Score and safeguard bits take few values.** -/
theorem revealedValuesAreBounded (spec : Dsl.Spec) (D : Scored)
    (names : List String) (r : Eval.Request) :
    {(score, bits) : Eval.Score × List (String × Bool) |
      bits.map Prod.fst = names ∧
      ∃ M, ∃ B : Eval.ConstraintSet,
        (∃ label, (label, .scored D) ∈ B.items) ∧
        Eval.IsValid spec M B { r with score } bits}.encard ≤
      2 * D.sum_levels.length * D.outlier_levels.length *
        2 ^ names.length := by
  with_reducible_and_instances exact @Bridged.revealedValuesAreBounded spec D names r

/-! **At temperature 256 and sum levels 4 to 64, an accepted output is one of few, apart from permissive seeds.** -/
theorem acceptedOutputsAreOneOfFew :
    ∃ X : PublishedExtractors, X.Interoperable ∧ ∀ files,
    (publishedProtocols files).AreKnowledgeSound X ∧
    ∀ name : Published,
    let P := (publishedProtocols files).protocol name
    let spec := name.claim.spec
    ∀ (L s : ℕ),
    let Submission := ProofRequest × P.iop.Proof × Bytes
    let respond (C : Commitment) : Submission → DeterministicAlgorithm Bool
      | (r, proof, opening) => decides (P.iop.checkAll C
          proof.strings.safeguardCommitment r proof opening)
    let behavior w := Eval.eval spec (P.model w)
    ∀ (tC tP k : ℕ) (adversary : StatefulAdversary Unit (Commitment × List ℕ)
      tC ((seed : ℕ) → BoundedAdaptive tP k Submission Bool)),
    Prob (do
        let (((C, prompt), state), tr) ← (adversary.committer ()).val.withTrace
        let draw ← RandomizedAlgorithm.sample (2 ^ 256 - 1) .done
        let seed : ℕ := draw.val
        let responses ← (adversary.prover state seed).val.run (respond C)
        pure (∃ request rest, ((request, rest), true) ∈ responses ∧
          ∃ r, request.Carries r ∧
          (r.prompt = prompt ∧ r.seed = seed ∧ r.temperature = 256 ∧
            r.text.length ≤ L) ∧
          ∃ a ∈ r.score.sum_level, a ∈ [4, 8, 16, 32, 64] ∧
            ¬ ∃ M ∈ X.model name C tr, Eval.IsMember spec M ∧
              let m := r.reply.length
              let close := closeReplies (Eval.eval spec M)
                (Eval.noiseNumber seed) prompt m a
              r.reply ∈ close ∧ close.ncard < 2 ^ s * replyBound m a))
      {won | won} ≤ knowledgeErrorForMany 1 tC tP k +
        permissiveShare (.range behavior) L s Eval.noiseNumber := by
  with_reducible_and_instances exact @Bridged.acceptedOutputsAreOneOfFew

/-! **A record group that passes the aggregate score test has bounded logit gaps.** -/
theorem passingRecordGroupsBoundGaps (group : KL.Final.Record)
    (passes : verifierTools.aggregateScoreTest group)
    (D : Scored) (standard : IsStandard D) (run : Eval.Run)
    (valid : ∀ r ∈ group.lines, r.score.isSome →
      ∃ score, ShowsMetScore D run r score) :
    let judged (r : KL.Final.Line) : Bool := !r.probe
    let R := group.lines.filter judged
    let L := lossOf run
    let M := outputTokens
    (∀ r ∈ group.lines, r.score.isSome ∧ (r.beyond.isSome ∨
      group.edge + 1 < r.prompt.length + M [r] → L [r] = 0)) ∧
    (∀ r ∈ R, r.reply ≠ [] ∧ r.ending ≠ "") ∧
    (let sampled (r : KL.Final.Line) : Bool := r.temperature ≠ 0
    let seed (r : KL.Final.Line) : ℕ :=
      Nat.ofDigits 256 (r.seed.toList.map UInt8.toNat)
    ((R.filter sampled).map seed).Nodup) ∧
    5 * L R ≤ 1024 * (M R + 40 * R.length) ∧
    let finished (r : KL.Final.Line) : Bool := r.ending = "finished"
    let whole (r : KL.Final.Line) : Bool := !r.cut ∧ r.temperature ∈ [0, 256]
    let large (gap : ℤ) : Bool := 512 ≤ gap
    let endsLarge (r : KL.Final.Line) := (gapsOf run r).getLast?.any large
    let F := R.filter finished
    let F' := F.filter whole
    (∀ r ∈ F, M [r] = 1 → L [r] < 512) ∧
    F'.countP endsLarge ≤ 3 + 24 * F'.length / 1000 ∧
    let X (r : KL.Final.Line) : Bool :=
      let (G, _) := r.score.getD 0
      64 * (M [r] + 128) < G
    R.countP X ≤ 3 + 64 * R.length / 1000 ∧
    M (R.filter X) ≤ M R / 20 ∧
    let enough (S : List KL.Final.Line) : Bool := 30 ≤ S.length
    let clipped (gap : ℤ) : Bool := gap ≤ 2816
    let allClipped (r : KL.Final.Line) := (gapsOf run r).all clipped
    let samples := ([0, 256].map (sampleOf group)).filter enough
    samples ≠ [] ∧ ∀ S ∈ samples,
      64 * S.length ≤ M S ∧ M S ≤ 1024 * S.length ∧
      L S ≤ 228 * M S ∧
      S.length ≤ 5 * S.countP allClipped ∧
      let outside (r : KL.Final.Line) := !X r
      S.countP X ≤ 1 + S.length / 100 ∧
      M (S.filter X) ≤ min (M S / 20) (1024 + M S / 250) ∧
      L (S.filter outside) + 128 * M (S.filter X) ≤
        31 * (M S + 128 * S.length) ∧
      let share (r : KL.Final.Line) : ℚ :=
        min ((L [r] : ℚ) / (M [r] + min (M [r]) 128 : ℕ)) 128
      (S.map share).sum ≤ 31 * S.length := by
  with_reducible_and_instances exact @Bridged.passingRecordGroupsBoundGaps group passes D standard run valid

/-! **On cache files, the Lean verifier program accepts only what the explicit verifiers accept.** -/
theorem cachedVerifierAcceptsNoMore
    (files : AuxiliaryFiles) (keys : Bytes) :
    ∀ name i, ∃ key weightsKey safeguardKey,
      ∀ written read layout C strings requests bySlot,
        (cachedVerifier files).accepts written read name i keys layout C
          strings requests bySlot →
        explicitSlotVerifier files name (logging := false) i layout key C
            { strings with
              weights.key := weightsKey, safeguard.key := safeguardKey }
            requests bySlot =
          (.replicate requests.length true,
            .replicate bySlot.length true) ∨
        written ≠ read ∧ (hash written).evaluate blake2bHash =
          (hash read).evaluate blake2bHash := by
  with_reducible_and_instances exact @Bridged.cachedVerifierAcceptsNoMore _ files keys

/-! **Request segments cover the prompt and the output.** -/
theorem requestSegmentsCover (first w : ℕ) (wide : 2 ≤ w)
    (r : Eval.Request) :
    let pieces := requestPieces first w r
    (∀ l : List ℕ, l.length ≤ w ⌈/⌉ 4 →
      (l <:+: r.prompt → ∃ x ∈ pieces, l <:+: x.prompt) ∧
      (l <:+: r.reply → ∃ x ∈ pieces, l <:+: x.reply)) ∧
    (∀ (R : Eval.Run) added, w + 1 + added ≤ R.context →
      (∀ u ∈ first :: r.text, u < R.vocab) →
      ∀ x ∈ pieces, x.WellFormed R (some first) added) ∧
    let parts (x : Eval.Request) := (x.prompt, x.reply, x.seed, x.temperature)
    ∀ k, verifierTools.cutRequest first (w + 1) k r.prompt r.reply =
      pieces[k]?.map parts := by
  with_reducible_and_instances exact @Bridged.requestSegmentsCover first w wide r

/-! **Commit proofs are knowledge sound on matrices, and some matrices encode no secret.** -/
theorem publishedCommitProofsAreSoundOnMatrices :
    ∃ X : PublishedExtractors, X.Interoperable ∧ ∀ files,
    (publishedProtocols files).AreKnowledgeSound X ∧
    ∀ name : Published,
    let P := (publishedProtocols files).protocol name
    let S := P.iop.weights
    let S' := P.iop.safeguard
      ∃ size size' : MatrixSize,
      (∀ string, (∀ w ρ, ∃ M, S.HasMatrix size w ρ M string) ∧
        ∀ g ρ, ∃ M, S'.HasMatrix size' g ρ M string) ∧
      let ε tC tP := 2 * knowledgeError tC tP
      P.iop.MatricesKnowledgeSound S size (ofSafeguard := false) P.model
        (X.model name) ε ∧
      P.iop.MatricesKnowledgeSound S' size' (ofSafeguard := true)
        P.constraints (X.constraints name) ε ∧
      let Excludes {Secret} (S : Encoding Secret) size :=
        let Encodes M := ∃ x ρ, ∀ string, S.HasMatrix size x ρ M string
        ∃ M M', ∃ a : Scalar, Encodes M ∧ Encodes M' ∧
          ¬ Encodes (a • M + (1 - a) • M')
      Excludes S size ∧ Excludes S' size' := by
  with_reducible_and_instances exact @Bridged.publishedCommitProofsAreSoundOnMatrices _

/-! **A commitment fixes its commit-key label.** -/
theorem commitmentFixesCommitKeyLabel {Secret Secret' : Type}
    (S : Encoding Secret) (S' : Encoding Secret') (hash : Hash)
    (C : Commitment) (head head' : Bytes)
    (passes : ∃ ofSafeguard linking draw key π,
      (S.verify ofSafeguard linking draw key (C, head) π).evaluate hash)
    (passes' : ∃ ofSafeguard linking draw key π,
      (S'.verify ofSafeguard linking draw key (C, head') π).evaluate hash) :
    let x := tagged 7 (S.label ++ (head.drop 2).take 32)
    let x' := tagged 7 (S'.label ++ (head'.drop 2).take 32)
    S.label = S'.label ∨
      x ≠ x' ∧ (digestOf x).evaluate hash = (digestOf x').evaluate hash := by
  with_reducible_and_instances exact @Bridged.commitmentFixesCommitKeyLabel Secret Secret' S S' hash C head head' passes passes'

/-! **With stable extractors, the games also hold for commitments that are announced at different times.** -/
theorem commitmentsAnnouncedInStages {claim} (P : ExplicitProtocol claim)
    (i : ℕ) (small : P.iop.generateKeys.toRandomized.QueryBound i)
    (E : Commitment → Trace → Option Eval.LanguageModel)
    (E' : Commitment → Trace → Option Eval.ConstraintSet)
    (δ : ℕ → ℝ≥0∞) (ε : (tC tP : ℕ) → ℝ≥0∞) {Output : Type}
    (check : P.iop.Keys → (cm cm' : Commitment × Bytes) → Output →
      DeterministicAlgorithm Bool)
    (Fails : Option Eval.LanguageModel → Option Eval.ConstraintSet → Output →
      Prop) :
    let both C tr := (E C tr, E' C tr)
    let WithHeader := Commitment × Bytes
    StableExtractor both δ →
    (∀ (tC tP : ℕ) (adversary : StatefulAdversary P.iop.Keys
        (WithHeader × WithHeader) tC (Bounded tP Output)),
      Prob (do
          let (some (keys, ((C, head), (C', head')), state), tr) ←
            (afterIndexer P.iop.generateKeys adversary.committer).withTrace
            | pure False
          let output ← (adversary.prover state).val
          let passes ← (check keys (C, head) (C', head') output).toRandomized
          pure (passes = true ∧ Fails (E C tr) (E' C' tr) output))
        {won | won} ≤ ε tC tP) →
    ∀ (t : ℕ) (adversary :
        P.iop.Keys → Bounded t (WithHeader × WithHeader × Output)),
      Prob (do
          let (some (keys, (C, head), (C', head'), output), tr) ←
            (afterIndexer P.iop.generateKeys adversary).withTrace | pure False
          let passes ← (check keys (C, head) (C', head') output).toRandomized
          let After (D : Commitment) (tr' : Trace) :=
            tr' <+: tr ∧ List.ofFn D ∈ tr'.queries
          pure (passes = true ∧ ¬ ∃ M B,
            (∀ tr', After C tr' → E C tr' = M) ∧
            (∀ tr', After C' tr' → E' C' tr' = B) ∧ ¬ Fails M B output))
        {won | won} ≤ ε t 0 + δ (i + t) := by
  with_reducible_and_instances exact @Bridged.commitmentsAnnouncedInStages claim P i small E E' δ ε Output check Fails

/-! **An accepted request is well formed, and its slot fixes it up to the score.** -/
theorem publishedSlotsBindRequests
    (files : AuxiliaryFiles) (name : Published) :
    let P := ((publishedProtocols files).protocol name).iop
    (∃ shapes,
      ((publishedProtocols files).protocol name).FormsBatches shapes ∧
      ∀ hash C C' r proof opening,
      (decides (P.checkAll C C' r proof opening)).evaluate hash = true →
      let B := shapes.shape (P.indexOf proof.layout)
      r.WellFormed name.claim.spec (B.longestIn B.positions)) ∧
    ∀ (t : ℕ) (adversary : Bounded t ((Commitment × Commitment) ×
        P.Proof × (Bool → ProofRequest × Bytes × Bytes))),
      Prob (do
          let ((C, C'), (p, key, strings), sent) ← adversary.val
          let passes (second : Bool) :=
            let (r, slotString, opening) := sent second
            (decides (P.checkAll C C' r
              (p, key, { strings with slotString }) opening)).toRandomized
          let slot (second : Bool) :=
            let (_, slotString, _) := sent second; slotNumber slotString
          let rest (second : Bool) :=
            let (r, _) := sent second; ({ r with score := 0 } : ProofRequest)
          pure ((← passes (second := false)) ∧ (← passes (second := true)) ∧
            slot (second := false) = slot (second := true) ∧
            rest (second := false) ≠ rest (second := true)))
        {won | won} ≤ bindingError t 0 := by
  with_reducible_and_instances exact @Bridged.publishedSlotsBindRequests files name

/-! **Knowledge soundness survives access to the check without prompt and output.** -/
theorem publishedKnowledgeSoundBesideBitsCheck :
    ∃ X : PublishedExtractors, X.Interoperable ∧ ∀ files,
    (publishedProtocols files).AreKnowledgeSound X ∧
    let S := publishedProtocols files
    ∀ (l tC tP k : ℕ) (adversary : StatefulAdversary Unit
        (Commitment × (Fin l → Commitment)) tC
        (BoundedAdaptive tP k S.Submission (Bool × Bool))),
      Prob (do
          let (((C, named), state), tr) ←
            (adversary.committer ()).val.withTrace
          let responses ←
            (adversary.prover state).val.run (S.respondWithBits C)
          pure (∃ submission b', (submission, (true, b')) ∈ responses ∧
            ¬ S.ExtractionSucceeds X C named tr submission))
        {won | won} ≤ knowledgeErrorForMany l tC tP k := by
  with_reducible_and_instances exact @Bridged.publishedKnowledgeSoundBesideBitsCheck

/-! **The check of prompt and output and the check of safeguard bits combine by the batch digest.** -/
theorem publishedChecksCombineByBatchDigest :
    ∃ X : PublishedExtractors, X.Interoperable ∧ ∀ files,
    (publishedProtocols files).AreKnowledgeSound X ∧
    ∀ name : Published,
    let protocol := (publishedProtocols files).protocol name
    let P := protocol.iop
      ∀ (tC tP k : ℕ) (adversary : StatefulAdversary Unit
          (Commitment × Commitment) tC
          (BoundedAdaptive tP k P.DigestSubmission Bool)),
        Prob (do
            let (((C, C'), state), tr) ←
              (adversary.committer ()).val.withTrace
            let responses ←
              (adversary.prover state).val.run (P.respondByDigest C C')
            pure (∃ digest π r π' x,
              P.Allows π.layout (r.score :: r.prompt) ∧
              ((π, digest, .inl r), true) ∈ responses ∧
              ((π', digest, .inr x), true) ∈ responses ∧
              x.slot = slotNumber π.strings.slotString ∧
              ¬ ∃ w g, protocol.model w ∈ X.model name C tr ∧
                protocol.constraints g ∈ X.constraints name C' tr ∧
                protocol.IsValid (w, g) { r with bits := x.bits }))
          {won | won} ≤ knowledgeErrorForOneProtocol tC tP k := by
  with_reducible_and_instances exact @Bridged.publishedChecksCombineByBatchDigest

/-! **An explicit verifier also runs the check without prompt and output.** -/
theorem explicitSlotVerifiersDecideAsCompiled
    (files : AuxiliaryFiles) (name : Published) :
    let P := ((publishedProtocols files).protocol name).iop
    (∃ read : (variant : ℕ) → Option Bytes → Option P.BatchLayout,
      ((∀ p, ∃ i bytes, read i bytes = some p) ∧
        ∀ i bytes, ∀ p ∈ read i bytes, P.indexOf p = i ∧
          ∃ label, P.describe p = (label, bytes.getD [])) ∧
      ∀ logging i bytes key C strings requests bySlot,
        let decisions := requests.map (P.decision (read i bytes) key C strings)
        explicitVerifier files name logging i bytes key C strings requests =
          decisions ∧
        explicitSlotVerifier files name logging i bytes key C strings requests
            bySlot =
          (decisions,
            bySlot.map (P.slotDecision (read i bytes) key C strings))) ∧
    ∀ C C' x proof, (P.checkWithoutMessages C C' x
      proof).run.toRandomized.QueryBound (2 ^ 49) := by
  with_reducible_and_instances exact @Bridged.explicitSlotVerifiersDecideAsCompiled _ files name

/-! **Batch provers with opened slots are complete and zero knowledge.** -/
theorem publishedSlotOpeningIsZeroKnowledge
    (files : AuxiliaryFiles) (name : Published) :
    let P := (publishedProtocols files).protocol name
    ∀ chosen, name.claim.bound.Covers chosen → ∃ simulator, ∀ x ∈ P.provers,
      let Z := (P.iop.batchProver P.IsValid x.provers chosen
        .univ).openingSlots id DisclosedStep.disclosing
      (∀ hash, ∀ keys ∈ P.iop.generateKeys.evaluate hash,
        ∀ t k (session : Z.Session t k),
        ∀ view ∈ ((session.real keys).run hash).support,
          P.iop.OpenedPass session.secrets.val hash keys view.key
            view.proofs) ∧
      HoldsWithBatchErrors (Z.IsZeroKnowledge P.iop.generateKeys simulator)
        chosen.links := by
  with_reducible_and_instances exact @Bridged.publishedSlotOpeningIsZeroKnowledge files name

/-! **Bound-enforcing batch provers may open slots at any later time.** -/
theorem publishedLateSlotOpeningIsZeroKnowledge
    (files : AuxiliaryFiles) (name : Published)
    (chosen) (covered : name.claim.bound.Covers chosen) :
    let protocol := (publishedProtocols files).protocol name
    let P := protocol.iop
    let Z (x : JoiningProvers P) steps := P.slotOpeningProver
      protocol.IsCorrectlyScored x.provers chosen .univ steps
    (let revealed (block : Dsl.Constraints) := block.reveal.length
    ∀ p w g messages slot, P.bitsAt p w g messages slot <
      2 ^ ((name.claim.spec.blocks.map revealed).sum + 1)) ∧
    (∀ x ∈ protocol.provers, ∀ steps,
      (Z x steps).QueryBound (2 ^ 66) (2 ^ 55) ∧
      ∀ hash, ∀ keys ∈ P.generateKeys.evaluate hash,
      ∀ held named C first proofs, ((C, first), proofs) ∈
          (Z x steps).possibleRuns hash keys (held, named) →
        let instructions := leftEntries proofs
        ((C, first), instructions) ∈ (P.boundEnforcingProver
          protocol.IsCorrectlyScored x.provers chosen .univ
            steps).possibleRuns hash keys (held, named) ∧
        let stringsOf : StepAnswer × Bytes → ProofStrings
          | ((strings, _), _) => strings
        ∀ i p slot bits answer,
          (.inr (i, p, slot, bits), answer) ∈ proofs → ∃ number earlier,
          (leftEntries instructions)[i]? = some (some (p, number), earlier) ∧
          earlier.map stringsOf = answer.map stringsOf ∧
          ∀ a ∈ answer, let ((strings, pairs), _) := a
            ∃ opening read, pairs = [([], opening)] ∧
            (decides (P.checkWithoutMessages C
              first.safeguardCommitment ⟨slot, read, opening⟩
              (p, keys.indexKey p, strings))).evaluate hash ∧
            (∀ r ∈ (named number)[slot]?,
              P.WellFormed (0 :: r.prompt) r.output →
                read = bits ∧ bits = r.bits) ∧
            ∀ r disclosed, (.inr (i, p, slot, r), some disclosed) ∈
                instructions → let ((_, pairs), _) := disclosed
              ∃ slotString, pairs = [(slotString, opening)] ∧
                slotNumber slotString = slot) ∧
    ∃ simulator : StatefulSimulator ..,
      (∀ state p number number',
        let S number := simulator.simulateProof state
          (.inl (.inl (some (p, number))))
        S number = S number') ∧
      ∀ x ∈ protocol.provers,
      let Hidden steps ζ := ∀ instances,
        (Z x steps).IsZeroKnowledge P.generateKeys simulator instances ζ
      HoldsWithBatchErrors Hidden chosen.links := by
  with_reducible_and_instances exact @Bridged.publishedLateSlotOpeningIsZeroKnowledge files name chosen covered

end Statements
