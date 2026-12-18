-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems of Theorems/PublishedSlots.lean as the page states them, for the proofs in Proofs/Family. -/
import Proofs.Earlier.Page.BatchCompiler
import Statements.Code.PublishedBoxes
import Statements.Code.SlotsBoxes
import Proofs.Earlier.Twins
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
open KL
open KL.Eval (Scored)

def Stated.publishedCommitProofsRejectNonSecrets : Prop :=
    ∃ E E', ∀ files, (publishedProtocols files).AreBindingAndSound E E' ∧
    ∀ name : Published,
    let P := (publishedProtocols files).protocol name
    let S := P.iop.weights
    let S' := P.iop.safeguard
      let X := P.batchExtractor (E name) (E' name)
      ∃ size size' : MatrixSize,
      (∀ string, (∀ w ρ, ∃ M, S.HasMatrix size w ρ M string) ∧
        ∀ g ρ, ∃ M, S'.HasMatrix size' g ρ M string) ∧
      let ε n := 2 * soundnessErrorForOne n
      X.RarelyFooled ε
        (fun _ (C, _) _ => S.passesOnMatrix size (ofSafeguard := false)
          P.iop.drawString C)
        (fun model _ (_, M, _) => ¬ ∃ w ρ, P.model w ∈ model ∧
          ∀ string, S.HasMatrix size w ρ M string) ∧
      X.RarelyFooled ε
        (fun _ _ (C', _) => S'.passesOnMatrix size' (ofSafeguard := true)
          P.iop.drawString C')
        (fun _ constraints (_, M, _) => ¬ ∃ g ρ,
          P.constraints g ∈ constraints ∧
          ∀ string, S'.HasMatrix size' g ρ M string) ∧
      let Excludes {Secret} (S : Encoding Secret) size :=
        let Encodes M := ∃ x ρ, ∀ string, S.HasMatrix size x ρ M string
        ∃ M M', ∃ a : Scalar, Encodes M ∧ Encodes M' ∧
          ¬ Encodes (a • M + (1 - a) • M')
      Excludes S size ∧ Excludes S' size'

def Stated.publishedOutputsAreOneOfFew : Prop :=
    ∃ E E', ∀ files, (publishedProtocols files).AreBindingAndSound E E' ∧
    ∀ name : Published,
    let P := (publishedProtocols files).protocol name
    let spec := name.claim.spec
    ∀ (L s : ℕ)
      (n n' k : ℕ) (committer : Bounded n (Commitment × List ℕ ×
        ((seed : ℕ) → {a : AdaptiveAdversary
          (ProofRequest × P.iop.Proof × Bytes) Bool // a.Bound n' k}))),
    Prob (do
        let ((C, prompt, adversary), Q) ← committer.val.withTrace
        let seed ← RandomizedAlgorithm.sample (2 ^ 256 - 1)
          fun draw => .done draw.val
        let run ← (adversary seed).val.run fun (r, proof, opening) =>
          decides (P.iop.checkAll C proof.strings.safeguardCommitment r proof
            opening)
        pure (∃ request rest, ((request, rest), true) ∈ run ∧
          ∃ r, request.Carries r ∧
          (r.prompt = prompt ∧ r.seed = seed ∧ r.temperature = 256 ∧
            r.text.length ≤ L) ∧
          ∃ a ∈ r.score.sum_level, a ∈ [4, 8, 16, 32, 64] ∧
            ¬ ∃ M ∈ E name C Q, Eval.IsMember spec M ∧ let m := r.reply.length
              let close := closeReplies (Eval.eval spec M)
                (Eval.noiseNumber seed) prompt m a
              r.reply ∈ close ∧ close.ncard < 2 ^ s * replyBound m a))
      {won | won} ≤ errorForAnyProtocol (n + n') k + permissiveShare
        (.range fun w => Eval.eval spec (P.model w)) L s
        Eval.noiseNumber

def Stated.publishedWeightsAreFew : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    let P := ((publishedProtocols files).protocol name).iop
    Finite P.Weights ∧ (Nat.card P.Weights).size ≤ 2 ^ 133

def Stated.passingRecordGroupsHaveSmallGaps : Prop :=
  ∀ (group : KL.Final.Record)
    (passes : verifierTools.aggregateScoreTest group)
    (D : Scored) (standard : IsStandard D) (run : Eval.Run)
    (valid : ∀ r ∈ group.lines, r.score.isSome →
      ∃ score, ShowsMetScore D run r score),
    let R := group.lines.filter (!·.probe)
    let L := lossOf run
    let M := outputTokens
    (∀ r ∈ group.lines, r.score.isSome ∧ (r.beyond.isSome ∨
      group.edge + 1 < r.prompt.length + M [r] → L [r] = 0)) ∧
    (∀ r ∈ R, r.reply ≠ [] ∧ r.ending ≠ "") ∧
    ((R.filter (·.temperature ≠ 0)).map
      fun r => Nat.ofDigits 256 (r.seed.toList.map (·.toNat))).Nodup ∧
    5 * L R ≤ 1024 * (M R + 40 * R.length) ∧
    let F := R.filter (·.ending = "finished")
    let F' := F.filter fun r => !r.cut ∧ r.temperature ∈ [0, 256]
    (∀ r ∈ F, M [r] = 1 → L [r] < 512) ∧
    (F'.countP fun r => (gapsOf run r).getLast?.any (512 ≤ ·)) ≤
      3 + 24 * F'.length / 1000 ∧
    let X (r : KL.Final.Line) : Bool :=
      let (G, _) := r.score.getD 0
      64 * (M [r] + 128) < G
    R.countP X ≤ 3 + 64 * R.length / 1000 ∧
    M (R.filter X) ≤ M R / 20 ∧
    let samples := ([0, 256].map (sampleOf group)).filter
      (30 ≤ ·.length)
    samples ≠ [] ∧ ∀ S ∈ samples,
      64 * S.length ≤ M S ∧ M S ≤ 1024 * S.length ∧
      L S ≤ 228 * M S ∧
      S.length ≤
        5 * (S.countP fun r => (gapsOf run r).all (· ≤ 2816)) ∧
      S.countP X ≤ 1 + S.length / 100 ∧
      M (S.filter X) ≤ min (M S / 20) (1024 + M S / 250) ∧
      L (S.filter (!X ·)) + 128 * M (S.filter X) ≤
        31 * (M S + 128 * S.length) ∧
      (S.map fun r =>
        min ((L [r] : ℚ) / (M [r] + min (M [r]) 128 : ℕ)) 128).sum ≤
        31 * S.length

def Stated.someRecordGroupPasses : Prop :=
    ∃ (group : KL.Final.Record) (D : Scored) (R : Eval.Run),
      verifierTools.aggregateScoreTest group ∧
      group.lines.length = 30 ∧
      IsStandard D ∧ (∀ text u, R.logits text u = 0) ∧
      ∀ r ∈ group.lines, r.temperature = 0 ∧ r.reply.length = 64 ∧
        ShowsMetScore D R r ⟨some 8, some 0, true⟩

def Stated.segmentsCoverRequests : Prop :=
  ∀ (first w : ℕ) (wide : 2 ≤ w)
    (r : Eval.Request),
    let pieces := requestPieces first w r
    (∀ l : List ℕ, l.length ≤ w ⌈/⌉ 4 →
      (l <:+: r.prompt → ∃ x ∈ pieces, l <:+: x.prompt) ∧
      (l <:+: r.reply → ∃ x ∈ pieces, l <:+: x.reply)) ∧
    (∀ (R : Eval.Run) added, w + 1 + added ≤ R.context →
      (∀ u ∈ first :: r.text, u < R.vocab) →
      ∀ x ∈ pieces, x.WellFormed R (some first) added) ∧
    ∀ k, verifierTools.cutRequest first (w + 1) k r.prompt r.reply =
      pieces[k]?.map fun x =>
        (x.prompt, x.reply, x.seed, x.temperature)

def Stated.digestFixesCommitKeyLabel : Prop :=
  ∀ {Secret Secret' : Type} (S : Encoding Secret)
    (S' : Encoding Secret') (hash : Hash) (C : Commitment)
    (head head' : Bytes)
    (passes : ∃ ofSafeguard linking draw key π,
      (S.verify ofSafeguard linking draw key (C, head) π).evaluate hash)
    (passes' : ∃ ofSafeguard linking draw key π,
      (S'.verify ofSafeguard linking draw key (C, head') π).evaluate hash),
    let x := tagged 7 (S.label ++ (head.drop 2).take 32)
    let x' := tagged 7 (S'.label ++ (head'.drop 2).take 32)
    S.label = S'.label ∨
      x ≠ x' ∧ (digestOf x).evaluate hash = (digestOf x').evaluate hash

def Stated.digestsAnnouncedInStages : Prop :=
  ∀ {claim} (P : ExplicitProtocol claim) (i : ℕ)
    (small : P.batchArgument.index.toRandomized.QueryBound i)
    (E E') (δ ε : ℕ → ℝ≥0∞)
    (stable : IsStable (fun C Q => (E C Q, E' C Q)) δ)
    {Answer : Type} (check Wrong)
    (rarely : (P.batchExtractor E E').RarelyFooled (Answer := Answer) ε check Wrong)
    (n : ℕ) (adversary : P.batchArgument.Keys → Bounded n
      ((Commitment × Bytes) × (Commitment × Bytes) × Answer)),
    Prob (do
        let (some (keys, (C, head), (C', head'), answer), all) ←
          (afterIndexer P.batchArgument.index adversary).withTrace | pure False
        let passes ← (check keys (C, head) (C', head') answer).toRandomized
        let After (D : Commitment) (Q : Trace) :=
          Q <+: all ∧ List.ofFn D ∈ Q.queries
        pure (passes = true ∧ ¬ ∃ M B,
          (∀ Q, After C Q → E C Q = M) ∧ (∀ Q, After C' Q → E' C' Q = B) ∧
          ¬ Wrong M B answer))
      {won | won} ≤ ε n + δ (i + n)

def Stated.publishedRequestsAreWellFormedAndBound : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    let P := ((publishedProtocols files).protocol name).iop
    (∃ shapes,
      ((publishedProtocols files).protocol name).FormsBatches shapes ∧
      ∀ hash C C' r proof opening,
      (decides (P.checkAll C C' r proof opening)).evaluate hash = true →
      let B := shapes.shape (P.indexOf proof.layout)
      r.WellFormed name.claim.spec (B.longestIn B.positions)) ∧
    ∀ (n : ℕ) (adversary : Bounded n ((Commitment × Commitment) ×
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
        {won | won} ≤ fixedBindingError n

def Stated.verificationSplitsInTwoChecks : Prop :=
  ∀ (P : HolographicProtocol) (h : Hash)
    (C C' : Commitment) (r : ProofRequest) (p key)
    (strings : ProofStrings) (opening other : Bytes),
    let x := r.score :: r.prompt
    (decides (P.checkAll C C' r (p, key, strings) opening)).evaluate h ↔
      P.Allows p x ∧ strings.safeguardCommitment = C' ∧
      (P.verify C x r.output (p, key, strings)).evaluate h ∧
      (decides (P.checkWithoutMessages C C'
        ⟨slotNumber strings.slotString, r.bits, opening⟩
        (p, key, { strings with slotString := other }))).evaluate h

def Stated.publishedSoundBesideBitsCheck : Prop :=
    ∃ E E', ∀ files, (publishedProtocols files).AreBindingAndSound E E' ∧
    let P := (publishedProtocols files).protocol
      ∀ l, RarelyFooledRepeatedly
      (fun (C, (_ : Fin l → Commitment)) (⟨name, r, proof, opening⟩ : Σ name,
          ProofRequest × (P name).iop.Proof × Bytes) => do
        let C' := proof.strings.safeguardCommitment
        pure (← decides ((P name).iop.checkAll C C' r proof opening),
          ← decides ((P name).iop.checkWithoutMessages C C'
            ⟨slotNumber proof.strings.slotString, r.bits, opening⟩ proof)))
      (fun (C, named) Q ⟨name, r, proof, _⟩ (passes, _) =>
        let (s, C') := (name.claim.spec, proof.strings.safeguardCommitment)
        passes ∧ ¬ ∃ M ∈ E name C Q, Eval.IsMember s M ∧ r.MeetsScore s M ∧
          (C' ∈ Set.range named → ∃ B ∈ E' name C' Q,
            ∃ x, encode s x = r ∧ classRelation.Holds s M B x))
      (errorForManyCommitments l)

def Stated.publishedChecksJoinByBatchDigest : Prop :=
    ∃ E E', ∀ files, (publishedProtocols files).AreBindingAndSound E E' ∧
    ∀ name : Published,
    let protocol := (publishedProtocols files).protocol name
    let P := protocol.iop
      let Message := P.Proof × Bytes × (ProofRequest ⊕ SlotRequest)
      ∀ (n n' k : ℕ) (committer : Bounded n ((Commitment × Commitment) ×
          {a : AdaptiveAdversary Message Bool // a.Bound n' k})),
        Prob (do
            let (((C, C'), adversary), Q) ← committer.val.withTrace
            let run ← adversary.val.run fun
              | (π, digest, .inl r) => do
                let found ← P.batchDigest (C, π.strings.safeguardCommitment) π
                pure (found = some digest &&
                  (← P.verify C (r.score :: r.prompt) r.output π))
              | (π, digest, .inr x) => do
                let found ← P.batchDigest (C, C') π
                pure (found = some digest &&
                  (← decides (P.checkWithoutMessages C C' x π)))
            pure (∃ digest π r π' x,
              P.Allows π.layout (r.score :: r.prompt) ∧
              ((π, digest, .inl r), true) ∈ run ∧
              ((π', digest, .inr x), true) ∈ run ∧
              x.slot = slotNumber π.strings.slotString ∧
              ¬ ∃ w g, protocol.model w ∈ E name C Q ∧
                protocol.constraints g ∈ E' name C' Q ∧
                protocol.IsValid (w, g) { r with bits := x.bits }))
          {won | won} ≤ soundnessErrorForMany (n + n') k

def Stated.publishedVerifiersCheckSlots : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    let P := ((publishedProtocols files).protocol name).iop
    (∃ read : (variant : ℕ) → Option Bytes → Option P.BatchLayout,
      ((∀ p, ∃ i bytes, read i bytes = some p) ∧
        ∀ i bytes, ∀ p ∈ read i bytes, P.indexOf p = i ∧
          ∃ label, P.describe p = (label, bytes.getD [])) ∧
      ∀ logging i bytes key C strings requests bySlot,
        let C' := strings.safeguardCommitment
        let passes (check : P.Proof → Check Unit) slotString :=
          (read i bytes).any fun p => (decides
            (check (p, key, { strings with slotString }))).evaluate blake2bHash
        let decisions := requests.map fun (r, slotString, opening) =>
          passes (P.checkAll C C' r · opening) slotString
        explicitVerifier files name logging i bytes key C strings requests =
          decisions ∧
        explicitSlotVerifier files name logging i bytes key C strings requests
            bySlot =
          (decisions,
            bySlot.map fun x => passes (P.checkWithoutMessages C C' x) [])) ∧
    ∀ C C' x proof, (P.checkWithoutMessages C C' x
      proof).run.toRandomized.QueryBound (2 ^ 49)

def Stated.publishedBatchProversOpenSlots : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    let P := (publishedProtocols files).protocol name
    ∀ chosen, name.claim.bound.Covers chosen → ∃ simulator, ∀ x ∈ P.provers,
      let Z := (P.iop.batchProver P.IsValid x.provers chosen
        .univ).openingSlots id DisclosedStep.disclosing
      (∀ hash, ∀ keys ∈ P.iop.generateKeys.evaluate hash,
        ∀ n k (session : Z.Session n k),
        ∀ view ∈ ((session.real keys).run hash).support,
          P.iop.OpenedPass session.secrets.val hash keys view.key
            view.proofs) ∧
      WithBatchErrors (Z.Hides P.iop.generateKeys simulator) chosen.links

def Stated.publishedJointProversOpenSlots : Prop :=
  ∀
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → Published) (chosen : _ → ChosenProofBound)
    (together : Published.RunTogether name chosen),
    let protocol i := (publishedProtocols files).protocol (name i)
    let P i := (protocol i).iop
    ∃ simulator, ∀ secrets,
    ∀ J ∈ (publishedProtocols files).jointProvers name secrets,
      let index := allIndexers fun i => (P i).generateKeys
      let Z := (jointProver P (protocol · |>.IsValid) chosen J
        secrets).openingSlots id
          fun ⟨i, step⟩ more => ⟨i, step.disclosing more⟩
      (∀ hash, ∀ keys ∈ index.evaluate hash, ∀ n k (session : Z.Session n k),
      ∀ view ∈ ((session.real keys).run hash).support, ∀ i,
        (view.key i).commitment = (view.key 0).commitment ∧
        (P i).OpenedPass (session.secrets.val i) hash (keys i) (view.key i)
          (view.proofs.filterMap fun ((⟨j, step⟩, opened), answer) =>
            if h : j = i then some ((h ▸ step, opened), answer) else none)) ∧
      let N : ℕ := ∑ i, ((chosen i).links + 1)
      ∀ t : StepCount, Z.Hides index simulator t fun n _ =>
        if n ≤ 2 ^ 64 then 9 * (N + 1) * (t : ℕ) / 2 ^ 160 else 1

def Stated.publishedBoundEnforcingProversOpenSlots : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published)
    (chosen) (covered : name.claim.bound.Covers chosen),
    let protocol := (publishedProtocols files).protocol name
    let P := protocol.iop
    let Z (x : JoiningProvers P) t := P.slotOpeningProver
      protocol.IsCorrectlyScored x.provers chosen .univ t
    (∀ p w g messages slot, P.bitsAt p w g messages slot <
      2 ^ ((name.claim.spec.blocks.map (·.reveal.length)).sum + 1)) ∧
    (∀ x ∈ protocol.provers, ∀ t,
      (Z x t).QueryBound (2 ^ 66) (2 ^ 55) ∧
      ∀ hash, ∀ keys ∈ P.generateKeys.evaluate hash,
      ∀ held named C first proofs, ((C, first), proofs) ∈
          (Z x t).possibleRuns hash keys (held, named) →
        let instructions := proofs.filterMap fun (y, answer) =>
          y.getLeft?.map (·, answer)
        ((C, first), instructions) ∈ (P.boundEnforcingProver
          protocol.IsCorrectlyScored x.provers chosen .univ t).possibleRuns
            hash keys (held, named) ∧
        let steps := instructions.filterMap fun (instruction, answer) =>
          instruction.getLeft?.map (·, answer.map fun (a, _) => a.strings)
        ∀ i p slot bits answer,
          (.inr (i, p, slot, bits), answer) ∈ proofs → ∃ number,
          steps[i]? =
            some (some (p, number), answer.map fun (a, _) => a.strings) ∧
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
      WithBatchErrors (fun t error => ∀ instances, (Z x t).Hides
        P.generateKeys simulator instances error) chosen.links

def Stated.slotOpeningNeedsNoQueries : Prop :=
  ∀ (P : HolographicProtocol)
    (IsValid H bound secrets) (t : ℕ),
    (P.slotOpeningProver IsValid H bound secrets t).WorksAtMost
      (Set.range (.inl ∘ .inl))ᶜ t

end Statements
