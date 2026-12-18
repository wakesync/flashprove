-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FlashProveInterpreter
import Statements.Code.VerifierCall
import Statements.Code.VerifierCallWithSlots
import Proofs.Earlier.Core
import Proofs.Earlier.Sites

/-! Services and checks with opened slots built in. The theorems with and without them follow from these. -/

noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {K : ValidityChecker} {T : Translator K} {D : Type}

abbrev KeyedIOP.forSpec (I : KeyedIOP D) (spec : SpecOnTensors) (test : DeterministicAlgorithm Bool) : PreprocessingArgument tensorRelation := I.oldCompiled spec test
abbrev KeyedIOP.providerFor (I : KeyedIOP D) (spec : SpecOnTensors) (test) (H : HonestProvers I.iop) (join : H.Tape → H.Tape → H.Tape) (secrets : Set I.iop.Secrets) :
    (I.forSpec spec test).Provider := I.oldProvider spec test H join secrets

def KeyedIOP.openAnswer (I : KeyedIOP D) (i : ℕ)
    (batchLayout : Option Bytes) (C : Commitment) (proof : ProofStrings)
    (requests : List (ProofRequest × Bytes × Bytes))
    (bySlot : List SlotRequest) : List Bool × List Bool :=
  let passes (check : I.iop.Proof → Check Unit) (client : Bytes) :=
    (I.batchLayout i batchLayout).any fun p =>
      (decides (check (p, I.key p, { proof with
        slotString := client
        weights.key := I.commitKey p false
        safeguard.key := I.commitKey p true }))).evaluate blake2bHash
  let C' := proof.safeguardCommitment
  (requests.map fun (r, client, opening) =>
      passes (I.iop.checkAll C C' r · opening) client,
    bySlot.map fun x => passes (I.iop.checkWithoutMessages C C' x) [])

def SoundWithReply (T : Translator K) (E E' : TensorExtractor)
    (ε : (l queries proofs : ℕ) → ℝ≥0∞) : Prop :=
  let Message :=
    Σ pp : SeparatedParameters K T, ProofRequest × pp.iop.Proof × Bytes
  ∀ (n n' k l : ℕ) (committer : Bounded n
      ((Commitment × (Fin l → Commitment)) ×
        {a : AdaptiveAdversary Message (Bool × Bool) // a.Bound n' k})),
    Prob (do
        let (((C, named), adversary), Q) ← committer.1.withTrace
        let run ← adversary.1.run fun ⟨pp, r, proof, opening⟩ => do
          let C' := proof.2.2.safeguardCommitment
          let labelled ← T.checkSeparators pp.description pp.separators
            (pp.iop.indexOf proof.1)
          pure (labelled &&
              (← decides (pp.iop.checkAll C C' r proof opening)),
            labelled && (← decides (pp.iop.checkWithoutMessages C C'
              ⟨slotNumber proof.2.2.slotString, r.bits, opening⟩ proof)))
        pure (¬ ∀ pp r proof opening b,
          (⟨pp, r, proof, opening⟩, true, b) ∈ run →
          let (s, I) := (pp.onTensors, pp.translated)
          let C' := proof.2.2.safeguardCommitment
          s.WellFormed r (pp.shapes.longest (pp.iop.indexOf proof.1)) ∧
          ∃ w, I.weights w ∈ E C Q ∧ s.MeetsScore (I.weights w) r ∧
            (C' ∈ Set.range named → ∃ g, I.safeguard g ∈ E' C' Q ∧
              SpecOnTensors.Holds s (I.weights w) (I.safeguard g) r)))
      {won | won} ≤ ε l (n + n') k

abbrev OpenTurn (P : HolographicProtocol) : Type :=
  Option (P.BatchLayout × List (ℕ × ProofRequest) × List (ℕ × ℕ))

abbrev OpenAnswer : Type :=
  ProofStrings × List (Bytes × Bytes) × List Bytes

def KeyedIOP.openService (I : KeyedIOP D) (spec test)
    (H : HonestProvers I.iop) (bound : ChosenProofBound)
    (secrets : Set I.iop.Secrets) :
    StatefulProver (I.forSpec spec test).Keys (Commitment × ProofStrings)
      (OpenTurn I.iop) OpenAnswer :=
  let P := I.iop
  { Secrets := secrets
    Witness := List ProofRequest
    State := H.Memory
    start _ x := H.startBatchProver x
    prove := fun keys (x, (ρ, salts), ρ', releases, published) turn requests =>
      match turn with
      | none => do
        let ρ' := some (← H.sampleLinkTape)
        let releases ← withWorkFallback (H.commitOutputs x ρ ρ' salts (← drawSalts 32))
        let published := publishedStrings (some published) releases
        pure ((published, [], []), x, (ρ, salts), ρ', releases, published)
      | some (p, shown, opened) => do
        let texts := requests.map fun r => (r.score :: r.prompt, r.output)
        let τ ← H.sampleBatchTape p
        let (batch, readers) ← withWorkFallback (P.proveBatch p (keys.2 p).1.2 releases
          texts (H.onlineProver p x ρ ρ' τ texts) (← drawSalts 40))
        pure (({ published with batch }, shown.map (readers ·.1),
            opened.map (readers ·.1 |>.2)),
          x, (ρ, salts), ρ', releases, published)
    Admits x earlier turn requests :=
      let Formed (r : ProofRequest) := P.WellFormed (0 :: r.prompt) r.output
      bound.Admits earlier turn ∧
      ∀ p shown opened, turn = some (p, shown, opened) →
        P.Admitted p (requests.map fun r => ⟨r.prompt, r.output, 0⟩) ∧
        (∀ r ∈ requests, if Formed r
          then spec.IsValid (I.weights x.1.1) (I.safeguard x.1.2) r
          else r.score = 0) ∧
        (∀ i r, (i, r) ∈ shown → requests[i]? = some r ∧ Formed r) ∧
        ∀ i bits, (i, bits) ∈ opened →
          ∃ r ∈ requests[i]?, Formed r ∧ r.bits = bits }

def HolographicProtocol.ServesOpen (P : HolographicProtocol)
    (secrets : P.Secrets) (hash : Hash)
    (commitKeys : IndexKey × IndexKey) (key : P.BatchLayout → IndexKey)
    (view : InstanceView (Commitment × ProofStrings) (OpenTurn P)
      OpenAnswer) : Prop :=
  let (C, C') := (view.key.1, view.key.2.safeguardCommitment)
  P.Opens secrets hash (C, C') ∧
  ∀ turn strings own openings,
    (turn, strings, own, openings) ∈ view.proofs →
    (strings.weights.key, strings.safeguard.key) = commitKeys ∧
    match turn with
    | none => strings.weights.link.isSome ∧ strings.safeguard.link.isSome ∧
        (decides (α := Unit) do
          let string ← P.drawString
          let _ ← P.weights.checkStrings false string C strings.weights
          let _ ← P.safeguard.checkStrings true string C' strings.safeguard
          ).evaluate hash
    | some (p, shown, opened) => strings.safeguardCommitment = C' ∧
      List.Forall₂ (fun (slot, r) (client, opening) =>
        slotNumber client = slot ∧
        (decides (P.checkAll C C' r (p, key p, { strings with slotString := client })
          opening)).evaluate hash) shown own ∧
      List.Forall₂ (fun (slot, bits) opening =>
        (decides (P.checkWithoutMessages C C' ⟨slot, bits, opening⟩
          (p, key p, strings))).evaluate hash) opened openings

def BatchProverParameters.openServices (pp : BatchProverParameters K T)
    (secrets : Set pp.iop.Secrets) :=
  {Z | ∃ x ∈ pp.translated.provers pp.proverDescription secrets,
    Z = pp.translated.openService pp.onTensors (pure true) x.1 pp.chosen secrets}

def openJoint {n : ℕ} (I : Fin n → KeyedIOP D)
    (spec test : Fin n → _) (bound : Fin n → ChosenProofBound)
    (J : JointProvers fun i => (I i).iop)
    (secrets : Set (∀ i, (I i).iop.Secrets)) :
    StatefulProver (∀ i, ((I i).forSpec (spec i) (test i)).Keys)
      (Fin n → Commitment × ProofStrings)
      (Σ i, OpenTurn (I i).iop) OpenAnswer :=
  let Z i := (I i).openService (spec i) (test i) (J.provers i) (bound i) .univ
  { Secrets := secrets
    Witness := List ProofRequest
    State := ∀ i, (J.provers i).Memory
    start _ x := do
      let shared ← J.draw
      let started ← inOrder fun i =>
        (J.provers i).startBatchProver (x.1 i) (J.use shared i)
      pure (fun i => (started i).1, fun i => (started i).2)
    prove := fun keys states ⟨i, turn⟩ requests => do
      let (answer, state) ← (Z i).prove (keys i) (states i) turn requests
      pure (answer, Function.update states i state)
    Admits := fun x earlier ⟨i, turn⟩ =>
      (Z i).Admits ⟨x.1 i, trivial⟩ (earlier.filterMap fun ⟨j, t⟩ =>
        if h : j = i then some (h ▸ t) else none) turn }

abbrev SharedParameters.openService (z : SharedParameters K T) :=
  openJoint (z.member · |>.translated) (z.member · |>.onTensors)
    (fun _ => pure true) (z.member · |>.chosen)

def Was.executableIsTheVerifier : Prop :=
  ∀
    (pp : SeparatedParameters flashProveChecker flashProveTranslator)
    (build : ℕ) (logging : Bool) (i : Fin pp.shapes.variants)
    (batchLayout C proof requests bySlot),
    runVerifierWithSlots pp.description build logging i batchLayout C proof
        requests bySlot =
      pp.published.translated.openAnswer i batchLayout C proof
        requests bySlot

def Was.fewQueries [KL.Final.Intake] : Prop :=
  ∀
    (pp : SeparatedParameters flashProveChecker flashProveTranslator),
    (oldArgument pp).index.toRandomized.QueryBound (2 ^ 54) ∧
    ∀ C C' r proof opening x,
      ∀ check ∈ [pp.iop.checkAll C C' r proof opening,
          pp.iop.checkWithoutMessages C C' x proof],
        check.run.toRandomized.QueryBound (2 ^ 49)

def Was.servicesServe [KL.Final.Intake] : Prop :=
  ∀
    (pp : BatchProverParameters flashProveChecker flashProveTranslator),
    (1 ≤ pp.bound.links ∧
      ∀ secrets, ∀ x ∈ pp.translated.provers pp.proverDescription secrets,
        x.1.DrawWithoutQueries) ∧
    ∀ secrets, ∀ x ∈ pp.translated.provers pp.proverDescription secrets,
      let Z := pp.translated.openService pp.onTensors (pure true) x.1
        pp.chosen secrets
      ∀ hash, ∀ keys ∈ pp.iop.generateKeys.evaluate hash,
      ∀ n k (session : Z.Session n k),
      ∀ view ∈ ((session.real keys).run hash).support,
        pp.iop.ServesOpen session.secrets.1 hash keys.1
          (fun p => (keys.2 p).2.2) view

end Statements
