-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.GameErrors
import Statements.Surface.Batches
import Proofs.Bridge.Sim
import Proofs.Keys.Costs
/-! Checks and batch provers on the earlier record of proof strings, which also held a commitment and a slot string. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface
def HolographicIOP.Provers.commitOutputs {P : HolographicIOP}
    (H : P.Provers) (secrets : P.Secrets) (ρ : H.Tape)
    (ρ' : Option H.LinkTape) (salts fresh : Salts) :
    DeterministicAlgorithm (ForBoth CommitOutput) := do
  let string ← P.drawString
  pure (
    ← P.weights.commitOutput ρ'.isSome string
      secrets.weights (H.modelCommitter secrets.weights ρ ρ') salts fresh,
    ← P.safeguard.commitOutput ρ'.isSome string
      secrets.safeguard (H.safeguardCommitter secrets ρ ρ')
      (laterSalts salts) (laterSalts fresh))

structure HolographicIOP.Proof₁ (P : HolographicIOP) where
  layout : P.BatchLayout
  key : IndexKey
  strings : ProofStrings
def HolographicIOP.checkBatch₁ (P : HolographicIOP) (C C' : Commitment)
    (proof : P.Proof₁) :
    Check (Bytes × Bool × P.BatchResult × Transcript) := do
  let string ← P.drawString
  P.checkKey proof.layout proof.key string
  let (own, own') := (proof.strings.weights, proof.strings.safeguard)
  let copy ← checkCopy (← P.weights.checkCommitment string C own) own.copy
  let copy' ←
    checkCopy (← P.safeguard.checkCommitment string C' own') own'.copy
  P.checkBatchString proof.layout proof.key string copy copy'
    proof.strings.batch

def HolographicIOP.checkAll₁ (P : HolographicIOP)
    (C C' : Commitment) (r : ProofRequest) (proof : P.Proof₁)
    (opening : Bytes) : Check Unit := do
  guard (proof.strings.safeguardCommitment = C')
  let (slotsRoot, second, result, _) ← P.checkBatch₁ C C' proof
  P.checkSlot proof.layout slotsRoot second result r (proof.strings.slotString, opening)

def HolographicIOP.decision₁ (P : HolographicIOP)
    (layout : Option P.BatchLayout) (key : IndexKey) (C : Commitment)
    (strings : ProofStrings) : ProofRequest × Bytes × Bytes → Bool
  | (r, slotString, opening) =>
    match layout with
    | none => false
    | some p =>
      (decides (P.checkAll₁ C strings.safeguardCommitment r
        ⟨p, key, { strings with slotString }⟩ opening)).evaluate blake2bHash

abbrev HolographicIOP.Provers.Memory₁ {P : HolographicIOP} (H : P.Provers) :
    Type :=
  P.Secrets × (H.Tape × Salts) × Option H.LinkTape ×
    ForBoth CommitOutput × ProofStrings
def HolographicIOP.Provers.start₁ {P : HolographicIOP} (H : P.Provers)
    (x : P.Secrets) (f : H.Tape × Salts → H.Tape × Salts := id) :
    RandomizedAlgorithm (Statements.Publication × H.Memory₁) := do
  let (ρ, salts) := f (← H.sampleTape, ← drawSalts 32)
  let outputs ← withWorkFallback (H.commitOutputs x ρ none salts salts)
  let published := Statements.publishedStrings none outputs
  pure ((outputs.weights.commitment, published),
    x, (ρ, salts), none, outputs, published)

def HolographicIOP.batchProver₁ (P : HolographicIOP)
    (IsValid : P.Secrets → ProofRequest → Prop)
    (H : P.Provers) (bound : ProofBound) :
    StatefulProver P.Keys Statements.Publication (DisclosedStep P) Statements.StepAnswer :=
  let texts (r : ProofRequest) := (r.prompt, r.output)
  let message (r : ProofRequest) := (r.score :: r.prompt, r.output)
  { Secrets := P.Secrets
    Witness := List ProofRequest
    State := H.Memory₁
    start _ x := H.start₁ x
    prove
      | _, (x, (ρ, salts), _, _, published), .renew, _ => do
        let ρ' := some (← H.sampleLinkTape)
        let outputs ← withWorkFallback
          (H.commitOutputs x ρ ρ' salts (← drawSalts 32))
        let published := Statements.publishedStrings (some published) outputs
        pure ((published, []), x, (ρ, salts), ρ', outputs, published)
      | keys, (x, (ρ, salts), ρ', outputs, published), .prove p disclosed,
          requests => do
        let messages := requests.map message
        let τ ← H.sampleBatchTape p
        let (batch, part) ← withWorkFallback
          (P.proveBatch p (keys.proverKey p) outputs messages
            (H.onlineProver p x ρ ρ' τ messages) (← drawSalts 40))
        let (slots, _) := disclosed.unzip
        pure (({ published with batch }, slots.map part),
          x, (ρ, salts), ρ', outputs, published)
    Admits x earlier step requests :=
      let Formed (r : ProofRequest) := P.WellFormed r.prompt r.output
      bound.Admits earlier step ∧ (step = .renew → requests = []) ∧
      ∀ p disclosed, step = .prove p disclosed →
        P.Admitted p (requests.map texts) ∧
        (∀ r ∈ requests, if Formed r then IsValid x r else r.score = 0) ∧
        ∀ i r, (i, r) ∈ disclosed → requests[i]? = some r ∧ Formed r }

def HolographicIOP.checkPublished₁ (P : HolographicIOP) (C C' : Commitment)
    (strings : ProofStrings) : DeterministicAlgorithm Bool :=
  decides do
    let string ← P.drawString
    let (own, own') := (strings.weights, strings.safeguard)
    let _ ← checkCopy (← P.weights.checkCommitment string C own) own.copy
    checkCopy (← P.safeguard.checkCommitment string C' own') own'.copy

def HolographicIOP.DisclosedPass₁ (P : HolographicIOP)
    (secrets : P.Secrets) (hash : Hash) (keys : P.Keys)
    (published : Statements.Publication)
    (steps : List (DisclosedStep P × Statements.StepAnswer)) : Prop :=
  let (C, C') := (published.commitment, published.strings.safeguardCommitment)
  ((∃ ρ, C = (P.commit P.weights secrets.weights ρ).evaluate hash) ∧
    ∃ ρ, C' = (P.commit P.safeguard secrets.safeguard ρ).evaluate hash) ∧
  ∀ step strings parts, (step, strings, parts) ∈ steps →
    (strings.weights.key = keys.modelKey ∧
      strings.safeguard.key = keys.constraintsKey) ∧
    match step with
    | .renew => strings.weights.link.isSome ∧ strings.safeguard.link.isSome ∧
        (P.checkPublished₁ C C' strings).evaluate hash = true
    | .prove p disclosed => strings.safeguardCommitment = C' ∧
      disclosed.length = parts.length ∧
      ∀ slot r slotString opening,
        ((slot, r), slotString, opening) ∈ disclosed.zip parts →
        slotNumber slotString = slot ∧
        (P.checkAll₁ C C' r
          ⟨p, keys.verifierKey p, { strings with slotString }⟩
          opening).Passes hash


@[reducible] def SharedProof.old (π : SharedProof) (C' : Commitment) (slotString : Bytes := []) : ProofStrings := ⟨π.weights, π.safeguard, C', π.batch, slotString⟩
@[reducible] def _root_.Statements.ProofStrings.new (π : ProofStrings) : SharedProof := ⟨π.weights, π.safeguard, π.batch⟩
@[reducible] def Publication.old (x : Publication) : Statements.Publication := (x.1.1, x.2.old x.1.2)
@[reducible] def Publication.new (x : Statements.Publication) : Publication := ((x.1, x.2.safeguardCommitment), x.2.new)
@[reducible] def StepAnswer.old (x : StepAnswer) : Statements.StepAnswer := (x.1.2.old x.1.1, x.2)
@[reducible] def StepAnswer.new (x : Statements.StepAnswer) : StepAnswer := ((x.1.safeguardCommitment, x.1.new), x.2)
variable {P : HolographicIOP}
@[reducible] def HolographicIOP.Proof.old (π : P.Proof) (C' : Commitment) (slotString : Bytes := []) : P.Proof₁ := ⟨π.layout, π.key, π.shared.old C' slotString⟩
@[reducible] def HolographicIOP.Proof₁.new (π : P.Proof₁) : P.Proof := ⟨π.layout, π.key, π.strings.new⟩
@[reducible] def HolographicIOP.Provers.Memory.old {H : P.Provers} (m : H.Memory) : H.Memory₁ := (m.1.secrets, (m.1.tape, m.1.salts), m.1.linkTape, m.1.outputs, m.2.old m.1.outputs.2.commitment)
theorem checkBatch_new (C C') (π : P.Proof₁) : P.checkBatch₁ C C' π = P.checkBatch C C' π.new := rfl
theorem checkAll_new (C C' r) (π : P.Proof₁) (o) : P.checkAll₁ C C' r π o = (do guard (π.strings.safeguardCommitment = C'); P.checkAll C C' r π.new (π.strings.slotString, o)) := rfl
theorem checkAll_old (C C' r) (π : P.Proof) (s o) : P.checkAll₁ C C' r (π.old C' s) o = P.checkAll C C' r π (s, o) := by
  rw [checkAll_new]; simp [guard]
theorem ruled_pure {α} (x : α) : withWorkFallback (pure x) = pure x := rfl
theorem start_old (H : P.Provers) (x f) : H.start₁ x f = Prod.map Publication.old HolographicIOP.Provers.Memory.old <$> H.start x f := by
  simp only [HolographicIOP.Provers.start₁, HolographicIOP.Provers.start, HolographicIOP.Provers.draw, HolographicIOP.Provers.commitModel, HolographicIOP.Provers.commitSafeguard,
    HolographicIOP.Provers.commitOutputs, Proofs.Keys.ruled_bind, ruled_pure, map_bind, map_pure, bind_assoc, pure_bind]; rfl
def batchProver_sim (IsValid) (H : P.Provers) (b) : Sim (P.batchProver₁ IsValid H b) (P.batchProver IsValid H b) where
  gP := Publication.old; fP := Publication.new; gY := StepAnswer.old; fY := StepAnswer.new
  hP _ := rfl; hY _ := rfl; s := .refl _; w := .refl _; σ := HolographicIOP.Provers.Memory.old
  start _ x := start_old H x id
  prove k := fun ⟨⟨x, ρ, salts, ρ', outputs⟩, published⟩ step u => by
    rcases step with _ | ⟨p, disclosed⟩ <;> simp only [HolographicIOP.batchProver₁, HolographicIOP.batchProver, HolographicIOP.Provers.renew, HolographicIOP.Provers.prove, HolographicIOP.Provers.commitOutputs, Proofs.Keys.ruled_bind, ruled_pure, map_bind, map_pure, bind_assoc, pure_bind] <;> rfl
  admits _ _ _ _ := .rfl
theorem disclosedPass_old {x hash keys published steps} : P.DisclosedPass₁ x hash keys (Publication.old published) (steps.map (Prod.map id StepAnswer.old)) ↔ P.DisclosedPass x hash keys published steps := by
  refine and_congr_right' ⟨fun k step C' shared parts m => ?_, fun k step strings parts m => ?_⟩
  · have := k step _ parts (List.mem_map.2 ⟨_, m, rfl⟩)
    rcases step with _ | ⟨p, l⟩; · exact this
    exact ⟨this.1, this.2.1, this.2.2.1, fun slot r (s, o) u => (this.2.2.2 slot r s o u).imp_right fun v => by
      have e : C' = published.1.2 := this.2.1
      subst e; rwa [← checkAll_old]⟩
  · obtain ⟨⟨step', ⟨C', shared⟩, parts'⟩, m', e⟩ := List.mem_map.1 m
    obtain ⟨rfl, rfl, rfl⟩ : step' = step ∧ shared.old C' = strings ∧ parts' = parts := by cases e; exact ⟨rfl, rfl, rfl⟩
    have := k _ _ _ _ m'
    rcases step' with _ | ⟨p, l⟩; · exact this
    exact ⟨this.1, this.2.1, this.2.2.1, fun slot r s o u => (this.2.2.2 slot r (s, o) u).imp_right fun v => by
      have e : C' = published.1.2 := this.2.1
      subst e; rwa [← checkAll_old] at v⟩
end Statements.Surface
