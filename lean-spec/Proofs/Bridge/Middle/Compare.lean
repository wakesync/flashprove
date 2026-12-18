-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Surface.Compare
import Proofs.Bridge.Middle.Batches
import Proofs.Bridge.Recast
/-! The systems that are compared with earlier notions, on the earlier record of proof strings. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface
def HolographicIOP.Provers.proveAlone₁ {P : HolographicIOP}
    (H : P.Provers) (secrets : P.Secrets) (drawn : H.Tape × Salts)
    (p : P.BatchLayout) (r : ProofRequest) :
    RandomizedAlgorithm ((IndexKey × ProofStrings) × Bytes) := do
  let (ρ, own) := drawn
  let messages := [(r.score :: r.prompt, r.output)]
  let τ ← H.sampleBatchTape p
  let salts ← drawSalts 40
  let outputs ← withWorkFallback (H.commitOutputs secrets ρ none own own)
  let index := (← withWorkFallback P.indexer) p
  let (batch, parts) ← withWorkFallback (P.proveBatch p index outputs
    messages (H.onlineProver p secrets ρ none τ messages) salts)
  let (slotString, opening) := parts 0
  pure ((index.key, { Statements.publishedStrings none outputs with batch, slotString }),
    opening)

def HolographicIOP.Provers.commitAndProve₁ {P : HolographicIOP}
    (H : P.Provers) (IsValid : P.Secrets → ProofRequest → Prop) :
    IndexedArgument
      { Index := P.Secrets
        Instance := P.BatchLayout × ProofRequest
        Witness := Unit, PublicParameters := Unit
        Holds | secrets, (p, r), _ => P.SupportsAlone p r ∧ IsValid secrets r
        publicParameters _ := () }
      (Commitment × Commitment) ((IndexKey × ProofStrings) × Bytes) where
  ProverKey := P.Secrets × H.Tape × Salts
  commit (secrets : P.Secrets) := do
    let ρ ← H.sampleTape
    let salts ← drawSalts 32
    let first := H.modelCommitter secrets.weights ρ none
    let second := H.safeguardCommitter secrets ρ none
    let C ← P.commit P.weights secrets.weights (first.randomness, salts)
    let C' ← P.commit P.safeguard secrets.safeguard
      (second.randomness, laterSalts salts)
    pure ((C, C'), secrets, ρ, salts)
  prove
    | (secrets, drawn), (p, r), _ => H.proveAlone₁ secrets drawn p r
  verify
    | (C, C'), (p, r), ((key, strings), opening) =>
      (decides (α := Unit) do
        guard (P.SupportsAlone p r)
        P.checkAll₁ C C' r ⟨p, key, strings⟩ opening).toRandomized

def HolographicIOP.Provers.firstVersion₁ {P : HolographicIOP} (H : P.Provers)
    (IsValid : P.Secrets → ProofRequest → Prop)
    (nextToken : P.Weights → List Token → Option Token)
    (layout : (score : ℕ) → (prompt output : List Token) → P.BatchLayout)
    (score : ℕ) (g : P.Safeguard) : FlashProve0160.ArgumentSystem :=
  let randomized {α : Type} (A : RandomizedAlgorithm α) :
      FlashProve0160.RandomizedAlgorithm α :=
    let query input _ := FlashProve0160.RandomizedAlgorithm.query input
    let sample bound _ := FlashProve0160.RandomizedAlgorithm.sample bound
    A.rec .done query sample
  let deterministic {α : Type} (A : DeterministicAlgorithm α) :
      FlashProve0160.DeterministicAlgorithm α :=
    let query input _ := FlashProve0160.DeterministicAlgorithm.query input
    A.rec .done query
  { Weights := P.Weights
    nextToken
    PublicParameters := Unit, publicParameters _ := ()
    CommitmentRandomness := H.Tape × Salts
    sampleCommitmentRandomness := randomized do
      pure (← H.sampleTape, ← drawSalts 32)
    commit
      | w, (ρ, salts) => deterministic <|
        P.commit P.weights w ((H.modelCommitter w ρ none).randomness, salts)
    Proof := (P.BatchLayout × IndexKey × ProofStrings) × ℕ × Bytes
    prove w ρ x y := randomized do
      let bits := sInf {n | IsValid (w, g) ⟨x, y, score, n⟩}
      let p := layout score x y
      if IsValid (w, g) ⟨x, y, score, bits⟩ ∧ P.WellFormed x y then
        let (π, opening) ← H.proveAlone₁ (w, g) ρ p ⟨x, y, score, bits⟩
        pure ((p, π), bits, opening)
      else pure ((p, {}, .empty), 0, [])
    verify
      | C, x, y, ((p, key, strings), bits, opening) => deterministic <|
        decides (P.checkAll₁ C strings.safeguardCommitment
          ⟨x, y, score, bits⟩ ⟨p, key, strings⟩ opening) }


variable {P : HolographicIOP}
def aloneProofs : (IndexKey × ProofStrings) × Bytes ≃ IndexKey × Commitment × SharedProof × SlotProof :=
  ⟨fun x => (x.1.1, x.1.2.safeguardCommitment, x.1.2.new, x.1.2.slotString, x.2), fun y => ((y.1, y.2.2.1.old y.2.1 y.2.2.2.1), y.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
def firstProofs : (P.BatchLayout × IndexKey × ProofStrings) × ℕ × Bytes ≃ P.Proof × Commitment × ℕ × SlotProof :=
  ⟨fun x => (⟨x.1.1, x.1.2.1, x.1.2.2.new⟩, x.1.2.2.safeguardCommitment, x.2.1, x.1.2.2.slotString, x.2.2), fun y => ((y.1.layout, y.1.key, y.1.shared.old y.2.1 y.2.2.2.1), y.2.2.1, y.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
theorem proveAlone_new (H : P.Provers) (x ρ p r) : H.proveAlone x ρ p r = aloneProofs <$> H.proveAlone₁ x ρ p r := by
  obtain ⟨ρ, s⟩ := ρ
  simp only [HolographicIOP.Provers.proveAlone, HolographicIOP.Provers.proveAlone₁, HolographicIOP.Provers.commitModel, HolographicIOP.Provers.commitSafeguard, HolographicIOP.Provers.commitOutputs,
    Proofs.Keys.ruled_bind, ruled_pure, map_bind, map_pure, bind_assoc, pure_bind]; rfl
theorem commitAndProve_new (H : P.Provers) (V) : H.commitAndProve V = Bridge.Recast.argument aloneProofs (H.commitAndProve₁ V) := by
  unfold HolographicIOP.Provers.commitAndProve HolographicIOP.Provers.commitAndProve₁ Bridge.Recast.argument
  congr 1; funext (x, ρ) (p, r) _; exact proveAlone_new ..
theorem firstVersion_new (H : P.Provers) (V n l c g) : (H.firstVersion V n l c g).prove = (FlashProve0160.Recast.system (S := H.firstVersion₁ V n l c g) firstProofs).prove ∧
    (H.firstVersion V n l c g).verify = (FlashProve0160.Recast.system (S := H.firstVersion₁ V n l c g) firstProofs).verify := by
  have k {α β} (f : α → β) (A : RandomizedAlgorithm α) : (f <$> A).rec (motive := fun _ => FlashProve0160.RandomizedAlgorithm β) .done (fun i _ => .query i) (fun b _ => .sample b) =
      f <$> A.rec (motive := fun _ => FlashProve0160.RandomizedAlgorithm α) .done (fun i _ => .query i) (fun b _ => .sample b) := by
    induction A with
    | done => rfl
    | query i n ih => exact congrArg (FlashProve0160.RandomizedAlgorithm.query i) (funext ih)
    | sample i n ih => exact congrArg (FlashProve0160.RandomizedAlgorithm.sample i) (funext ih)
  unfold HolographicIOP.Provers.firstVersion HolographicIOP.Provers.firstVersion₁ FlashProve0160.Recast.system
  dsimp only; constructor
  · funext w ρ x y; rw [← k]; congr 1; split
    · simp only [proveAlone_new, map_bind, bind_map_left, map_pure]; rfl
    · rfl
  · funext C x y (π, C', bits, s, o); dsimp only; rw [← checkAll_old]; rfl
end Statements.Surface
