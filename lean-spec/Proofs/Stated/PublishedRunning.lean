-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems of Theorems/PublishedRunning.lean as the page states them, for the proofs in Proofs/Family. -/
import Proofs.Earlier.Page.BatchCompiler
import Statements.Code.PublishedBoxes
import Proofs.Earlier.Twins
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Stated.oneSimulatorMakesProversIndistinguishable : Prop :=
  ∀
    {Keys Published Instance Proof : Type}
    (Z Z' : StatefulProver Keys Published Instance Proof)
    (index simulator N ζ),
    Z.Hides index simulator N ζ → Z'.Hides index simulator N ζ →
      Z.IndistinguishableFrom Z' index N (2 * ζ · ·)

def Stated.publishedBlocksHaveSecrets : Prop :=
  ∀
    (files : AuxiliaryFiles),
    ∀ name ∈ Published.withSeveralBlocks,
    let P := (publishedProtocols files).protocol name
    let s := name.claim.spec
    2 ≤ s.families.length ∧
    ∃ g key r, P.argument.Serves key r ∧ ∀ block ∈ s.families, ∃ w,
      (match P.model w with
        | .transformer N | .hybrid N | .general N | .bf16 N =>
          N.Instantiates block) ∧
      classRelation.IsValid s (P.model w) (P.constraints g) r

def Stated.publishedSublayerKindsHaveSecrets : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    let P := (publishedProtocols files).protocol name
    let s := name.claim.spec
    open KL.Eval in
    name ∉ Published.restricted →
    ∃ g key r, P.argument.Serves key r ∧ ∀ N, IsMember s (.bf16 N) →
      ∃ w N', P.model w = .bf16 N' ∧
        (let ends : Bf16.Ends := N.ends
        let head := mat ends.vocab ends.d_model fun _ _ => 0
        (eval s (.bf16 N')).Equivalent
          (eval s (.bf16 { N with ends := { ends with head } }))) ∧
        (let block (N : Network Bf16.scheme) (i k : ℕ) : Option Bf16.Block :=
          N.layers[i]?.bind (·[k]?)
        let kind : Bf16.Sublayer → String
          | .attention _ => "attention" | .mamba2 _ => "mamba2"
          | .latentMoE _ => "latent" | .mlp _ | .moe _ => "gated"
        ∀ i k, ∀ b ∈ block N i k, ∃ b' ∈ block N' i k,
          kind b'.sublayer = kind b.sublayer) ∧
        classRelation.IsValid s (.bf16 N') (P.constraints g) r

def Stated.secretSeedsKeepGuarantees : Prop :=
  ∀ {Keys Published Instance Proof : Type}
    (Z : StatefulProver Keys Published Instance Proof)
    (F : SeedFormat) (idle : Set Instance),
    let Z' := Z.withSecretSeeds F idle
    (∀ hash keys secrets K, Z'.possibleRuns hash keys (secrets, K) ⊆
      Z.possibleRuns hash keys secrets) ∧
    ∀ index simulator N ζ (a b c : ℕ) (t : ℕ∞),
      Z.Hides index simulator N ζ → index.toRandomized.QueryBound c →
      Z.QueryBound a b → Z.WorksAtMost idle t →
      Z'.Hides index simulator N fun n k =>
        let m := (min ↑k t).toNat
        let q := n + c + (a + 2) + m * (b + 2)
        let r := 1024 + 16 * m
        ζ n k + ((q + r) * r + 65 : ℕ) / 2 ^ 256

def Stated.mixingKeepsGuarantees : Prop :=
  ∀ {Keys Published Instance Proof : Type} {m : ℕ}
    (Z : Fin (m + 1) → StatefulProver Keys Published Instance Proof),
    let Z' := StatefulProver.mixed Z
    (∀ hash keys (secrets : ∀ i, (Z i).Secrets),
      Z'.possibleRuns hash keys secrets ⊆
        ⋃ i, (Z i).possibleRuns hash keys (secrets i)) ∧
    (∀ a b, (∀ i, (Z i).QueryBound a b) → Z'.QueryBound a b) ∧
    (∀ idle (t : ℕ), (∀ i, (Z i).WorksAtMost idle t) →
      Z'.WorksAtMost idle t) ∧
    ∀ index simulator N ζ, (∀ i, (Z i).Hides index simulator N ζ) →
      Z'.Hides index simulator N ζ

def Stated.abortingAndPrecomputingKeepGuarantees : Prop :=
  ∀
    {Keys Published Instance Proof : Type},
    (∃ lift : StatefulSimulator Keys Published Instance Proof →
        StatefulSimulator Keys Published (Option Instance) (Option Proof),
      ∀ (Z : StatefulProver Keys Published Instance Proof) (N a b : ℕ),
      let Follows (Z' : StatefulProver Keys Published
            (Option Instance) (Option Proof))
          (own : Z'.Secrets → Z.Secrets) : Prop :=
        (∀ hash keys secrets published steps,
          (published, steps) ∈ Z'.possibleRuns hash keys secrets →
          ∃ disclosed,
            (published, disclosed) ∈ Z.possibleRuns hash keys (own secrets) ∧
            steps.filter (· ≠ (none, none)) =
              disclosed.map (Prod.map some some)) ∧
        (Z.QueryBound a b → Z'.QueryBound a b) ∧
        ∀ index simulator ζ steps, Z.Hides index simulator N ζ →
          Z'.Hides index (lift simulator) steps fun n k => ζ n (min k N)
      Follows (Z.aborting N b) id ∧ Follows (Z.precomputing N) id) ∧
    ∀ (α : Type) (A : RandomizedAlgorithm α) hash result numbers,
      (result, numbers) ∈ (A.withDraws.run hash).support →
      (A.withCoins (numbers.getD · 0)).evaluate hash = result

def Stated.onlyRenewalStepsChangeTheState : Prop :=
    let Keeps {Keys Published Instance Proof : Type}
        (Z : StatefulProver Keys Published Instance Proof)
        (outside : Set Instance) : Prop :=
      ∀ hash keys state, ∀ x ∉ outside, ∀ u proof next, (proof, next) ∈
        ((Z.prove keys state x u).run hash).support → next = state
    (∀ (P : HolographicProtocol) (R : IndexedRelation) (spec : R.Spec)
        model constraints request H join bound,
      let provider :
          (P.compileBatches spec model constraints request).Provider :=
        P.batchProvider H join
      let Z := provider.stateful bound
      Keeps Z {none} ∧ (∀ keys state p disclosed disclosed' u,
        discard (Z.prove keys state (some (p, disclosed)) u) =
          discard (Z.prove keys state (some (p, disclosed')) u)) ∧
      ∀ b, provider.QueryBound b → Z.QueryBound (2 * b) b) ∧
    (∀ (P : HolographicProtocol) IsValid H bound secrets,
      let Z := P.batchProver IsValid H bound secrets
      Keeps Z {none} ∧ ∀ keys state p disclosed disclosed' u,
        discard (Z.prove keys state (some (p, disclosed)) u) =
          discard (Z.prove keys state (some (p, disclosed')) u)) ∧
    ∀ n (P : Fin n → HolographicProtocol) IsValid bound J secrets,
      let Z := jointProver P IsValid bound J secrets
      Keeps Z {x | let ⟨_, step⟩ := x; step = none} ∧
      ∀ keys state i p disclosed disclosed' u,
        discard (Z.prove keys state ⟨i, some (p, disclosed)⟩ u) =
          discard (Z.prove keys state ⟨i, some (p, disclosed')⟩ u)

def Stated.publishedBatchProversMakeFewQueries : Prop :=
  ∀
    (files : AuxiliaryFiles),
    (∀ name, let P := (publishedProtocols files).protocol name
      ∀ x ∈ P.provers, ∀ IsValid chosen secrets,
        (P.iop.batchProver IsValid x.provers chosen secrets).QueryBound
          (2 ^ 66) (2 ^ 55)) ∧
    ∀ last (name : Fin (last + 1) → Published) chosen,
      Published.RunTogether name chosen →
      let P i := ((publishedProtocols files).protocol (name i)).iop
      (allIndexers fun i => (P i).generateKeys).toRandomized.QueryBound
        (2 ^ 71) ∧
      ∀ secrets,
      ∀ J ∈ (publishedProtocols files).jointProvers name secrets, ∀ IsValid,
        (jointProver P IsValid chosen J secrets).QueryBound
          (2 ^ 66) (2 ^ 55) ∧
        (staggeredProver P IsValid chosen J secrets).QueryBound
          0 (2 ^ 56)

def Stated.publishedBoundEnforcingProversAreCompleteAndHide : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    let P := (publishedProtocols files).protocol name
    ∀ chosen, name.claim.bound.Covers chosen →
    ∃ simulator : StatefulSimulator _ _ (BatchInstruction P.iop) _,
      (∀ state p number number', let S := simulator.simulateProof state
        S (.inl (some (p, number))) = S (.inl (some (p, number')))) ∧
      ∀ x ∈ P.provers,
      let Z := P.iop.boundEnforcingProver P.IsCorrectlyScored x.provers chosen
        .univ
      (∀ t, (Z t).QueryBound (2 ^ 66) (2 ^ 55) ∧
        ∀ hash, ∀ keys ∈ P.iop.generateKeys.evaluate hash,
        ∀ own batches published instructions, (published, instructions) ∈
            (Z t).possibleRuns hash keys (own, batches) →
          P.iop.InstructionsPass chosen own.val hash keys published
            instructions) ∧
      WithBatchErrors (fun t error => ∀ instructions, (Z t).Hides
        P.iop.generateKeys simulator instructions error) chosen.links

def Stated.delayedDisclosureGivesTheSameProofs : Prop :=
  ∀
    {Keys Published X Proof Common Item Common' Own : Type}
    (Z : StatefulProver Keys Published X Proof)
    (read : X → Divided Common Item) (split : Proof → Divided Common' Own)
    (t : ℕ),
    let Z' := Z.disclosingLater read split t
    (∀ a b, Z.QueryBound a b → Z'.QueryBound a b) ∧
    ∀ hash keys n k (session : Z'.Session n k),
    ∀ view ∈ ((session.real keys).run hash).support,
    ∃ early : Z.Session n t,
      (let (secrets, _) := session.secrets; early.secrets = secrets) ∧
    ∃ all ∈ ((early.real keys).run hash).support, view.key = all.key ∧
      (view.proofs.filterMap fun (instruction, answer) =>
        instruction.getLeft?.map fun (common, _) => (common, answer)) =
      (all.proofs.map fun (x, proof) =>
        ((read x).common, some (split proof).common,
          (split proof).items.drop (read x).items.length)) ∧
      ∀ i item answer, (.inr (i, item), answer) ∈ view.proofs →
        ∃ x proof, all.proofs[i]? = some (x, proof) ∧
          item ∈ (read x).items ∧ let (_, own) := answer; own =
            (((read x).items.zip (split proof).items).lookup item).toList

def Stated.publishedJointProversDiscloseLater : Prop :=
  ∀
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → Published) (chosen),
    Published.RunTogether name chosen →
    let P i := (publishedProtocols files).protocol (name i)
    let ProvingStep := Σ i, DisclosedStep (P i).iop
    ∃ simulator : StatefulSimulator _ _
        (ProvingStep × ℕ ⊕ ℕ × ℕ × ProofRequest) _,
      (∀ state step number number', let S := simulator.simulateProof state
        S (.inl (step, number)) = S (.inl (step, number'))) ∧
      ∀ secrets,
      ∀ J ∈ (publishedProtocols files).jointProvers name secrets,
      let Z := jointProver (P · |>.iop) (P · |>.IsValid) chosen J secrets
      let read : ProvingStep → Divided ProvingStep (ℕ × ProofRequest) :=
        fun ⟨i, step⟩ => (⟨i, step.read.common⟩, step.read.items)
      let N := ∑ i, ((chosen i).links + 1)
      ∀ (t : StepCount) instructions, (Z.disclosingLater read id t).Hides
        (allIndexers fun i => (P i).iop.generateKeys) simulator instructions
        fun n _ =>
          if n ≤ 2 ^ 64 then 9 * (N + 1) * (t : ℕ) / 2 ^ 160 else 1

def Stated.disclosureNeedsNoQueries : Prop :=
  ∀ (t : ℕ),
    (∀ (P : HolographicProtocol) IsValid H bound secrets,
      (P.boundEnforcingProver IsValid H bound secrets t).WorksAtMost
        (.range .inr) t) ∧
    ∀ {Keys Published X Proof Common Item Common' Own : Type}
      (Z : StatefulProver Keys Published X Proof)
      (read : X → Divided Common Item) (split : Proof → Divided Common' Own),
      (Z.disclosingLater read split t).WorksAtMost (.range .inr) t

def Stated.refusedInstancesGetNoProof : Prop :=
  ∀ {Keys Published Instance Proof Note : Type}
    (note : Published → List (Instance × Proof) → Instance →
      DeterministicAlgorithm Note) (c : ℕ)
    (few : ∀ published proved x,
      (note published proved x).toRandomized.QueryBound c),
    ∃ lift : StatefulSimulator Keys Published Instance Proof →
        StatefulSimulator Keys Published (Instance × Bool) (Proof ⊕ Note),
      ∀ (Z : StatefulProver Keys Published Instance Proof) (N : ℕ),
      let Z' := Z.testing N note
      (∀ secrets earlier x u,
        ∃! decision, Z'.Admits secrets earlier (x, decision) u) ∧
      (∀ hash keys secrets published steps,
        (published, steps) ∈ Z'.possibleRuns hash keys secrets →
        let proved := steps.filterMap fun ((x, _), answer) =>
          answer.getLeft?.map (x, ·)
        (∀ x decision answer, ((x, decision), answer) ∈ steps →
          answer.isLeft = decision) ∧
        (published, proved) ∈ Z.possibleRuns hash keys secrets ∧
        proved.length ≤ N) ∧
      (∀ a b, Z.QueryBound a b → Z'.QueryBound a (max b c)) ∧
      ∀ index simulator ζ instances, Z.Hides index simulator N ζ →
        Z'.Hides index (lift simulator) instances
          fun n k => ζ (n + c * k) (min k N)

def Stated.requestsCanBeLeftOut : Prop :=
    (∀ (P : HolographicProtocol) hash r,
      (∀ C C' (proof : P.Proof) opening, proof.strings.batch = [] →
        (decides (P.checkAll C C' r proof opening)).evaluate hash = false) ∧
      ∀ p key cm cm' (proof : RequestProof), proof.batch = [] →
        (P.verifyRequest p key cm cm' r proof).evaluate hash = false) ∧
    ∀ claim (P : ExplicitProtocol claim) shapes, P.FormsBatches shapes →
    ∀ IsValid H bound secrets x earlier p (kept : List (ℕ × ProofRequest)),
      let Z := P.iop.batchProver IsValid H bound secrets
      bound.Admits earlier (some (p, kept)) →
      (kept.map fun (slot, _) => slot).Nodup →
      (∀ item ∈ kept, ∃ batch, Z.Admits x earlier (some (p, [item])) batch) →
      ∃ batch, Z.Admits x earlier (some (p, kept)) batch

def Stated.publishedBatchProversHideAtAnyQueries : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    let P := (publishedProtocols files).protocol name
    ∀ chosen, name.claim.bound.Covers chosen →
    ∃ simulator, ∀ x ∈ P.provers, ∀ steps,
      (P.iop.batchProver P.IsValid x.provers chosen .univ).Hides
        P.iop.generateKeys simulator steps fun n k =>
          generalZeroKnowledgeError (2 ^ 51) chosen.links k (n + k + 2 ^ 54) +
            k * (3 * n + 21 * 2 ^ 46 * k + 2 ^ 56) / 2 ^ 231

def Stated.publishedStaggeredProversAreCompleteAndHide : Prop :=
  ∀
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → Published) (chosen),
    Published.RunTogether name chosen →
    let P i := (publishedProtocols files).protocol (name i)
    ∃ simulator, ∀ secrets,
    ∀ J ∈ (publishedProtocols files).jointProvers name secrets,
      let Z := staggeredProver (P · |>.iop) (P · |>.IsValid) chosen J secrets
      let index := allIndexers fun i => (P i).iop.generateKeys
      (∀ hash, ∀ keys ∈ index.evaluate hash, ∀ n k (session : Z.Session n k),
      ∀ view ∈ ((session.real keys).run hash).support,
      ∃ published : _ → Publication, ∀ i, let (C, strings) := published i
        C = (published 0).commitment ∧
        (strings.weights.key, strings.safeguard.key) = (keys i).commitKeys ∧
        ((P i).iop.checkPublished (C, strings.safeguardCommitment)
          strings).evaluate hash = true ∧
        (∀ a, (.inl i, a) ∈ view.proofs → a = (published i, strings, [])) ∧
        (∀ step shown answer, (.inr ⟨i, step⟩, shown, answer) ∈ view.proofs →
          shown = published i) ∧
        (P i).iop.DisclosedPass (session.secrets.val i) hash
          (keys i).commitKeys (keys i).indexKey
          { key := published i
            proofs := view.proofs.filterMap fun (step, _, answer) =>
              step.getRight?.bind fun ⟨j, step⟩ =>
                if h : j = i then some (h ▸ step, answer) else none }) ∧
      let N := ∑ i, ((chosen i).links + 1)
      ∀ t : StepCount, Z.Hides index simulator t fun n _ =>
        if n ≤ 2 ^ 64 then 9 * (N + 1) * (t : ℕ) / 2 ^ 160 else 1

def Stated.publishedSharedWeightsRepresentMembers : Prop :=
  ∀
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → Published) (chosen),
    Published.RunTogether name chosen →
    let P i := (publishedProtocols files).protocol (name i)
    let variant i := (name i).claim.definition.proves
    ∀ i M, KL.Eval.IsMember (name i).claim.spec M →
    ∃ weights : ∀ j, (P j).iop.Weights,
      ((publishedProtocols files).jointProvers name
        {x | ∀ j, (x j).weights = weights j}).Nonempty ∧ ∀ j,
      (variant j = variant i → (P j).Represents (weights j) M) ∧
      (∀ N, M = .bf16 N → variant i ≠ some 1 → ∃ context softmax,
        (P j).Represents (weights j)
          (.bf16 (KL.Eval.Bf16.variant N context softmax))) ∧
      ∃ M', KL.Eval.IsMember (name j).claim.spec M' ∧
        (P j).Represents (weights j) M'

def Stated.fewInstancesTellLittle : Prop :=
  ∀ {Keys Published Instance Proof : Type} {l : ℕ}
    (Z : Fin (l + 1) → StatefulProver Keys Published Instance Proof)
    (index simulator N ζ) (hides : ∀ i, (Z i).Hides index simulator N ζ)
    (n n' k m : ℕ) (adversary : Keys → Bounded n
      {x : ∀ i, (Z i).Session n' (min k N) //
        (∀ i, (x i).verifier = (x 0).verifier ∧
          (x i).proofs = (x 0).proofs) ∧ ∀ view, (Set.range fun i =>
            (x i).nextInstance view).ncard ≤ m})
    (guess : Keys → (Published → InstanceVerifier Instance Proof) →
      InstanceView Published Instance Proof → Fin (l + 1)),
    (∑ i, Prob (do
        let some (keys, x) ← afterIndexer index adversary | pure False
        let view ← (x.val i).real keys
        pure (guess keys (x.val i).verifier view = i)) {won | won}) /
      (l + 1) ≤ m ^ k / (l + 1) + ζ (n + n') k

end Statements
