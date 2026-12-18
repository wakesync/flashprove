-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.PublishedGamesTwins
import Proofs.Bridge.Stated.Enforcing
import Proofs.Bridge.Stated.EnforcingRestricted
import Proofs.Bridge.Middle.Enforcing
/-! The theorems on enforced bounds and opened slots on the earlier record of proof strings, which say the same. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface
open KL
def New₁.publishedSlotOpeningIsZeroKnowledge : Prop :=
  ∀ (files : AuxiliaryFiles) (name : ProtocolName),
    let P := publishedProtocols files name
    ∀ bound, name.claim.bound.Covers bound → ∃ simulator, ∀ H ∈ P.provers,
      let Z := (P.iop.batchProver₁ P.IsValid H bound).openingSlots id
        DisclosedStep.disclosing
      (∀ hash, let keys := P.iop.generateKeys.evaluate hash
        ∀ x published steps, (published, steps) ∈ Z.possibleRuns hash keys x →
          P.iop.OpenedPass₁ x hash keys published steps) ∧
      let Hidden (steps : ℕ) error := Z.IsZeroKnowledge P.iop.generateKeys
        simulator (errorUpTo steps error)
      HoldsWithBatchErrors Hidden bound.links

def New₁.publishedBoundEnforcingProversAreZeroKnowledge : Prop :=
  ∀ (files : AuxiliaryFiles) (name : ProtocolName),
    let P := publishedProtocols files name
    ∀ bound, name.claim.bound.Covers bound →
    ∃ simulator : StatefulSimulator _ _ (BatchInstruction P.iop) _,
      (∀ state p number number', let S := simulator.simulateProof state
        S (.inl (some (p, number))) = S (.inl (some (p, number')))) ∧
      ∀ H ∈ P.provers,
      let Z := P.iop.boundEnforcingProver₁ P.IsCorrectlyScored H bound
      (∀ steps, (Z steps).QueryBound (2 ^ 66) (2 ^ 55) ∧
        ∀ hash, let keys := P.iop.generateKeys.evaluate hash
        ∀ x batches published instructions, (published, instructions) ∈
            (Z steps).possibleRuns hash keys (x, batches) →
          P.iop.InstructionsPass₁ bound x hash keys published instructions) ∧
      let Hidden steps error := (Z steps).IsZeroKnowledge
        P.iop.generateKeys simulator (errorUpTo ⊤ error)
      HoldsWithBatchErrors Hidden bound.links

def New₁.publishedLateSlotOpeningIsZeroKnowledge : Prop :=
  ∀ (files : AuxiliaryFiles) (name : ProtocolName),
    let protocol := publishedProtocols files name
    let P := protocol.iop
    let bitsAt := publishedSlotBits files name
    (let revealed (block : Dsl.Constraints) := block.reveal.length
    ∀ p x messages slot, bitsAt p x messages slot <
      2 ^ ((protocol.spec.blocks.map revealed).sum + 1)) ∧
    ∀ bound, name.claim.bound.Covers bound →
    let Z (H : P.Provers) steps := P.slotOpeningProver₁
      protocol.IsCorrectlyScored bitsAt H bound steps
    (∀ H ∈ protocol.provers, ∀ steps,
      (Z H steps).QueryBound (2 ^ 66) (2 ^ 55) ∧
      ∀ hash, let keys := P.generateKeys.evaluate hash
      ∀ x named C first proofs, ((C, first), proofs) ∈
          (Z H steps).possibleRuns hash keys (x, named) →
        let instructions := leftEntries proofs
        ((C, first), instructions) ∈ (P.boundEnforcingProver₁
          protocol.IsCorrectlyScored H bound steps).possibleRuns hash keys
            (x, named) ∧
        let stringsOf : Statements.StepAnswer × Bytes → ProofStrings
          | ((strings, _), _) => strings
        ∀ i p slot bits answer,
          (.inr (i, p, slot, bits), answer) ∈ proofs → ∃ number earlier,
          (leftEntries instructions)[i]? = some (some (p, number), earlier) ∧
          earlier.map stringsOf = answer.map stringsOf ∧
          ∀ a ∈ answer, let ((strings, parts), _) := a
            ∃ opening read, parts = [([], opening)] ∧
            (P.checkWithoutMessages₁ C
              first.safeguardCommitment ⟨slot, read, opening⟩
              ⟨p, keys.verifierKey p, strings⟩).Passes hash ∧
            (∀ r ∈ (named number)[slot]?, P.WellFormed r.prompt r.output →
              read = bits ∧ bits = r.bits) ∧
            ∀ r disclosed, (.inr (i, p, slot, r), some disclosed) ∈
                instructions → let ((_, parts), _) := disclosed
              ∃ slotString, parts = [(slotString, opening)] ∧
                slotNumber slotString = slot) ∧
    ∃ simulator : StatefulSimulator ..,
      (∀ state p number number',
        let S number := simulator.simulateProof state
          (.inl (.inl (some (p, number))))
        S number = S number') ∧
      ∀ H ∈ protocol.provers,
      let Hidden steps error := (Z H steps).IsZeroKnowledge P.generateKeys
        simulator (errorUpTo ⊤ error)
      HoldsWithBatchErrors Hidden bound.links

def New₁.disclosingAndOpeningNeedNoQueries : Prop :=
  ∀ (P : HolographicIOP)
    (IsValid bitsAt H bound) (steps : ℕ),
    (P.boundEnforcingProver₁ IsValid H bound steps).WorksAtMost
      (.range .inr) steps ∧
    (P.slotOpeningProver₁ IsValid bitsAt H bound steps).WorksAtMost
      (Set.range (.inl ∘ .inl))ᶜ steps

def New₁.restrictedBoundEnforcingProversAreZeroKnowledge : Prop :=
  ∀ (files : AuxiliaryFiles) (name : ProtocolName),
    name.IsRestricted →
    let P := publishedProtocols files name
    ∀ bound, name.claim.bound.Covers bound →
    ∃ simulator : StatefulSimulator _ _ (BatchInstruction P.iop) _,
      (∀ state p number number', let S := simulator.simulateProof state
        S (.inl (some (p, number))) = S (.inl (some (p, number')))) ∧
      ∀ H ∈ (restrictedProvers files name).provers,
      let Y := P.iop.boundEnforcingProver₁ P.IsCorrectlyScored H.toProvers bound
      let AllProvable : P.iop.Secrets × (ℕ → List ProofRequest) →
          List (BatchInstruction P.iop) → BatchInstruction P.iop → Unit → Prop
        | (x, batches), earlier, instruction, _ => ∀ p number,
          Sum.inl (some (p, number)) ∈ instruction :: earlier →
          H.Provable x p (batches number)
      let Z steps := (Y steps).restrictedTo AllProvable
      (∀ steps, (Z steps).QueryBound (2 ^ 66) (2 ^ 55) ∧
        ∀ hash, let keys := P.iop.generateKeys.evaluate hash
        ∀ x batches published instructions, (published, instructions) ∈
            (Z steps).possibleRuns hash keys (x, batches) →
          P.iop.InstructionsPass₁ bound x hash keys published instructions) ∧
      let Hidden steps error := (Z steps).IsZeroKnowledge
        P.iop.generateKeys simulator (errorUpTo ⊤ error)
      HoldsWithBatchErrors Hidden bound.links


theorem Sim.runs_old {K A A' X Y Y' : Type} {Z : StatefulProver K A X Y} {Z' : StatefulProver K A' X Y'} (c : Sim Z Z') {h k x p l} (r : (p, l) ∈ Z'.possibleRuns h k x) :
    (c.gP p, l.map (Prod.map id c.gY)) ∈ Z.possibleRuns h k (c.s x) := c.runs.2 ⟨_, _, r, rfl, rfl⟩
theorem Sim.runs_new {K A A' X Y Y' : Type} {Z : StatefulProver K A X Y} {Z' : StatefulProver K A' X Y'} (c : Sim Z Z') {h k x p l} (r : (c.gP p, l.map (Prod.map id c.gY)) ∈ Z.possibleRuns h k (c.s x)) :
    (p, l) ∈ Z'.possibleRuns h k x := by
  obtain ⟨p', l', r, a, b⟩ := c.runs.1 r
  have i : Function.Injective (Prod.map (id : X → X) c.gY) := Function.injective_id.prodMap (Function.LeftInverse.injective c.hY)
  rwa [Function.LeftInverse.injective c.hP a, List.map_injective_iff.2 i b]
theorem slots_same : New₁.publishedSlotOpeningIsZeroKnowledge ↔ New.publishedSlotOpeningIsZeroKnowledge := forall₄_congr fun files n b _ => by
  let c H := slots_sim (publishedProtocols files n).IsValid H b
  refine ⟨fun ⟨S, k⟩ => ⟨S.recast Publication.new (Prod.map StepAnswer.new id), fun H m => ⟨fun h x p l r => openedPass_old.1 ((k H m).1 h x _ _ ((c H).runs_old r)), fun s => (c H).zk_new ((k H m).2.1 s), fun u => (c H).zk_new ((k H m).2.2 u)⟩⟩,
    fun ⟨S, k⟩ => ⟨S.recast Publication.old (Prod.map StepAnswer.old id), fun H m => ⟨fun h x p l r => ?_, fun s => (c H).zk_old ((k H m).2.1 s), fun u => (c H).zk_old ((k H m).2.2 u)⟩⟩⟩
  obtain ⟨p', l', r', rfl, rfl⟩ := (c H).runs.1 r; exact openedPass_old.2 ((k H m).1 h x _ _ r')
theorem enforcing_same : New₁.publishedBoundEnforcingProversAreZeroKnowledge ↔ New.publishedBoundEnforcingProversAreZeroKnowledge := forall₄_congr fun files n b _ => by
  let c H t := enforcing_sim (publishedProtocols files n).IsCorrectlyScored H b t
  refine ⟨fun ⟨S, same, k⟩ => ⟨S.recast Publication.new Answer.new, fun _ _ _ _ => congrArg (_ <$> ·) (same ..), fun H m => ⟨fun t => ⟨(c H t).bound_new ((k H m).1 t).1,
      fun h x z p l r => instructionsPass_old.1 (((k H m).1 t).2 h x z _ _ ((c H t).runs_old r))⟩, fun s => (c H s).zk_new ((k H m).2.1 s), fun u => (c H _).zk_new ((k H m).2.2 u)⟩⟩,
    fun ⟨S, same, k⟩ => ⟨S.recast Publication.old Answer.old, fun _ _ _ _ => congrArg (_ <$> ·) (same ..), fun H m => ⟨fun t => ⟨(c H t).bound_back _ (enforcing_like _ H b t) ((k H m).1 t).1,
      fun h x z p l r => ?_⟩, fun s => (c H s).zk_old ((k H m).2.1 s), fun u => (c H _).zk_old ((k H m).2.2 u)⟩⟩⟩
  obtain ⟨p', l', r', rfl, rfl⟩ := ((c H t).runs (x := (x, z))).1 r; exact instructionsPass_old.2 (((k H m).1 t).2 h x z _ _ r')
theorem restricted_same : New₁.restrictedBoundEnforcingProversAreZeroKnowledge ↔ New.restrictedBoundEnforcingProversAreZeroKnowledge := forall₅_congr fun files n _ b _ => by
  let c (H : RestrictedProvers (publishedProtocols files n).iop) t := (enforcing_sim (publishedProtocols files n).IsCorrectlyScored H.toProvers b t).restrictedTo
    (Q := fun x earlier y _ => ∀ p n, Sum.inl (some (p, n)) ∈ y :: earlier → H.Provable x.1 p (x.2 n)) (Q' := fun x earlier y _ => ∀ p n, Sum.inl (some (p, n)) ∈ y :: earlier → H.Provable x.1 p (x.2 n)) fun _ _ _ _ => .rfl
  refine ⟨fun ⟨S, same, k⟩ => ⟨S.recast Publication.new Answer.new, fun _ _ _ _ => congrArg (_ <$> ·) (same ..), fun H m => ⟨fun t => ⟨(c H t).bound_new ((k H m).1 t).1,
      fun h x z p l r => instructionsPass_old.1 (((k H m).1 t).2 h x z _ _ ((c H t).runs_old r))⟩, fun s => (c H s).zk_new ((k H m).2.1 s), fun u => (c H _).zk_new ((k H m).2.2 u)⟩⟩,
    fun ⟨S, same, k⟩ => ⟨S.recast Publication.old Answer.old, fun _ _ _ _ => congrArg (_ <$> ·) (same ..), fun H m => ⟨fun t => ⟨(c H t).bound_back _ (enforcing_like _ H.toProvers b t) ((k H m).1 t).1,
      fun h x z p l r => ?_⟩, fun s => (c H s).zk_old ((k H m).2.1 s), fun u => (c H _).zk_old ((k H m).2.2 u)⟩⟩⟩
  obtain ⟨p', l', r', rfl, rfl⟩ := ((c H t).runs (x := (x, z))).1 r; exact instructionsPass_old.2 (((k H m).1 t).2 h x z _ _ r')
theorem mem_old {X : Type} {y : X} {a l} : (y, a) ∈ List.map (Prod.map id Answer.old) l ↔ ∃ a', (y, a') ∈ l ∧ a = Answer.old a' :=
  ⟨fun m => by obtain ⟨⟨_, _⟩, m', ⟨⟩⟩ := List.mem_map.1 m; exact ⟨_, m', rfl⟩, fun ⟨_, m, e⟩ => e ▸ List.mem_map_of_mem m⟩
theorem late_same : New₁.publishedLateSlotOpeningIsZeroKnowledge ↔ New.publishedLateSlotOpeningIsZeroKnowledge := forall₂_congr fun files n => and_congr_right' (forall₂_congr fun b _ => by
  let V := (publishedProtocols files n).IsCorrectlyScored; let β := publishedSlotBits files n
  let c H t := opening_sim V H b t β; let e H t := enforcing_sim V H b t
  refine and_congr (forall₃_congr fun H _ t => and_congr ⟨(c H t).bound_new, (c H t).bound_back _ (opening_like V H b t β)⟩ (forall₃_congr fun h x z => ⟨fun k C C' first l r => ?_, fun k C first l r => ?_⟩))
    ⟨fun ⟨S, same, k⟩ => ⟨S.recast Publication.new Answer.new, fun _ _ _ _ => congrArg (_ <$> ·) (same ..), fun H m => ⟨fun s => (c H s).zk_new ((k H m).1 s), fun u => (c H _).zk_new ((k H m).2 u)⟩⟩,
      fun ⟨S, same, k⟩ => ⟨S.recast Publication.old Answer.old, fun _ _ _ _ => congrArg (_ <$> ·) (same ..), fun H m => ⟨fun s => (c H s).zk_old ((k H m).1 s), fun u => (c H _).zk_old ((k H m).2 u)⟩⟩⟩
  · obtain ⟨u, v⟩ := k C _ _ ((c H t).runs_old r)
    erw [left_mapped] at u v; erw [left_mapped] at v
    refine ⟨(e H t).runs_new u, fun i p slot bits a m => ?_⟩
    obtain ⟨j, _, q, same, w⟩ := v i p slot bits _ (mem_old.2 ⟨a, m, rfl⟩)
    rw [List.getElem?_map] at q; obtain ⟨⟨_, a'⟩, q', ⟨⟩⟩ := Option.map_eq_some_iff.1 q
    refine ⟨j, a', q', strings_same.1 same, ?_⟩
    rintro ⟨⟨⟨D, s⟩, parts⟩, rest⟩ ⟨⟩
    obtain ⟨o, read, w₁, w₂, w₃, w₄⟩ := w _ rfl
    exact ⟨o, read, w₁, w₂, w₃, fun r ((_, _), _) m => w₄ r _ (mem_old.2 ⟨_, m, rfl⟩)⟩
  · obtain ⟨⟨⟨C₀, C'⟩, first'⟩, l', r', ⟨⟩, rfl⟩ := ((c H t).runs (x := (x, z))).1 r
    obtain ⟨u, v⟩ := k _ C' first' l' r'
    erw [left_mapped]; dsimp only; erw [left_mapped]
    refine ⟨(e H t).runs_old u, fun i p slot bits a m => ?_⟩
    obtain ⟨a₀, m', rfl⟩ := mem_old.1 m
    obtain ⟨j, a', q, same, w⟩ := v i p slot bits a₀ m'
    refine ⟨j, Answer.old a', by rw [List.getElem?_map, q]; rfl, strings_same.2 same, fun y hy => ?_⟩
    obtain ⟨⟨⟨⟨D, s⟩, parts⟩, rest⟩, rfl, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨o, read, w₁, w₂, w₃, w₄⟩ := w _ rfl
    refine ⟨o, read, w₁, w₂, w₃, fun r d m => ?_⟩
    obtain ⟨_ | ⟨⟨_, _⟩, _⟩, m₀, ⟨⟩⟩ := mem_old.1 m
    exact w₄ r _ m₀)
theorem idle_old (k : New.disclosingAndOpeningNeedNoQueries) : New₁.disclosingAndOpeningNeedNoQueries := fun P V β H b t => by
  have back {α β} {a : RandomizedAlgorithm α} {a' : RandomizedAlgorithm β} (e : discard a = discard a') (u : a'.QueryBound 0) : a.QueryBound 0 :=
    Proofs.bound_unmap' (fun _ => ()) (show RandomizedAlgorithm.QueryBound (discard a) 0 from e ▸ Proofs.bound_map' (fun _ => ()) u)
  obtain ⟨a, c⟩ := k P V β H b t
  exact ⟨⟨fun k s y m u => back (enforcing_like V H b t k s y u) (a.1 _ _ y m u), fun x l y m u v => a.2 x l y m u (((enforcing_sim V H b t).admits ..).1 v)⟩,
    fun k s y m u => back (opening_like V H b t β k s y u) (c.1 _ _ y m u), fun x l y m u v => c.2 x l y m u (((opening_sim V H b t β).admits ..).1 v)⟩
end Statements.Surface
