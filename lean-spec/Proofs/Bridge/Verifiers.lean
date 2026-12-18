-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.CommitBounds
import Proofs.Bridge.Core
import Proofs.Stated.PublishedGamesSlots
import Statements.Code.TwinsBoxes
/-! One explicit verifier, without the option for logging. -/
set_option autoImplicit false
namespace Statements.Bridge
open Surface.ProtocolName
open scoped Classical
/-- The earlier verifiers had an option for logging, which changes no decision (Proofs/Bridge/Unlogged). -/
def Unlogged : Prop := ∀ files (n : Published) log, explicitSlotVerifier files n log = explicitSlotVerifier files n false ∧ sameWeightsVerifier files n log = sameWeightsVerifier files n false
theorem complete_new (o : Drawn) (k : Stated.publishedArgumentsAreComplete) : Surface.New.publishedArgumentsAreComplete := fun files n =>
  let ⟨⟨a, _, b⟩, c, d⟩ := (complete_iff o).1 k files n; ⟨⟨a, b⟩, c, fun H m => ⟨(d H m).1, (d H m).2.1⟩⟩
theorem bounds_new (o : Drawn) (k : Stated.publishedArgumentsAreComplete) (k' : Stated.explicitSlotVerifiersDecideAsCompiled) : Surface.New.publishedChecksAreBoundedAndPartsNameSlots := fun files n =>
  let ⟨⟨_, a, _⟩, _, d⟩ := (complete_iff o).1 k files n; ⟨fun C C' π => ⟨fun r o => a C C' r π o, fun x => bits_bound.1 (k' files n.old).2 C C' x π⟩, commits files n.old, fun H m => (d H m).2.2⟩
theorem complete_old (o : Drawn) (k : Surface.New.publishedArgumentsAreComplete) (k' : Surface.New.publishedChecksAreBoundedAndPartsNameSlots) : Stated.publishedArgumentsAreComplete := (complete_iff o).2 fun files n =>
  let ⟨⟨a, b⟩, c, d⟩ := k files n; let ⟨e, _, f⟩ := k' files n; ⟨⟨a, fun C C' r π o => (e C C' π).1 r o, b⟩, c, fun H m => ⟨(d H m).1, (d H m).2, f H m⟩⟩
/-- The verifiers don't read the slot string of the earlier record. -/
theorem unslotted (files n log i layout key C) (π : ProofStrings) : explicitSlotVerifier files n log i layout key C π = explicitSlotVerifier files n log i layout key C (π.new.old π.safeguardCommitment) := by
  unfold explicitSlotVerifier Readable.verifierOf Proofs.Closed.runKeyed Proofs.Closed.run; rfl
section
variable {P : HolographicProtocol} (l : Option P.BatchLayout) (key C C') (π : Surface.SharedProof)
theorem decision_old : P.decision l key C (π.old C') = fun x : ProofRequest × Surface.SlotProof => decide (∃ p ∈ l, (P.slim.checkAll C C' x.1 ⟨p, key, π⟩ x.2).Passes blake2bHash) := by
  funext (r, s, o); cases l
  · simp [HolographicProtocol.decision]
  · simp only [all_old, Option.mem_def, Option.some.injEq, exists_eq_left', Bool.decide_eq_true]; rfl
theorem slotDecision_old : P.slotDecision l key C (π.old C') = fun x => decide (∃ p ∈ l, (P.slim.checkWithoutMessages C C' x ⟨p, key, π⟩).Passes blake2bHash) := by
  funext x; cases l
  · simp [HolographicProtocol.slotDecision]
  · simp only [bits_old _ _ _ _ C' [], Option.mem_def, Option.some.injEq, exists_eq_left', Bool.decide_eq_true]; rfl
end
theorem layouts_iff {P : HolographicProtocol} {read : ℕ → Option Bytes → Option P.BatchLayout} : ((∀ p, ∃ i bytes, read i bytes = some p) ∧ ∀ i bytes, ∀ p ∈ read i bytes, P.indexOf p = i ∧ ∃ label, P.describe p = (label, bytes.getD [])) ↔
    (∀ p, ∃ i bytes, read i bytes = some p) ∧ ∀ i bytes, ∀ p ∈ read i bytes, P.indexOf p = i ∧ P.slim.layoutBytes p = bytes.getD [] := by simp only [label_iff]
theorem decide_new (k : Stated.explicitSlotVerifiersDecideAsCompiled) : Surface.New.explicitVerifiersDecideAsCompiled := fun files n =>
  (k files n.old).1.imp fun _ k => ⟨layouts_iff.1 k.1, fun i bytes key C C' π l l' => by have := (k.2 false i bytes key C (π.old C') l l').2; rw [decision_old, slotDecision_old] at this; exact this⟩
theorem both_old (u : Unlogged) (k : Surface.New.explicitVerifiersDecideAsCompiled) (files) (n : Surface.ProtocolName) : let P := ((publishedProtocols files).protocol n.old).iop
    ∃ read : ℕ → Option Bytes → Option P.BatchLayout, ((∀ p, ∃ i bytes, read i bytes = some p) ∧ ∀ i bytes, ∀ p ∈ read i bytes, P.indexOf p = i ∧ ∃ label, P.describe p = (label, bytes.getD [])) ∧
      ∀ log i bytes key C π l l', explicitSlotVerifier files n.old log i bytes key C π l l' = (l.map (P.decision (read i bytes) key C π), l'.map (P.slotDecision (read i bytes) key C π)) :=
  (k files n).imp fun read k => ⟨layouts_iff.2 k.1, fun log i bytes key C π l l' => by
    have := k.2 i bytes key C π.safeguardCommitment π.new l l'
    rw [(u files n.old log).1, unslotted]
    refine this.trans (Prod.ext (congrArg (List.map · l) ?_) (congrArg (List.map · l') ?_))
    · exact (decision_old (read i bytes) key C π.safeguardCommitment π.new).symm.trans (funext fun (_, _, _) => by cases read i bytes <;> rfl)
    · refine (slotDecision_old (read i bytes) key C π.safeguardCommitment π.new).symm.trans (funext fun _ => ?_)
      cases read i bytes; · rfl
      exact congrArg (fun c => (decides c).evaluate blake2bHash) ((bits_old _ _ _ ⟨_, key, π.new⟩ π.safeguardCommitment []).symm.trans (bits_old _ _ _ ⟨_, key, π.new⟩ π.safeguardCommitment π.slotString))⟩
theorem slots_old (u : Unlogged) (k : Surface.New.explicitVerifiersDecideAsCompiled) (k' : Surface.New.publishedChecksAreBoundedAndPartsNameSlots) : Stated.explicitSlotVerifiersDecideAsCompiled := fun files => forall_old.2 fun n =>
  ⟨(both_old u k files n).imp fun _ k => ⟨k.1, fun log i bytes key C π l l' => ⟨congrArg Prod.fst (k.2 log i bytes key C π l []), k.2 ..⟩⟩, bits_bound.2 fun C C' x π => ((k' files n).1 C C' π).2 x⟩
theorem decide_old (u : Unlogged) (k : Surface.New.explicitVerifiersDecideAsCompiled) : Stated.explicitVerifiersDecideAsCompiled := fun files => forall_old.2 fun n =>
  (both_old u k files n).imp fun _ k => ⟨k.1, fun log i bytes key C π l => congrArg Prod.fst (k.2 log i bytes key C π l [])⟩
end Statements.Bridge
