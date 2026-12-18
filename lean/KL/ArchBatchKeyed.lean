-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchKeyed.lean: the definitions of KL/ArchBatch over KL/KeyedNotion, in which the proofs are made. -/
import KL.ArchBatchList
import KL.KeyedGByKey
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
variable {lam : ℕ} {Key Model Safeguards Request Shown Told Group : Type}
variable (R : Relation Key Model Safeguards Request Shown) (A : Argument lam Key Model Safeguards Request)
structure Batching where
  (Shared Own : Type)
  prove : A.ProverKey → A.State → List Request → OracleAlgorithm lam ((Shared × (ℕ → Own)) × A.State)
  proof : Shared → Own → A.Proof
  place : Own → ℕ
variable {A} (B : Batching A)
def Batching.argument : Argument lam Key Model Safeguards (BatchOf Request) :=
  { A with
    Proof := B.Shared × List B.Own
    prove := fun pk st batch => (B.prove pk st batch.requests).bind fun out => .pure ((out.1.1, batch.marked.map (out.1.2 ·.2)), out.2)
    verify := fun vk cm cm' batch π => eachMarked (fun request own => A.verify vk cm cm' request (B.proof π.1 own)) batch.marked π.2 }
def Batching.linking (L : Linking A) : Linking B.argument :=
  { L with verifyOn := fun vk cm cm' link batch π => eachMarked (fun request own => L.verifyOn vk cm cm' link request (B.proof π.1 own)) batch.marked π.2 }
def Batching.linkingByKey (L : LinkingByKey A Group) : LinkingByKey B.argument Group :=
  { L with verifyOn := fun vk cm cm' link batch π => eachMarked (fun request own => L.verifyOn vk cm cm' link request (B.proof π.1 own)) batch.marked π.2 }
def Batching.extractor (E : Extractor A) : Extractor B.argument := ⟨E.model, E.safeguards⟩
def Relation.inBatches (room : Key → List Request → Prop) (shown : Key → Model → Safeguards → List Request → Told) : Relation Key Model Safeguards (BatchOf Request) Told where
  holds key model safeguards batch := ∀ member ∈ batch.marked, R.holds key model safeguards member.1
  takes key batch := room key batch.requests
  shown key model safeguards batch := shown key model safeguards batch.requests
def Simulator.ReadsOnly {X Seen : Type} {A : Argument lam Key Model Safeguards X} (S : Simulator A Told) (seen : X → Seen) : Prop :=
  ∀ st key x x' told, seen x = seen x' → S.prove st (key, x) told = S.prove st (key, x') told
def Batching.OneAtEachPlace (E : Extractor A) {Content : Type} (content : Request → Content) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  CheatsAtMost A E (fun keys cm cm' (x : Key × B.Shared × (Request × B.Own) × Request × B.Own) =>
      (A.verify (keys.2 x.1).2 cm cm' x.2.2.1.1 (B.proof x.2.1 x.2.2.1.2)).bind fun a => (A.verify (keys.2 x.1).2 cm cm' x.2.2.2.1 (B.proof x.2.1 x.2.2.2.2)).bind fun b => .pure (a && b))
    (fun _ _ x => B.place x.2.2.1.2 = B.place x.2.2.2.2 ∧ content x.2.2.1.1 ≠ content x.2.2.2.1) ε
/-- Batching.OneAtEachPlace, for any notion of the same request. -/
def Batching.SameAtEachPlace (E : Extractor A) (Same : Request → Request → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  CheatsAtMost A E (fun keys cm cm' (x : Key × B.Shared × (Request × B.Own) × Request × B.Own) =>
      (A.verify (keys.2 x.1).2 cm cm' x.2.2.1.1 (B.proof x.2.1 x.2.2.1.2)).bind fun a => (A.verify (keys.2 x.1).2 cm cm' x.2.2.2.1 (B.proof x.2.1 x.2.2.2.2)).bind fun b => .pure (a && b))
    (fun _ _ x => B.place x.2.2.1.2 = B.place x.2.2.2.2 ∧ ¬Same x.2.2.1.1 x.2.2.2.1) ε
/-- The same on a link, which the cheater names with its proofs. -/
def Batching.SameOnLinks (L : LinkingByKey A Group) (E : Extractor A) (Same : Request → Request → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  CheatsAtMost A E (fun keys cm cm' (x : L.Link × Key × B.Shared × (Request × B.Own) × Request × B.Own) => let y := x.2
      (L.verifyOn (keys.2 y.1).2 cm cm' x.1 y.2.2.1.1 (B.proof y.2.1 y.2.2.1.2)).bind fun a => (L.verifyOn (keys.2 y.1).2 cm cm' x.1 y.2.2.2.1 (B.proof y.2.1 y.2.2.2.2)).bind fun b => .pure (a && b))
    (fun _ _ x => B.place x.2.2.2.1.2 = B.place x.2.2.2.2.2 ∧ ¬Same x.2.2.2.1.1 x.2.2.2.2.1) ε
/-- An argument with links, batches, extractor and the simulator of batches. -/
structure Batched (lam : ℕ) (Key Model Safeguards Request Told : Type) where
  argument : Argument lam Key Model Safeguards Request
  linking : Linking argument
  batching : Batching argument
  extractor : Extractor argument
  simulator : (batching.linking linking).Simulator Told
namespace Batched
variable (X : Batched lam Key Model Safeguards Request Told)
def named : Named lam Key Model Safeguards (BatchOf Request) Told := ⟨X.batching.argument, X.batching.linking X.linking, X.batching.extractor X.extractor, X.simulator⟩
/-- The indexer gives no keys. -/
def refusing : Batched lam Key Model Safeguards Request Told := let X : Named lam Key Model Safeguards Request Told := .refusing
  ⟨X.argument, X.linking, ⟨Empty, Empty, nofun, nofun, nofun⟩, X.extractor, ⟨⟨Empty, .pure none, nofun, nofun⟩, nofun⟩⟩
end Batched
/-- The same with links by key. -/
structure BatchedByKey (lam : ℕ) (Key Model Safeguards Request Told Group : Type) where
  argument : Argument lam Key Model Safeguards Request
  linking : LinkingByKey argument Group
  batching : Batching argument
  extractor : Extractor argument
  simulator : (batching.linkingByKey linking).Simulator Told
namespace BatchedByKey
variable (X : BatchedByKey lam Key Model Safeguards Request Told Group)
def named : NamedByKey lam Key Model Safeguards (BatchOf Request) Told Group := ⟨X.batching.argument, X.batching.linkingByKey X.linking, X.batching.extractor X.extractor, X.simulator⟩
def refusing : BatchedByKey lam Key Model Safeguards Request Told Group := let X : Batched lam Key Model Safeguards Request Told := .refusing
  ⟨X.argument, ⟨Empty, Empty, nofun, nofun, nofun⟩, X.batching, X.extractor, ⟨X.simulator.toSimulator, fun _ => nofun⟩⟩
def ifPasses (Passes : Prop) (keyed : Passes → BatchedByKey lam Key Model Safeguards Request Told Group) : BatchedByKey lam Key Model Safeguards Request Told Group := if passes : Passes then keyed passes else .refusing
structure Secure (R : Relation Key Model Safeguards (BatchOf Request) Told) {Content : Type} (content : Request → Content) (group : Key → Group) (N links : Group → ℕ) (turns : ℕ) (α : ℝ≥0∞) (β ε : ℕ → ℕ → ℝ≥0∞) (ζ : ℕ → ℝ≥0∞) : Prop where
  secure : X.named.Secure R group N links turns α β ε ζ
  blind : X.simulator.toSimulator.ReadsOnly BatchOf.marked
  places : X.batching.OneAtEachPlace X.extractor content β
theorem refusing_secure {R Content} {content : Request → Content} {group N links turns α β ε ζ} : (refusing : BatchedByKey lam Key Model Safeguards Request Told Group).Secure R content group N links turns α β ε ζ :=
  ⟨⟨Proof.without_keys rfl rfl, Proof.without_keys rfl (PMF.pure_map _ _)⟩, nofun, fun _ _ _ _ _ _ _ => (Proof.Pr_pure none _ (by simp)).trans_le zero_le⟩
theorem ifPasses_secure {Passes keyed R Content} {content : Request → Content} {group N links turns α β ε ζ} (k : ∀ passes : Passes, (keyed passes : BatchedByKey lam Key Model Safeguards Request Told Group).Secure R content group N links turns α β ε ζ) :
    (ifPasses Passes keyed).Secure R content group N links turns α β ε ζ := by
  unfold ifPasses; split; exacts [k _, refusing_secure]
theorem ifPasses_givesKeys {Passes} {keyed : Passes → BatchedByKey lam Key Model Safeguards Request Told Group} (k : ∀ passes, (keyed passes).argument.GivesKeys) (passes : Passes) : (ifPasses Passes keyed).argument.GivesKeys := by
  unfold ifPasses; rw [dif_pos passes]; exact k _
end BatchedByKey
/-- Links that serve all keys, as links of the one group. -/
def Batched.byKey (X : Batched lam Key Model Safeguards Request Told) : BatchedByKey lam Key Model Safeguards Request Told Unit := ⟨X.argument, X.linking.byKey, X.batching, X.extractor, X.simulator.byKey⟩
end CommitAndProve.Preprocessing
