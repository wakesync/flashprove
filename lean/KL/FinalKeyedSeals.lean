-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedSeals.lean: statements 4 and 5 under keys where the provider also publishes all tags and seals at the start, or hands notes to refused requests. -/
import KL.FinalKeyedRooms
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference.Recast
variable {I : Interface} {X A B : Type}
/-- A public program runs at the start, and its result is published. -/
def telling (I : Interface) (d : DeterministicOracleAlgorithm X) : Recast I I.Mode (I.Published × X) I.BatchFile := ⟨X, fun _ _ => d, Prod.mk, fun _ => id, id, fun _ _ => rfl, fun _ _ file => pure (file, id), fun _ => id⟩
theorem telling_hides [Inhabited I.Package] {d : DeterministicOracleAlgorithm X} {a} (few : d.asExperimentStep.QueryBound a) {s : Service I} {sim : ServiceSimulator I A B} {leak ε} {limits : Limits I.Mode} (le : a ≤ limits.queries)
    (k : ZeroKnowledgeBy sim s leak limits ε) : ZeroKnowledgeBy ((telling I d).simulator sim) (s.recast (telling I d)) leak { limits with queries := limits.queries - a } ε :=
  Recast.hides (R := telling I d) (limits := { limits with queries := limits.queries - a }) (a := a) (b := 0) (fun _ _ _ => id) (fun _ _ => rfl) ⟨fun _ _ => few, fun _ _ _ => trivial⟩
    (by dsimp only; rwa [Nat.mul_zero, Nat.add_zero, Nat.sub_add_cancel le])
end VerifiableInference.Recast
namespace KL.Final
open KL.Paths FlashProve FlashProve.Compiler VerifiableInference
/-- Tag and seal at each mode. -/
def seals {Mode : Type} (N : Indexing Mode Tag) : DeterministicOracleAlgorithm (Mode → Tag × Bytes) := do let made ← N.run; pure fun mode => ((N.at made mode).tag, (N.at made mode).sealed)
/-- **The note for a request that gets no proof**: the hash of the batch's file, the slots' root, the slot and its seal. -/
def refusing (Places : Type) : Recast (keyedBatches Places) Places (List ProofFiles) (keyedBatches Places).BatchFile :=
  ⟨Unit, fun _ _ => pure (), fun files _ => files, fun _ => id, id, fun _ _ => rfl, fun _ _ file => do
    let digest ← Compiler.hash (tagged 9 file.2.1.batch)
    pure (file, fun own => (own.1, own.2.or (some (digest ++ file.2.2.1 ++ (littleEndian 4 own.1 ++ digestBytes (file.2.2.2 own.1).2.1))))), fun _ => id⟩
end KL.Final
