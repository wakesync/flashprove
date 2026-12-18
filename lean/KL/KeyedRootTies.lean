-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootTies.lean: steps 5 and 7 under a root, with BLAKE2b, are the kits' checks, the twins' checks and the verifier under a key; and klo's yes is a twin's. -/
import KL.KeyedRootGrove
import KL.KeyedRootWrap
import KL.KeyedRootGame
import KL.KeyedKitsSealed
import KL.KeyedTopKits
import KL.PathsSchemeTie
noncomputable section
namespace KL.Keyed
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open Keyed.Top (atKit linkAt)
open Quick.Run (L)
open Keyed.Proof.Sound
open scoped ENNReal Classical
namespace Kits.Root
variable {K : Kits} {T : K.Root}
/-- The kits' part of a commitment with its proof. -/
def ofKits (made : Told K × Shown K) : (K.Kit → Sealed) × (K.Kit → Bytes) := (made.1.2, made.2.2)
end Kits.Root
namespace Tree
open Kits.Root (Told Shown ofKits)
variable {T : Tree}
/-- The files that klo reads for a twin on first copies, with its request. -/
def kloFiles (request : List Token × List Token) (shared : Shared) (receipt report : ByteArray) : Cards.Rooted.Files := ⟨shared, (none, none), (request.1, request.2, receipt), [report]⟩
/-- The model's commitment and proof hold these files at this kit, wherever the one-time files are cut. -/
def Holds {K : Kits} (model : Told K × Shown K) (kit : K.Kit) (shared : Shared) (receipt report : ByteArray) : Prop :=
  ((model.1.2 kit).2 ++ model.2.2 kit = L shared.weights ∧ model.1.1.2 ++ model.2.1.1.1 = L shared.guardWeights) ∧ model.2.1.1.2 = L shared.guardNames ∧
  model.2.1.2 kit = (L shared.names, [L shared.batch, L receipt, L report])
end Tree
end KL.Keyed
