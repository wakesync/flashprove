-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JointTurned.lean: two hash functions that differ by a permutation of IDs, and steps that follow it. -/
import KL.StarShow
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint
open VerifiableInference Ride Star
open HashCore (bitsOfBytes)
/-- IDs are moved where they are made and where a batch names them; all else is the same. -/
structure Turned (σ : Digest → Digest) (h h' : Hash) : Prop where
  made : ∀ x, h' (bitsOfBytes (tagged 7 x)) = σ (h (bitsOfBytes (tagged 7 x)))
  named : ∀ a c u c' v, List.length u = 130 → List.length v = 64 → h' (chainInput zeros "batch" (a ++ digestBytes (σ c) ++ u ++ digestBytes (σ c') ++ v)) = h (chainInput zeros "batch" (a ++ digestBytes c ++ u ++ digestBytes c' ++ v))
  rest : ∀ y, (∀ x, y ≠ bitsOfBytes (tagged 7 x)) → (∀ d, y ≠ chainInput zeros "batch" d) → h' y = h y
/-- Steps at h' from a moved state are those at h, with files and state moved; only seals are laid. -/
structure Follows (h h' : Hash) {I : Interface} (c : Star.Layer I) (f : I.BatchFile → I.BatchFile) (g : I.Part → I.Part) (m : c.State → c.State) : Prop where
  laid : ∀ s, c.laid (m s) = c.laid s
  batch : ∀ s b, (c.batch (m s) b).run h' = ((c.batch s b).run h).map fun y => ((y.1.1, f y.1.2.1, y.1.2.2), m y.2)
  part : ∀ s t a, (c.part (m s) t a).run h' = ((c.part s t a).run h).map (Prod.map (Option.map g) m)
  seals : let Sealed s := ∀ y, c.laid s y ≠ none → HasUse [6, 23, 24, 26] y
    ∀ s, Sealed s → (∀ b, ∀ y ∈ ((c.batch s b).run h).support, Sealed y.2) ∧ ∀ t a, ∀ y ∈ ((c.part s t a).run h).support, Sealed y.2
variable (σ : Digest → Digest) {Report : Type}
def movedFiles (f : ProofFiles) : ProofFiles := { f with safeguardCommitment := σ f.safeguardCommitment }
def movedBatch : (Ride.Linked Unit Report).BatchFile → (Ride.Linked Unit Report).BatchFile := Option.map (Sum.map (Prod.map (movedFiles σ) id) (List.map (movedFiles σ)))
def movedPart : (Ride.Linked Unit Report).Part → (Ride.Linked Unit Report).Part := Prod.map (movedFiles σ) id
def movedOwn : Commitment × List ProofFiles → Commitment × List ProofFiles := Prod.map σ (List.map (movedFiles σ))
def movedPost : Posted → Posted := Prod.map σ id
end FlashProve.Compiler.Joint
