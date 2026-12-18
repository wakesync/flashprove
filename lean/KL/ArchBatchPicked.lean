-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchPicked.lean: the batches of KL/ArchBatch with the picks of KL/ArchPicked. Spec and parameters are picked after queries to the oracle, and for completeness and zero knowledge also model and constraints. Definitions only.
Limits. Those of the two files, but that inputs and data are fixed before the oracle. What the parameters declare of batches reads no digest. -/
import KL.ArchPicked
import KL.ArchBatch
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Architecture
namespace Family
variable {lam : ℕ} {Input : Type} {blocks : Input → ℕ} {Key Request Content Group : Input → Type} {Data : ∀ input, Part (blocks input) → Type} (F : Family lam Key Data Request)
  (B : ∀ input digests, Batching (F.argument input digests)) (content : ∀ input, Request input → Content input) (E : F.Extractor) (ε : ℕ → ℕ → ℝ≥0∞)
/-- **The commitment to each request binds**, at an input of the provider's choice: no two requests of unlike content pass at one place of one shared part. -/
def OneAtEachPlace : Prop :=
  F.CheatsAtMost E (fun input digests keys cm (x : let B := B input digests; Key input × B.Shared × (Request input × B.Own) × Request input × B.Own) => let A := F.argument input digests; let B := B input digests
      (A.verify (keys.2 x.1).2 cm x.2.2.1.1 (B.proof x.2.1 x.2.2.1.2)).bind fun a => (A.verify (keys.2 x.1).2 cm x.2.2.2.1 (B.proof x.2.1 x.2.2.2.2)).bind fun b => .pure (a && b))
    (fun input digests _ x => (B input digests).place x.2.2.1.2 = (B input digests).place x.2.2.2.2 ∧ content input x.2.2.1.1 ≠ content input x.2.2.2.1) ε
/-- The same on a link, which the cheater names with its proofs. -/
def OneAtEachPlaceOn (L : ∀ input digests, Links (F.argument input digests) (Group input)) : Prop :=
  F.CheatsAtMost E (fun input digests keys cm (x : let B := B input digests; (L input digests).Link × Key input × B.Shared × (Request input × B.Own) × Request input × B.Own) => let L := L input digests; let B := B input digests; let y := x.2
      (L.verifyOn (keys.2 y.1).2 cm x.1 y.2.2.1.1 (B.proof y.2.1 y.2.2.1.2)).bind fun a => (L.verifyOn (keys.2 y.1).2 cm x.1 y.2.2.2.1 (B.proof y.2.1 y.2.2.2.2)).bind fun b => .pure (a && b))
    (fun input digests _ x => (B input digests).place x.2.2.2.1.2 = (B input digests).place x.2.2.2.2.2 ∧ content input x.2.2.2.1.1 ≠ content input x.2.2.2.2.1) ε
end Family

variable {lam : ℕ} {C : Claims}
/-- A scheme with links and batches whose step 2 hashes, its extractor and the simulators of batches. -/
structure HashedBatches (lam : ℕ) (D : C.OnBatches) extends Family lam C.Key C.Data C.Request where
  derive : C.Spec → C.Par → C.PublicParameters
  batching : ∀ pp digests, Batching (argument pp digests)
  Group : C.PublicParameters → Type
  group : ∀ pp, C.Key pp → Group pp
  links : ∀ pp digests, Links (argument pp digests) (Group pp)
  /-- N, counted in proofs, and the most links for each group, and the proofs and links in all. -/
  (requests most : ∀ pp, Group pp → ℕ)
  turns : C.PublicParameters → ℕ
  extractor : ∀ pp digests, Extractor (argument pp digests)
  simulator : ∀ pp digests, Trace lam → Simulator (batching pp digests).argument (D.Told pp)
  linkedSimulator : ∀ pp digests, Trace lam → Simulator (((batching pp digests).links (links pp digests)).argument (group pp)) (Option (D.Told pp))
namespace HashedBatches
variable {D : C.OnBatches} (X : HashedBatches lam D)
/-- The scheme with a batch as the request. -/
def hashed : Hashed lam D.claims := { X with argument := fun pp digests => (X.batching pp digests).argument, links := fun pp digests => (X.batching pp digests).links (X.links pp digests) }
abbrev at' (input : C.Spec × C.Par) : C.PublicParameters := X.derive input.1 input.2
/-- The steps for one client, over the two inputs. -/
def onInputs : Family lam (C.Key <| X.at' ·) (C.Data <| X.at' ·) (C.Request <| X.at' ·) := ⟨(X.Digests <| X.at' ·), (X.digests <| X.at' ·), (X.argument <| X.at' ·)⟩
/-- **With all picks after queries** the four properties hold for batches, without links and with them; the simulators read marked requests alone, and the queries of the secrets' pick; and the commitments to requests bind. -/
structure IsSecure (Admits : C.Spec → C.Par → Prop) (α : ℝ≥0∞) (β ε : ℕ → ℕ → ℝ≥0∞) (ζ : ℕ → ℝ≥0∞) : Prop where
  secure : X.hashed.IsSecure Admits α β ε ζ
  blind : ∀ pp digests asked, (X.simulator pp digests asked).ReadsOnly BatchOf.marked ∧ (X.linkedSimulator pp digests asked).ReadsOnly (Option.map BatchOf.marked)
  places : X.onInputs.OneAtEachPlace (X.batching <| X.at' ·) (D.content <| X.at' ·) (X.extractor <| X.at' ·) β
  placesOnLinks : X.onInputs.OneAtEachPlaceOn (X.batching <| X.at' ·) (D.content <| X.at' ·) (X.extractor <| X.at' ·) β (X.links <| X.at' ·)
end HashedBatches
end CommitAndProve.Architecture
