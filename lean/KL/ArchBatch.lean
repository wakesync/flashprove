-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatch.lean: batches, an extension on top of the seven steps of KL/ArchNotion. Definitions only. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
One proof serves several requests of several clients. It has a shared part and a part for each client, and each client runs step 7 on its own request. Only step 6 changes.
The properties are those of the notion, read with a batch in the place of a request. A mark on a request says that its client is corrupted; the provider isn't told the marks.
Limits. Those of KL/ArchNotion. N counts proofs, each with as many requests as its key has room for. Who forms the batches is outside: what their forming tells isn't counted. The place of a corrupted client's request shows to it.
Marks come with the batch: no client is corrupted later. What an honest client does with its part is outside. Spec, parameters and data are fixed before the oracle.
In completeness and zero knowledge a corrupted client's request holds. What a client with a wrong or refused request gets and learns (its refusal, the bits at its place) isn't covered here; see KL/ArchBatchWrongTop.
Others' requests are hidden up to the declared value, so a theorem of this form is worth as much as that value is small (KL/ArchBatchTold). A marked place p shows that more than p requests stand in the list.
Against the proposal: the commitments to requests lie in the proof, not in the instance, and nothing is extracted from them; clients that want one batch compare the shared part. That an honest part names its own place is a clause beside IsSecure (KL/ArchBatchOwnPlace). -/
import KL.ArchNotion
import KL.ArchBatchList
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Architecture
variable {lam blocks : ℕ} {Key Request Shown Told Group : Type} {Data : Part blocks → Type}
variable (R : Relation Key Data Request Shown) (A : Argument lam Key Data Request)

/-- Step 6 for several requests. -/
structure Batching where
  (Shared Own : Type)
  /-- The shared part, and a part for each place. No proof means that the provider declines. -/
  prove : A.ProverKey → A.State → List Request → OracleAlgorithm lam (Option (Shared × (ℕ → Own)) × A.State)
  /-- What a client gives to step 7. -/
  proof : Shared → Own → A.Proof
  /-- The place that a part names. -/
  place : Own → ℕ

variable {A} (B : Batching A)
/-- **The seven steps with a batch as the request.** What leaves the provider for the corrupted side is the shared part and the parts of the marked clients. -/
def Batching.argument : Argument lam Key Data (BatchOf Request) :=
  { A with
    Proof := B.Shared × List B.Own
    prove := fun pk st batch => (B.prove pk st batch.requests).bind fun out => .pure (out.1.map fun made => (made.1, batch.marked.map (made.2 ·.2)), out.2)
    verify := fun vk cm batch π => eachMarked (fun request own => A.verify vk cm request (B.proof π.1 own)) batch.marked π.2 }
/-- Links stay. On a link each client runs step 7 on the link. -/
def Batching.links (L : Links A Group) : Links B.argument Group :=
  { L with verifyOn := fun vk cm link batch π => eachMarked (fun request own => L.verifyOn vk cm link request (B.proof π.1 own)) batch.marked π.2 }
/-- **One client**: step 6 of the notion, as a batch of one. -/
def Batching.alone : Argument lam Key Data Request :=
  { A with prove := fun pk st request => (B.prove pk st [request]).bind fun out => .pure (out.1.map fun made => B.proof made.1 (made.2 0), out.2) }

/-- **The relation.** Each marked request holds. So soundness speaks of any client, and a wrong request of another client harms neither completeness nor zero knowledge.
The key has room for the list of requests; and what the scheme declares (par's shown isn't read) as shown is a value of that list, such as number and lengths. Neither reads the marks. -/
def Relation.inBatches (room : Key → List Request → Prop) (shown : Key → (∀ part, Data part) → List Request → Told) : Relation Key Data (BatchOf Request) Told where
  holds key data batch := ∀ member ∈ batch.marked, R.holds key data member.1
  takes key batch := room key batch.requests
  shown key data batch := shown key data batch.requests

/-- **The simulator reads of what is asked only what is seen.** For batches: the marked requests with their places. -/
def Simulator.ReadsOnly {X Seen : Type} {A : Argument lam Key Data X} (S : Simulator A Told) (seen : X → Seen) : Prop :=
  ∀ st key x x' told, seen x = seen x' → S.prove st (key, x) told = S.prove st (key, x') told

/-- **The commitment to each request.** The shared part commits to all requests, one at each place, and a client's part opens its own. It binds: no two requests of unlike content pass at one place of one shared part. This says as much as the named place and content do.
It hides by zero knowledge, as the shared part is in the view and the simulator reads no unmarked request. -/
def Batching.OneAtEachPlace (E : Extractor A) {Content : Type} (content : Request → Content) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  CheatsAtMost A E (fun keys cm (x : Key × B.Shared × (Request × B.Own) × Request × B.Own) =>
      (A.verify (keys.2 x.1).2 cm x.2.2.1.1 (B.proof x.2.1 x.2.2.1.2)).bind fun a => (A.verify (keys.2 x.1).2 cm x.2.2.2.1 (B.proof x.2.1 x.2.2.2.2)).bind fun b => .pure (a && b))
    (fun _ x => B.place x.2.2.1.2 = B.place x.2.2.2.2 ∧ content x.2.2.1.1 ≠ content x.2.2.2.1) ε

/-- The same on a link, which the cheater names with its proofs. -/
def Batching.OneAtEachPlaceOn (L : Links A Group) (E : Extractor A) {Content : Type} (content : Request → Content) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  CheatsAtMost A E (fun keys cm (x : L.Link × Key × B.Shared × (Request × B.Own) × Request × B.Own) => let y := x.2
      (L.verifyOn (keys.2 y.1).2 cm x.1 y.2.2.1.1 (B.proof y.2.1 y.2.2.1.2)).bind fun a => (L.verifyOn (keys.2 y.1).2 cm x.1 y.2.2.2.1 (B.proof y.2.1 y.2.2.2.2)).bind fun b => .pure (a && b))
    (fun _ x => B.place x.2.2.2.1.2 = B.place x.2.2.2.2.2 ∧ content x.2.2.2.1.1 ≠ content x.2.2.2.2.1) ε

/-! ## Steps 1 and 2 -/

/-- What the scheme declares of batches (par's shown isn't read). -/
structure Claims.OnBatches (C : Claims) where
  (Told Content : C.PublicParameters → Type)
  room : ∀ pp, C.Key pp → List (C.Request pp) → Prop
  shown : ∀ pp, C.Key pp → (∀ part, C.Data pp part) → List (C.Request pp) → Told pp
  /-- What the commitment to a request fixes. -/
  content : ∀ pp, C.Request pp → Content pp
variable {C : Claims}
abbrev Claims.OnBatches.claims (D : C.OnBatches) : Claims :=
  { C with Request := fun pp => BatchOf (C.Request pp), Shown := D.Told, relation := fun pp => (C.relation pp).inBatches (D.room pp) (D.shown pp) }
/-- A scheme with links and batches, its extractor and the simulators of batches. -/
structure WithBatches (lam : ℕ) (D : C.OnBatches) where
  derive : C.Spec → C.Par → C.PublicParameters
  argument : ∀ pp, Argument lam (C.Key pp) (C.Data pp) (C.Request pp)
  batching : ∀ pp, Batching (argument pp)
  Group : C.PublicParameters → Type
  group : ∀ pp, C.Key pp → Group pp
  links : ∀ pp, Links (argument pp) (Group pp)
  /-- N, counted in proofs, and the most links for each group, and the proofs and links in all. -/
  (requests most : ∀ pp, Group pp → ℕ)
  turns : C.PublicParameters → ℕ
  extractor : ∀ pp, Extractor (argument pp)
  simulator : ∀ pp, Simulator (batching pp).argument (D.Told pp)
  linkedSimulator : ∀ pp, Simulator (((batching pp).links (links pp)).argument (group pp)) (Option (D.Told pp))
variable {D : C.OnBatches} (X : WithBatches lam D)
def WithBatches.named : Named lam D.claims := { X with argument := fun pp => (X.batching pp).argument, links := fun pp => (X.batching pp).links (X.links pp) }
/-- **For all inputs** the four properties hold for batches, without links and with them; the simulators read marked requests alone; and the commitments to requests bind. -/
def WithBatches.IsSecure (Admits : C.Spec → C.Par → Prop) (α : ℝ≥0∞) (β ε : ℕ → ℕ → ℝ≥0∞) (ζ : ℕ → ℝ≥0∞) : Prop :=
  X.named.IsSecure Admits α β ε ζ ∧ ∀ spec par, let pp := X.derive spec par
    ((X.simulator pp).ReadsOnly BatchOf.marked ∧ (X.linkedSimulator pp).ReadsOnly (Option.map BatchOf.marked)) ∧
      (X.batching pp).OneAtEachPlace (X.extractor pp) (D.content pp) β ∧ (X.batching pp).OneAtEachPlaceOn (X.links pp) (X.extractor pp) (D.content pp) β
end CommitAndProve.Architecture
