-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootTop.lean: the single theorem for kits under one root, for the verifier under keys. The steps are KL/KeyedRootSystem and KeyedRootGrove, the check is KL/KeyedRootPlanned, the scheme is KL/KeyedRoot.
The limits at the heads of KL/KeyedTop and KeyedTopKits hold, but for those on the model's digest and the errors. Further limits:
- The model is the rows of the root, not a kit's vector of weights: the root fixes the tensors that it lists, and it must list all. A request is right if it is right at all weights with these tensors; where the check passes, all such weights give the same answer (holds_atWeights).
A model is rows that the twins' pairs tie to some vector that all kits take; other rows aren't models. An opening of the model opens the root's digest alone. Binding is on all rows, also on places that no kit reads.
The planner picks the root's texts, and no input names them. A root of rows alone names no function. A root that names one fixes it for all kits, but for the ending that parts short and long bf16 (rootFixesTheClaims); the key's room names the function that a yes speaks of.
- The model's commitment is the root's digest and head, and a digest and head for each kit, all named at once. A verifier that pins the root's digest alone gets nothing from this soundness.
So this game says nothing for clients who pin the root and get a kit's digest later, also with one kit. Of linked sites it covers a lone one with a secret root, or sites begun together.
A root made earlier, published, or made by another party isn't covered, and no kit joins later. Which kits share a master of the weights is public, and step 5 doesn't test it.
- Step 5 checks each kit's one-time file and twin. The root's one-time file is checked inside each twin, and its head isn't tested apart. Links renew the kits, never the root or a twin.
The safeguards have no root and no bond; those places in their commitment and proof aren't read. Twins stand on room 0 and the first copy, with the zero request. Step 5 neither shows nor checks further twins, and privacy doesn't cover showing them.
- No program checks all kits at once, or that all twins read one root file. A verifier of one kit and its twin gets nothing from this soundness, and relies on 1 under a root.
- All kits hold the same vector in the same format, code and frame (OneFrame), also on masters of their own; the root ties no two formats. The check asks one root, and twins that pair the same places.
It asks that klv and klo read rooms and twins from texts, and that under BLAKE2b no two of the rooms' files collide, nor the twins', the root's layouts or the readings of the weights.
There are up to 16 kits, 32 rooms and 32 twins, and twice the kits and the masters of safeguards are at most 36 together (12 kits with safeguards of their own). Twins use places of a copy, so N is at most the lower count of a group with twins.
- All four properties speak of the indexer's seals; there is no form under other seals.
- Binding and soundness have twice indexedError, whatever the number of kits: about 2^-118.4, plus q / 2^127 and the collisions. The privacy error is that of the ring under keys, with the term for slots that stay shut: 2^-126.2 at 215 copies and 2^22 turns.
- A rule picks weights for the rows, one vector for all kits, and tables of the twins that follow the rows alone. No run shows given files passing the whole check. -/
import KL.KeyedRoot
import KL.KeyedRootChecked
import KL.KeyedRootTies
noncomputable section
namespace KL.Keyed.UnderRoot
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open Keyed.Top (atKit cutAtHeads proofOfFiles overTheSpec_forRooms)
open Keyed.Kits.Root (ofKits)
open OneSetup (Pinned)
open Quick.Run (L)
open scoped ENNReal Classical
variable [Lifetime] {copies : ℕ}
open Klp.Rooms in
/-- **Not empty, if a group passes.** Rules exist. Behind the yeses on a group (klr, klo seat, klo plans, both of klo group), klv's keep of each room with the tie and its seal, the check passes if all kits have one budget.
Further premises: each kit has a twin, all on one root that lists all tensors; the weights have one frame; klo read each twin from texts (Kept); the named files don't collide; and the counts of the head hold. Models and safeguards exist, and room 0 of each kit isn't first.
In each room that isn't first some places take every well-formed request; each class has a right request with bits, and class 0 a wrong well-formed one without. -/
theorem notEmpty_underRoot : Nonempty (Rule copies) ∧ ∀ {G : Group} (yes : G.Checked), yes.rooted.Level → G.Apart → ∀ (guards : Guards G) (root : Fin G.twins.roots) (twinOf : Fin (G.last + 1) → Fin G.twins.count),
    (∀ kit, G.twins.memberOf (twinOf kit) = kit) ∧ (∀ e, G.twins.rootOf e = root) → (∀ kit, ListsAll ((G.sets kit).setup 0) (G.twins.root (twinOf kit))) →
    (let bytes kit := (G.twins.root (twinOf kit)).bytes ((G.sets kit).setup 0).schedules ((G.sets kit).setup 0).layout; ∀ kit, Bridge.hexDigest (bytes kit) = Bridge.hexDigest (bytes 0) → bytes kit = bytes 0) →
    (∀ kit, ((G.sets kit).files 0).schedules.model.frame = ((G.sets 0).files 0).schedules.model.frame) →
    (Sets.Kept G.sets ∧ ∀ under : Sets.UnderRoot G.sets, (∀ kit, under.room kit = 0 ∧ under.root kit = G.twins.root (twinOf kit)) → under.Kept) → (∀ kit room, ∃ build, ((G.sets kit).setup room).SealedAs build) →
    ∑ kit, ((G.sets kit).last + 1) ≤ 32 ∧ 2 * (G.last + 1) + guards.count ≤ 36 → ∀ (pinned : ∀ kit, (G.sets kit).Room → Pinned) (spec : Fin (G.last + 1) → Dsl.Files) (parameters : Fin (G.last + 1) → String),
    (∀ kit i, let own := pinned kit i; let files := (G.sets kit).files i; (((G.sets kit).setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement (spec kit) (parameters kit)).isSome) ∧
      room files.certificates files.oneTimeNames files.batchNames (some (G.plans kit i)) (G.first kit i) (some own.statement) own.tokens own.pin own.texts = some (yes.lines kit i)) →
    ∀ {requests links turns : ℕ}, (∀ kit, G.budget kit = ⟨links, requests⟩) → 1 ≤ requests ∧ requests ≤ turns ∧ turns * (G.last + 1) ≤ Lifetime.turns →
    let pp := ofGroup G guards root twinOf pinned spec parameters requests links turns
    pp.Passes ((G.last + 1) * (links + 1)) ∧ ((Nonempty pp.Model ∧ Nonempty pp.kits.Safeguards) ∧ ∀ kit, ¬G.first kit 0) ∧ ∀ kit i, ∃ places,
      (¬G.first kit i → ∀ (scoreClass : Fin 42) (request : Request), ((pp.kits.kit kit).room i).WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request) ∧ ∀ rows safeguards,
      (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.relation.holds (⟨kit, i, places⟩, scoreClass) rows safeguards request ∧ (¬G.first kit i → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request)) ∧
      ∃ request : Request, request.bits = none ∧ ((pp.kits.kit kit).room i).WellFormed (0 :: request.words) request.reply ∧ ¬pp.relation.holds (⟨kit, i, places⟩, 0) rows safeguards request := by
  refine ⟨rulesExist, fun yes level apart guards root twinOf twins all noCollision frame kept sealed few pinned spec parameters read _ _ _ budget counts => ?_⟩; intro pp
  obtain ⟨passes, ⟨some, total⟩, each⟩ := checkers_givePasses yes level apart guards root twinOf twins all noCollision frame kept sealed few pinned spec parameters read budget counts
  have both := rowsAndWeights passes.toAreTwins
  refine ⟨passes, ⟨⟨passes.weights.elim fun w => ⟨(both.2 w).choose⟩, some⟩, total⟩, fun kit i => (each kit i).imp fun places k => ⟨k.1, fun rows s => ?_⟩⟩
  obtain ⟨w, of⟩ := both.1 rows; have same := holds_atWeights passes.toAreTwins of
  obtain ⟨right, request, a, b, wrong⟩ := k.2 w s
  exact ⟨fun c => (right c).imp fun _ y => ⟨y.1, (same ..).2 y.2.1, y.2.2⟩, request, a, b, mt (same ..).1 wrong⟩
end KL.Keyed.UnderRoot
