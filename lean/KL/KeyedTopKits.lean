-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedTopKits.lean: the single theorem with keys for several kits on one commitment to the weights, for a verifier that computes the index.
The steps are KL/KeyedKitsSystem, the scheme is KL/KeyedKits. The terms and limits of KL/KeyedTop hold, but for the count of turns. Further limits:
- The inputs name a spec and a text of parameters for each kit. The prover picks the key, and with it kit, function, spec and safeguards, so it may take the laxest; a yes speaks of its key's room alone.
Nothing relates the kits' specs. Each kit has its own instance of its spec, and only the tensors of the weights are stated equal. Of a shared safeguard only the vector is stated equal.
Under one frame only short and long bf16 differ as functions (Sets.same_or), and a commitment fixes the function only beside the spec, which tells the two apart.
- A commitment is a digest and a head for each kit. All kits share the model's digest, and kits on one master of a safeguard share its digest; which kits do is public. Step 5 checks the one-time files of all kits, and a link renews all kits.
- No program checks the other kits' files or that the digests agree. A verifier of one kit gets nothing from this soundness, and relies on 1 for kits.
- Requests and links in all are at most Lifetime.turns divided by the number of kits, and the errors are those of Lifetime.turns. N counts the requests of all kits; it is at most the smallest kit's number and 2^15. All kits have the same links.
So the theorem covers one kit's share of what the service serves on the same copies, at the error of all copies. Nothing passes unless the bound on copies is at least kits × (links + 1), which is at most 2^16.
- The check asks that weights exist, that each kit's format takes the weights of all (OneFrame), that no two kept files collide under BLAKE2b (Kept), and the form for shared safeguards (Common). No program checks these as such, and no run shows kits of two functions, or given numbers, passing.
- A rule fills the further rows of a shared safeguard alike in all kits, at every string; no program checks this. Binding and soundness have the error of one kit, for up to 16 masters of safeguards.
- The provider proves where it is asked and has no end tokens. Not covered: providers that try first rooms (Routines.TryFirst), kits that begin later or renew alone. -/
import KL.KeyedKits
import KL.KeyedTop
noncomputable section
namespace KL.Keyed.Top
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open OneSetup (Pinned)
open SeveralKits
open scoped ENNReal Classical
/-- A kit's part of a commitment with its proof, and of a link. -/
def atKit {Kit : Type} (kit : Kit) (made : (Kit → Sealed) × (Kit → Bytes)) : Sealed × Bytes := (made.1 kit, made.2 kit)
def linkAt {Kit : Type} (kit : Kit) (link : Option ((Kit → Bytes × Bytes) × (Kit → Bytes × Bytes))) : Option ((Bytes × Bytes) × Bytes × Bytes) := link.map fun l => (l.1 kit, l.2 kit)
variable [Lifetime] {copies : ℕ}
open Klp.Rooms in
/-- **Not empty.** Rules exist. Behind klv's keep of each room with the tie, klr's yeses on each kit and klr beside, the check passes within the printed numbers. Further premises: no statement fixes a part, the kept files don't collide,
and there are up to 16 masters, each a kit's own or with equal frames, klr's line on safeguards and no collision among its bytes (Masters). Room 0 of each kit isn't first.
In each room that isn't first some places take every well-formed request; each class has a right request with bits, and class 0 a wrong well-formed one without. -/
theorem notEmpty_forKits : Nonempty (SeveralKits.Rule copies) ∧ ∀ {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Final.Rooms (kinds kit)) (pinned : ∀ kit, (sets kit).Room → Pinned) (spec : Fin (last + 1) → Dsl.Files) (parameters : Fin (last + 1) → String),
    (∀ kit i, let own := pinned kit i; ((sets kit).setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement (spec kit) (parameters kit)).isSome) →
    ∀ {plans : ∀ kit, (sets kit).Room → Option Scrolls} {first : ∀ kit, (sets kit).Room → Bool} {lines : ∀ kit, (sets kit).Room → Line}, (∀ kit i, let files := (sets kit).files i; let own := pinned kit i
      room files.certificates files.oneTimeNames files.batchNames (plans kit i) (first kit i) (some own.statement) own.tokens own.pin own.texts = some (lines kit i)) →
    (∀ kit, Klp.Rooms.alike (List.ofFn (lines kit)) ∧ Klp.Rooms.fit (List.ofFn (lines kit))) → ∀ {links : ℕ}, beside (List.ofFn fun kit => (lines kit 0, links)) →
    (∀ kit branch, ((sets kit).setup 0).Unfixed branch) → Sets.Kept sets → ∀ masters : Final.Beside.Masters sets (lines · 0), masters.count ≤ 16 →
    ∃ checked : ∀ kit, (sets kit).Room → Scrolls, (∀ kit i, (plans kit i).map Klp.Rooms.wide = some (checked kit i)) ∧ (∀ kit, 2 ^ 13 ≤ (lines kit 0).serves ∧ 1 ≤ (lines kit 0).links) ∧
      ∀ requests turns, 1 ≤ requests → (∀ kit, requests ≤ min (lines kit 0).serves (2 ^ 15)) → requests ≤ turns → turns * (last + 1) ≤ Lifetime.turns →
        let pp : PublicParameters := ⟨⟨last, masters.count, fun kit => let rooms := sets kit; ⟨rooms.last, kinds kit, pinned kit, rooms.files, rooms.further, checked kit, first kit⟩, masters.of, masters.keeper⟩,
          List.ofFn spec, List.ofFn parameters, requests, links, turns⟩
        pp.Passes ((last + 1) * (links + 1)) ∧ (Nonempty pp.Safeguards ∧ ∀ kit, ¬first kit 0) ∧ ∀ kit i, ∃ places,
          (¬first kit i → ∀ (scoreClass : Fin 42) (request : Request), ((pp.kit kit).room i).WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request) ∧ ∀ weights safeguards,
          (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.relation.holds (⟨kit, i, places⟩, scoreClass) weights safeguards request ∧ (¬first kit i → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request)) ∧
          ∃ request : Request, request.bits = none ∧ ((pp.kit kit).room i).WellFormed (0 :: request.words) request.reply ∧ ¬pp.relation.holds (⟨kit, i, places⟩, 0) weights safeguards request :=
  ⟨rulesExist, @checkers_givePasses _⟩
variable {pp : PublicParameters} (passes : pp.Passes copies)
/-- **The relation in the terms of each kit's spec.** At a key it is that of the kit's rooms, of which overTheSpec_forRooms holds under the kit's two texts. All rooms of all kits read the same tensors. -/
theorem overTheSpec_forKits (kit : pp.Kit) : (pp.spec[kit.1]? = some (pp.kit kit).spec ∧ pp.par.texts[kit.1]? = some (pp.kit kit).par.text) ∧ type_of% (overTheSpec_forRooms (passes.each kit)) ∧
    (∀ mode scoreClass request, (pp.relation.takes (⟨kit, mode⟩, scoreClass) request ↔ (pp.kit kit).relation.takes (mode, scoreClass) request) ∧
      ∀ weights safeguards, pp.relation.holds (⟨kit, mode⟩, scoreClass) weights safeguards request ↔ (pp.kit kit).relation.holds (mode, scoreClass) (weights.1 kit) (safeguards.1 kit) request) ∧
    ∀ (weights : pp.Model) room other room', let sets := passes.beside.sets
      (Final.Rooms.Weights.at (rooms := sets kit) (weights.1 kit) room).tensors = (Final.Rooms.Weights.at (rooms := sets other) (weights.1 other) room').tensors :=
  have at' {α : Type} {d : α} {l : List α} (e : l.length = pp.last + 1) : l[kit.1]? = some (l.getD kit d) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (kit.2.trans_eq e.symm)]; rfl
  ⟨⟨at' passes.count.1, at' passes.count.2⟩, overTheSpec_forRooms (passes.each kit), holds_atKit kit, fun weights room => ((Sets.kitsShare passes.oneFrame kit).2 weights room).1⟩
end KL.Keyed.Top
