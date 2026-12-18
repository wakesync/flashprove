-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedTop.lean: the single theorem with keys: a preprocessing commit-and-prove argument with zero knowledge and links, for one setup and for rooms. Here keys are names; KL/FinalTop, whose statements are cited by number, has the form with an indexer that commits to the index.
The notion is KL/KeyedNotion, the steps are KL/KeyedSystem, and the schemes are KL/KeyedSetup and KL/KeyedRooms. Errors are over a random hash function; the planner's files and the provider's secrets and rule are fixed before it. Limits:
- The inputs are the spec (model, constraints and the files that they name) and the parameters' text with N and the most links. The spec is read as it is written. The planner gives files for the setup or each room, which the check ties to these texts at one of the parameters' keys (KL/DslTie).
Of the parameters batching, what is shown, eight cards, security 128 and that key's sizes are tied, and no room is asked for the other keys. Spec, tensors and request fix membership, score and bits for well-formed requests at listed scores, without judges (KL.Final.theSpecsRelation). The frames name the digests of the blocks (KL.Final.framesNameTheDigests); for the commit key see KL/Derive.
- A key is a name: places, a class and, with rooms, a room. The indexer hashes nothing, and every check reads the public files in full.
- The indexer's check is a proposition, not a program. The checkers' yeses give it (notEmpty); no run on real files is in Lean. It asks that the prover's plans pass, so soundness here needs that, and 1 to 3 don't.
- A yes means its key's class, which the prover picks: 20 claims nothing of the reply, 41 only a small gap at its last token. A cheater also picks seed and temperature, and the largest seed marks a piece of a longer text, which changes what a verdict means.
- A cheater names both digests and the heads of both one-time files first, and gets one proof. Programs pin digests alone; for them soundness is 1. The error is about 2^-119.4 plus q/2^128 after q hash queries, with proofs of work credited.
- The secrets are vectors in the formats of the planner's files. Each model is a member of the spec. The converse is KL.Final.everyMemberIsCommitted: behind klq's yes (a set: klr's), up to equal runs; for shared commitments and roots models alone (KL/FinalMemberJoined). Without weights, completeness and privacy are empty.
- The prover is a definition, to which no program is tied. Its rule meets the plans' rules at all pairs of secrets; in rooms, where a rule's batch tables miss them, it takes others. Completeness is perfect under the rule that ends a search for work.
- Proofs from first rooms, whose programs may refuse, are sound. The honest provider isn't asked for them, so completeness and privacy don't cover them, nor a provider that tries them first.
- A proof holds one request and spends a batch of the count. It shows key, request and link. The files with their fitted settings, plans and counts are public, and a planner may know the model.
- Only right requests that the key takes are asked, in one unbroken run: N a copy (at most the plans' number), up to 2^15 links, and any number of turns from 2^22 to 2^30 (KL/Lifetime). The asker keeps the count; nothing here counts or refuses.
- Privacy holds up to 2^64 queries, for commitments that serve these keys alone. Without links 6 has the smaller error. With bits one verifier sees text and verdict.
- No program is tied to this form; KL.Final.Top.underSeals_eq_program ties the form with seals, on well-formed requests. No program is tied to the lone check of a link, or of a request on kept heads; for a commit proof see KL/FinalOnceCommit. With shared slots no program names places that take every request.
Not covered: requests given by their slot; batches as served (other clients, fillers, a drawn slot, places that the prover deals), so privacy between clients; refusals, scoring, restored states, coins from keys;
kits (these are in KL/KeyedTopKits); keys added later; a change of safeguard; judges; files picked after the hash function; a short verifier key. -/
import KL.KeyedRooms
noncomputable section
namespace KL.Keyed.Top
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Argument)
open OneSetup (Spec Par Pinned)
open Quick.Run (L)
open scoped ENNReal Classical
/-- The texts are read as these inputs, at one of the parameters' keys. They fix all but the key. -/
def ReadAs (spec : Spec) (par : Par) (inputs : Dsl.Inputs) : Prop := inputs.Prepared spec par.text ∧ inputs.key ∈ (inputs.parameters.field "keys").items
/-- The files are tied to the inputs, and each model is a member that runs as the spec says. A request with a valid reply fits the key. -/
def OverTheSpec (setup : Setup) (text : String) (inputs : Dsl.Inputs) : Prop := inputs.Ties setup.schedules setup.layout text ∧ ∀ weights : setup.Weights, setup.RunsAs weights inputs ∧
    ∀ prompt output, setup.ValidOutput weights prompt output → let asked := Ends.request prompt output; 0 < asked.length ∧ asked.length ≤ inputs.rule.maximumLength
/-- The files are cut where the heads end: in both commitments, and in the link if there is one. -/
def CutAtHeads (files : PublicFiles) (model safeguard : Sealed × Bytes) (link : Option ((Bytes × Bytes) × Bytes × Bytes)) : Prop :=
  let Cut (head head' : Bytes) := head.length = headLength files.protocols.model ∧ head'.length = headLength files.safeguardPart
  Cut model.1.2 safeguard.1.2 ∧ ∀ l ∈ link, Cut l.1.1 l.1.2
/-- The executable's one-time files, and both links or none, each cut where its head ends. -/
def cutAtHeads (files : PublicFiles) (commitment safeguardCommitment : Commitment) (shared : Shared) (links : Option (ByteArray × ByteArray)) :
    (Sealed × Bytes) × (Sealed × Bytes) × Option ((Bytes × Bytes) × Bytes × Bytes) := let n := headLength files.protocols.model; let n' := headLength files.safeguardPart
  (cut n (commitment, L shared.weights), cut n' (safeguardCommitment, L shared.guardWeights), links.map fun l => (((L l.1).take n, (L l.2).take n'), (L l.1).drop n, (L l.2).drop n'))
/-- Its other files, as the proof of a request without bits. -/
def proofOfFiles (shared : Shared) (client : ByteArray) : Keyed.Proof := ⟨L shared.names, L shared.guardNames, L shared.batch, L client, []⟩

namespace Proof
open Keyed.Proof.Sound
theorem overTheSpec (setup : Setup) {pinned : Pinned} {spec par} (states : pinned.States setup spec par) :
    ∃ inputs ∈ pinned.inputs spec par, ReadAs spec par inputs ∧ OverTheSpec setup pinned.statement inputs := by
  obtain ⟨x, yes⟩ := Option.isSome_iff_exists.1 states.tied
  obtain ⟨tie, a⟩ := tiedKey_ties setup states.read yes
  exact ⟨x, yes, ⟨a, tie.whole.2⟩, tie, fun w => ⟨Final.overTheSpec setup states.read x tie w, fun _ _ => Final.Proof.fitsKey setup states.read tie⟩⟩
section
variable {Mode Weights Safeguard Key : Type} {modes : Modes Mode Weights Safeguard ℕ} {part : Committed modes.Name Safeguard} {Fits : Mode → List Token → List Token → Prop}
  {provider : Keyed.Provider Mode Weights Safeguard modes.model.Randomness part.Randomness} {key : Key → Mode × ℕ}
theorem reads {Mode : Type} {mode : Mode} {found : Option (List (ℕ × ℕ))} {slot bits : ℕ} :
    (found.bind (·.lookup slot)).map (mode, ·) = some (mode, bits) ↔ ∃ verdicts, found = some verdicts ∧ verdicts.lookup slot = some bits := by
  simp [Option.bind_eq_some_iff]
end
end Proof

/-! ## One setup -/

section
open OneSetup
variable [Lifetime]
variable {pp : PublicParameters} (passes : pp.Passes)
/-- **The relation in the terms of the spec.** A request is right if its reply is valid at the key's class and its bits are the verdict; a key takes it if its places have room for it alone.
Scores and bits are those of a member of the spec, but for judges' bits and a flag that names one; a score within the spec's gives a valid reply only at listed scores. The form of requests and secrets is the files'. -/
theorem overTheSpec : (∃ inputs ∈ pp.inputs pp.spec pp.par, ReadAs pp.spec pp.par inputs ∧ OverTheSpec passes.setup pp.statement inputs) ∧ ∀ (places : pp.files.Places) (scoreClass : Fin 42) (request : Request), let prompt := scoreClass.1 :: request.words
    (pp.relation.takes (places, scoreClass) request ↔ pp.files.Admitted places [⟨0, prompt, request.reply⟩]) ∧ ∀ weights safeguard, pp.relation.holds (places, scoreClass) weights safeguard request ↔
      pp.files.ValidOutput weights prompt request.reply ∧ ∀ bits ∈ request.bits, pp.files.IsVerdict weights safeguard prompt request.reply bits :=
  ⟨Proof.overTheSpec passes.setup passes.toStates, fun _ _ _ => ⟨.rfl, fun _ _ => .rfl⟩⟩
end

/-! ## Rooms: several lengths on one pair of commitments -/

section
open Keyed.Rooms
variable [Lifetime]
variable {pp : PublicParameters} (passes : pp.Passes)
/-- **The relation of each room in the terms of the one spec**, as for one setup and with its limits. The one vector is read as the room's weights, and the rooms' inputs differ in their keys alone.
Rooms.roomsAgree also ties them: one function, and like verdicts where pieces are marked. -/
theorem overTheSpec_forRooms : let own := passes.rooms.setup
    (∃ inputs : pp.Room → Dsl.Inputs, (∀ room, inputs room ∈ (pp.pinned room).inputs pp.spec pp.par ∧ ReadAs pp.spec pp.par (inputs room) ∧ OverTheSpec (own room) (pp.pinned room).statement (inputs room)) ∧
      ∀ room, (inputs room).read = (inputs 0).read) ∧
    ∀ room (places : (own room).Places) (scoreClass : Fin 42) (request : Request), let prompt := scoreClass.1 :: request.words
      (pp.relation.takes (⟨room, places⟩, scoreClass) request ↔ ¬pp.first room ∧ (own room).Admitted places [⟨0, prompt, request.reply⟩]) ∧
      ∀ (weights : passes.rooms.Weights) (safeguard : passes.rooms.Safeguard), pp.relation.holds (⟨room, places⟩, scoreClass) weights safeguard request ↔
        (own room).ValidOutput (weights.at room) prompt request.reply ∧ ∀ bits ∈ request.bits, (own room).IsVerdict (weights.at room) (safeguard.at room) prompt request.reply bits := by
  choose inputs k using fun room => Proof.overTheSpec (passes.rooms.setup room) (passes.stated room)
  exact ⟨⟨inputs, k, fun room => ((k room).2.1.1.one (k 0).2.1.1).1.2⟩, fun _ _ _ _ => ⟨.rfl, fun _ _ =>
    ⟨fun ⟨⟨_, valid⟩, right⟩ => ⟨valid, fun bits asked => (right bits asked).2⟩, fun ⟨valid, right⟩ => ⟨⟨passes.toAreRooms, valid⟩, fun bits asked => ⟨passes.toAreRooms, right bits asked⟩⟩⟩⟩⟩
end
end KL.Keyed.Top
