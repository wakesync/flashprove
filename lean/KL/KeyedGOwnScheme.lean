-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGOwnScheme.lean: the scheme for kits whose commitments are digests, and the game on digests at public parameters. Inputs, planner, rules, relation and the indexer's check are those of KL/KeyedOnceKitsSealed. Definitions. -/
import KL.KeyedGOwnSteps
import KL.KeyedOnceKitsSealed
import KL.FinalKeysCheck
noncomputable section
namespace KL.Keyed.Beside
open KL.Klv KL.Final FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open scoped Classical
variable (J : Final.Beside)
/-- If some kit finds its safeguard: safeguards of all kits that agree with all that is found. On a master where no kit finds one they are any. -/
def someSafeguards (digest : Fin J.guards → Commitment) (log : QueryLog) : Option (Safeguards J) := let found kit := (J.sets kit).safeguardExtractor (digest (J.guardOf kit)) log
  if all : ∃ safeguards : Safeguards J, (∃ kit, (found kit).isSome) ∧ ∀ kit, ∀ own ∈ found kit, safeguards.1 kit = own then some all.choose else none
/-- **What a cheater wins**, at the digests of the model and of the masters, with the files of one kit. All kits read the weights of one extractor; the safeguard is the kit's reading of its master's digest. -/
def WrongOnDigests (h : Hash) (c : Commitment × (Fin J.guards → Commitment)) (log : QueryLog) (x : Σ kit, (outers J).Brought kit) : Prop :=
  (outers J).WrongAt (onceTakes J) (fun kit c log => (Sets.extractor J.sets c log).map (·.1 kit)) (J.sets · |>.safeguardExtractor) (fun kit places => fun w => ((J.sets kit).setup places.1).ValidOutput (Rooms.Weights.at w places.1))
    (fun kit places => fun w s => ((J.sets kit).setup places.1).IsVerdict (Rooms.Weights.at w places.1) (Rooms.Safeguard.at s places.1)) h x.1 (c.1, c.2 (J.guardOf x.1)) log x.2
/-- Weights and coins that give the model's digest under some kit's commitment scheme, and aren't that kit's reading of the extracted weights. -/
def OpensOtherModel (h : Hash) (c : Commitment × (Fin J.guards → Commitment)) (log : QueryLog) (x : Σ kit, (J.sets kit).Weights × ((J.sets kit).setup 0).protocols.model.Randomness) : Prop :=
  let M := ((J.sets x.1).setup 0).protocols; (M.model.commit M.randomString x.2.1 x.2.2).evaluate h = c.1 ∧ (Sets.extractor J.sets c.1 log).map (·.1 x.1) ≠ some x.2.1
/-- The same for one kit's safeguard, at the digest of its master. -/
def OpensOtherSafeguard (h : Hash) (c : Commitment × (Fin J.guards → Commitment)) (log : QueryLog) (x : Σ kit, (J.sets kit).Safeguard × ((J.sets kit).setup 0).safeguardPart.Randomness) : Prop :=
  let first := (J.sets x.1).setup 0; (first.safeguardPart.commit first.protocols.randomString x.2.1 x.2.2).evaluate h = c.2 (J.guardOf x.1) ∧ (J.sets x.1).safeguardExtractor (c.2 (J.guardOf x.1)) log ≠ some x.2.1
variable [Lifetime] {J} {Key : Type} (key : Key → (seals J).Place × ℕ) (rule : Rule J) (standIn : J.StandIn)
def own : Named 256 Key J.Weights (Safeguards J) Request Unit :=
  Kits.Outers.Own.named (outers J) rule.onceProvider key (index J (roomOf key)) (Sets.extractor J.sets) (someSafeguards J) (once key rule standIn).simulator
end KL.Keyed.Beside
namespace KL.Keyed.Own
open KL.Klv KL.Final KL.Hash FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Named Scheme)
open SeveralKits (Par Planner PublicParameters claims)
open Quick.Run (L)
variable [Lifetime] {copies : ℕ}
def keyed {pp : PublicParameters} (passes : pp.Passes copies) (rule : Beside.Rule passes.beside) : Named 256 pp.Key pp.Model pp.Safeguards Request Unit := Beside.own pp.key rule passes.standIn
def named (rule : SeveralKits.Rule copies) (pp : PublicParameters) : Named 256 pp.Key pp.Model pp.Safeguards Request Unit := .ifPasses (Once.Kits.Passes copies pp) fun passes => keyed passes.toPasses (rule pp passes.toPasses)
open KL.Main in
/-- The request is right in this room for what is extracted from the digests, and so are the bits that the program prints for the client's slot. -/
def RightOnDigests {pp : PublicParameters} (passes : Once.Kits.Passes copies pp) (c : Commitment × (Fin pp.guards → Commitment)) (log : QueryLog) (kit : pp.Kit) (room : (pp.kit kit).Room) (client : Client) (answer : Entry.Said) : Prop :=
  let rooms := passes.beside.sets kit; let files := rooms.setup room
  ∃ weights ∈ Sets.extractor passes.beside.sets c.1 log, ∃ safeguard ∈ rooms.safeguardExtractor (c.2 (pp.guardOf kit)) log, let w := Final.Rooms.Weights.at (weights.1 kit) room
    files.ValidOutput w client.1 client.2.1 ∧ ∀ bits ∈ answer.2.bind (·.lookup (number (((L client.2.2).drop 1).take 4))), files.IsVerdict w (Final.Rooms.Safeguard.at safeguard room) client.1 client.2.1 bits

/-! ## What the programs are given for a room -/

omit [Lifetime] in
structure Given extends OneSetup.Pinned where
  certificates : Run.Proofs
  (oneTimeNames batchNames : List Bridge.Named)
  plans : Option Scrolls
  first : Bool
  /-- klv's build, the files that keep and seal write, the seals, and klr's line. -/
  build : String
  (kept sealed out : ByteArray)
  line : Klp.Rooms.Line
omit [Lifetime] in
/-- klv keep with a spec, klv seal and klr room say yes. -/
structure Given.Yes (room : Given) (spec : Dsl.Files) (parameters : String) : Prop where
  tied : (Dsl.tiedKey room.pin room.texts room.statement spec parameters).isSome
  keeps : Entry.keep room.pin room.texts room.certificates room.oneTimeNames room.batchNames (some room.statement) room.tokens room.build = some room.kept
  seals : Entry.sealingAll room.build (blake false room.kept) room.kept room.sealed = some room.out
  lined : Klp.Rooms.room room.certificates room.oneTimeNames room.batchNames room.plans room.first (some room.statement) room.tokens room.pin room.texts = some room.line
omit [Lifetime] in
/-- All that these programs name by a BLAKE2b digest and compare: files, tapes, layouts, indexes and their data, and the two shared parts in klr's line. -/
def Given.hashed (room : Given) (setup : Setup) : List Bytes := let T := setup.schedules; let F := setup.further.map (·.1)
  Bridge.Tie.digested room.texts T setup.layout ++ setup.onceDigested ++ [L (Klp.Rooms.write (Klp.Rooms.ground T setup.layout F)), L (Klp.Rooms.write (Klp.Rooms.second T setup.layout F))]
omit [Lifetime] in
/-- **klr beside's yes**, without frames=any, on each kit's lines as it sorts them, with one number of links; own is safeguards=own. -/
def besideSaysYes (own : Bool) (kits : List (List Klp.Rooms.Line)) (links : ℕ) : Bool := let heads := kits.filterMap (·.head?)
  kits.all (fun k => Klp.Rooms.alike k && Klp.Rooms.fit k) && Klp.Rooms.beside (heads.map (·, links)) && (own || Klp.Rooms.common heads) && Klp.Rooms.indexedAlike heads
end KL.Keyed.Own
