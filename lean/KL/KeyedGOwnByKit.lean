-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGOwnByKit.lean: links by kit over the steps of KL/KeyedGOwnSteps. Commitments are digests, each kit has its own N and links, and a link renews and is checked at one kit. Inputs, planner, rules, relation and the indexer's check are those of KL/KeyedGKits. Definitions. -/
import KL.KeyedGOwnScheme
import KL.KeyedGKits
noncomputable section
namespace KL.Keyed.Kits.Outers.Own
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve.Preprocessing (LinkingByKey NamedByKey)
variable {K : Kits} (Y : K.Outers) (provider : Y.Made → K.Provider) {Key : Type} (key : Key → Y.seals.Place × ℕ) (index : DeterministicOracleAlgorithm (Key → Paths.Indexed Y.Tag))
/-- The links of KL/KeyedGKitsSteps, over the argument below. -/
abbrev linksBelow := (Y.ahead provider key index).byKey (Y.seals.byKit (Y.serving provider) key index endRule) Y.checkLinkAt
/-- **Links.** The provider renews one kit. Its link is checked at the model's digest and that of the kit's master. -/
def byKit : LinkingByKey (argument Y provider key index) K.Kit where
  Link := Bytes × Bytes
  LinkProof := Bytes × Bytes
  renew ck kit earlier st := ((linksBelow Y provider key index).renew ck kit earlier st.2).bind fun out => .pure (out.1, out.2.1, st.1, out.2.2)
  verifyLink ck kit c c' link proof := decides (Once.checkLinks (K.part kit) ((ck.1.2 kit).1, (ck.2.2 kit).1) (modelDigest c, []) (masterDigest c' (K.guardOf kit), []) link proof)
  verifyOn vk c c' link request proof := decides (checkAt vk c c' (some link) request proof)
/-- **The simulator** is the one below, and lays its files out as Own.simulator does. -/
def simulatorByKit (S : (linksBelow Y provider key index).Simulator Unit) : (byKit Y provider key index).Simulator Unit where
  State := (Files K × Files K) × S.State
  start := S.start.map (Option.map fun ((below, (c, π), c', π'), st) => let files := (joined c π, joined c' π')
    ((keys Y provider key index below, ([(c 0).1], (some <| files.1 ·)), .ofFn fun master => (c' (K.keeper master)).1, (some <| files.2 ·)), files, st))
  answer := fun (files, st) input => (S.answer st input).map fun out => (out.1, files, out.2)
  prove := fun (files, st) x shown => (S.prove st x shown).map fun out => let kit := (key x.1).1.1; (((files.1 kit, files.2 kit), out.1), files, out.2)
  renew := fun kit (files, st) => (S.renew kit st).map fun out => (out.1, files, out.2)
/-- Argument and extractor of Own.named, with links by kit. -/
def namedByKit (model : Commitment → QueryLog → Option K.Model) (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards) (S : (linksBelow Y provider key index).Simulator Unit) :
    NamedByKey 256 Key K.Model K.Safeguards Request Unit K.Kit := ⟨argument Y provider key index, byKit Y provider key index, extractor Y provider key index model safeguards, simulatorByKit Y provider key index S⟩
end KL.Keyed.Kits.Outers.Own
namespace KL.Keyed.Own.ByKit
open KL.Klv KL.Main KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (NamedByKey Scheme)
open OwnCounts (Par Planner PublicParameters claims)
open Quick.Run (L)
variable [Lifetime] {copies : ℕ}
def keyed {pp : PublicParameters} (passes : pp.Passes copies) (rule : Beside.Rule passes.beside) : NamedByKey 256 pp.Key pp.Model pp.Safeguards Request Unit pp.Kit := let J := passes.beside
  Kits.Outers.Own.namedByKit (Beside.outers J) rule.onceProvider pp.key (Beside.index J (Beside.roomOf pp.key)) (Sets.extractor J.sets) (Beside.someSafeguards J) (passes.keyed rule).simulator
def named (rule : OwnCounts.Rule copies) (pp : PublicParameters) : NamedByKey 256 pp.Key pp.Model pp.Safeguards Request Unit pp.Kit := .ifPasses (pp.Passes copies) fun passes => keyed passes (rule pp passes)
omit [Lifetime] in
/-- As Own.RightOnDigests, at these kits. -/
def RightOnDigests (J : Final.Beside) (c : Commitment × (Fin J.guards → Commitment)) (log : QueryLog) (kit : Fin (J.last + 1)) (room : (J.sets kit).Room) (client : Client) (answer : Entry.Said) : Prop :=
  let rooms := J.sets kit; let files := rooms.setup room
  ∃ weights ∈ Sets.extractor J.sets c.1 log, ∃ safeguard ∈ rooms.safeguardExtractor (c.2 (J.guardOf kit)) log, let w := Final.Rooms.Weights.at (weights.1 kit) room
    files.ValidOutput w client.1 client.2.1 ∧ ∀ bits ∈ answer.2.bind (·.lookup (number (((L client.2.2).drop 1).take 4))), files.IsVerdict w (Final.Rooms.Safeguard.at safeguard room) client.1 client.2.1 bits
omit [Lifetime] in
/-- **klr beside's yes** with links=, one number a kit, without frames=any, on each kit's lines as it sorts them; own is safeguards=own. -/
def besideSaysYes (own : Bool) (kits : List (List Klp.Rooms.Line)) (links : List ℕ) : Bool := let heads := kits.filterMap (·.head?)
  kits.all (fun k => Klp.Rooms.alike k && Klp.Rooms.fit k) && Klp.Rooms.beside (heads.zip links) && (own || Klp.Rooms.common heads) && Klp.Rooms.indexedAlike heads
end KL.Keyed.Own.ByKit
