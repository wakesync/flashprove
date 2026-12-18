-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootRunSecure.lean: all four properties for the provider of KL/KeyedRootRun under a pinned root, and its verifier at a key. After KL/KeyedGRootSound, KeyedGRootTies and KeyedGRunKitsAny. -/
import KL.KeyedRootRunTree
import KL.KeyedGRootTop
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Counted CommitAndProve.Preprocessing
open CommitAndProve (OracleAlgorithm prob)
namespace Kits.Root.ByKit
variable {K : Kits} {R : K.Root} {Y : K.Outers} {compare : Twinned Y} {P : R.Providers Y.Made} {Key : Type} {key : Key → Y.seals.Place × ℕ} {index : DeterministicOracleAlgorithm (Key → Paths.Indexed Y.Tag)}
theorem openingOnce (opened : ∀ x, Opens (P.at x)) (w s) : CommitAndProve.Pr (openExp (once compare P key index) w s) (fun _ => {some false}) ≤ 0 := by
  refine le_trans (le_of_eq (MeasureTheory.lintegral_congr fun f => congrArg (prob · _) ?_)) (Root.Proof.opening (key := Y.seals.names key) (provider := P.behind Y.make) (fun w s r h => opened r.1 w s r.2 h) w s)
  rw [Once.Proof.open_run (keys := Argument.Keys.withGroups (A := (ahead compare P key index).argument) (fun name => (key name).1.1) _) (by simp only [LinkingByKey.argument, CommitAndProve.run_bind, Served.steady, PMF.pure_bind]; rfl),
    Once.Proof.open_run (keys := Argument.Keys.withCommitKeys (A := argument (P.behind Y.make) (Y.seals.names key)) (((), ()), fun name => (Y.seals.names key name, Y.seals.names key name))) rfl]
  simp only [Argument.opens, LinkingByKey.argument, Linking.argument, CommitKeys.argument, sealedBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, Indexed.Proof.run_reading]; rfl
variable {rows safeguards inner count}
/-- Binding and soundness are those of the argument whose links renew all kits. -/
theorem fromAll {Q : Relation Key R.Rows K.Safeguards (Option Request) (Option Unit)} {β ε S} : let W := namedPinned compare P key index rows safeguards inner count; let X := pinnedByKit compare P key index rows safeguards S; let kitOf name := (key name).1.1
    Binding W.linking.argument (W.linking.extractor W.extractor) β → Soundness Q W.linking.argument (W.linking.extractor W.extractor) ε →
    Binding (X.linking.argument kitOf) (X.linking.extractor kitOf X.extractor) β ∧ Soundness Q (X.linking.argument kitOf) (X.linking.extractor kitOf X.extractor) ε := fun a b =>
  open CommitAndProve.Preprocessing.Proof in
  ⟨⟨(ByKey.cheats_iff ..).2 (cheats_of_linked _ a.1 :), (ByKey.cheats_iff ..).2 (cheats_of_linked _ a.2 :), (ByKey.cheats_iff ..).2 (cheats_of_linked _ a.3 :), (ByKey.cheats_iff ..).2 (cheats_of_linked _ a.4 :)⟩, pinnedSound b⟩
theorem atKeys (hash : Hash) {S} : let kitOf name := (key name).1.1; let A := (pinnedByKit compare P key index rows safeguards S).linking.argument kitOf; let h := endRule.on hash; let once kit := (Y.outer kit).make.evaluate h
    ∃ keys, A.index.run hash = .pure (some keys) ∧ ∀ name, let kit := (key name).1.1; let mode := (key name).1.2; let made := index.evaluate h name
    (Y.outer kit).Honest h (once kit) → Check.at h ((Y.outer kit).inner.take (mode, made.tag) made.sealed) = some () → ∀ (root masters : List Commitment) (part : KitFiles) (file : Bytes) (link : Option Keyed.Proof.Sound.Link) request proof,
    (A.acceptsAll keys root masters (name, (Outers.Own.only kit part, Outers.Own.only kit { part with file }), some request, .inr (link.map (·, ()), (part, file), proof))).run hash =
      (decides (checkUnderSeals compare (key name) ((made.tag, (Y.outer kit).pack mode made.sealed (once kit)), (once kit false).tag, (once kit false).sealed) root masters (part, file) link request proof)).run hash := by
  intro kitOf A h once
  let O := pins compare P key index; let keys := O.keys ((ahead compare P key index).keys (Root.Proof.keys Y.seals _ key index endRule (index.evaluate h)) (commitKeys Y once))
  have made : (ahead compare P key index).index.evaluate h = commitKeys Y once := (through_evaluate_bind ..).trans (congrArg (commitKeys Y) Outers.Proof.make_eq)
  refine ⟨Argument.Keys.withGroups (A := O.argument) kitOf keys, (Pins.ByKey.runs (Served.steady hash)).keyed.trans (by rw [made]; rfl), fun name a b root masters part file link request proof => ?_⟩
  have k := (Steps.atKeys (compare := compare) (P := P) (key := key) (index := index) hash (index.evaluate h) once name a b root masters part file (link.map fun l => (fun _ => l.1, fun _ => l.2)) request proof).2
  rw [show Keyed.Top.linkAt (key name).1.1 (link.map fun l => (fun _ => l.1, fun _ => l.2)) = link by cases link <;> rfl] at k
  refine .trans (congrArg (OracleAlgorithm.run hash) ?_) k
  cases link <;> rfl
end Kits.Root.ByKit
namespace Tree
open KL.Klv KL.Final
variable {T : Tree} {Key : Type} (key : Key → (Beside.seals T.beside).Place × ℕ)
variable (T) in
/-- That of the tree, but a key takes each request that has room at any of its places. -/
def seatedRelation : Relation Key T.Model (Beside.Safeguards T.beside) Request Unit := ⟨(T.relation key).holds, (Beside.seatedRelation T.beside key).takes, fun _ _ _ _ => ()⟩
open Beside Keyed.Proof Keyed.Proof.OneGame in
theorem pinnedAny [Lifetime] (P : T.rooted.Providers T.ring.Made) (all : Sets.AllFormedOnce T.beside.sets) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32) (one : Sets.OneFrame T.beside.sets) (kept : Sets.Kept T.beside.sets) (twins : T.under.Kept)
    (shaped : T.under.TwinsFormed) (digests : 2 * (T.last + 1) + T.guards ≤ 35) (common : T.beside.Common) (inner count) : let ε a b := UnderRoot.Pinned.rootError (a + b)
    let W := Kits.Root.namedPinned (R := T.rooted) (Y := outers T.beside) T.under.twinOnce P key (index T.beside (roomOf key)) T.extractor (someSafeguards T.beside) inner count
    Binding W.linking.argument (W.linking.extractor W.extractor) ε ∧ Soundness (T.relation key).withLinks W.linking.argument (W.linking.extractor W.extractor) ε := by
  have masters : T.guards ≤ 16 := by have := Proof.masters (T := T); omega
  let I := Once.both (index T.beside (roomOf key)) (outers T.beside).make
  have short := Proof.shortOnce rooms all (roomOf key); have plain := (Beside.Proof.indexingOnce rooms all (roomOf key)).1.2
  have double q : indexedError q ≤ 2 * indexedError q := le_mul_of_one_le_left' one_le_two
  have small q : _ ≤ 2 * indexedError q := ((Keyed.Beside.Proof.collide (J := T.beside) (k := 1) masters (q := q) (n := 2 ^ 54 + q + 2 ^ 48) (m := q + 2 ^ 55) (by omega)).trans_eq (by rw [Nat.cast_one, one_mul, indexedError])).trans (double q)
  have opened : (tagged T.beside).Opened (T.beside.sets · |>.extractor) (T.beside.sets · |>.safeguardExtractor) (I.underRule endRule) (2 * indexedError ·) := by
    rw [plain]; exact (opened short).imp (·.more small) (·.more small)
  have root : T.rooted.Opened T.extractor (I.underRule endRule) (2 * indexedError ·) := by
    rw [plain]
    refine ((rootGame Proof.taken short).worse (fun x => (x.1.1, x.2)) fun h c log x => And.imp_right (mt fun m => Option.bind_eq_some_iff.2 ⟨_, m, dif_pos x.1.2⟩)).more fun q => le_trans (add_le_add ?_ le_rfl) (small q)
    unfold collisionErrorAt; gcongr; omega
  have bound := Kits.Root.boundOnce (Y := outers T.beside) (P := P) (key := key) (taggedJoins one) (onceHonest all.2.1) (Proof.ownGameOnce rooms all kept _)
    (Proof.twinGameOnce rooms all one twins shaped kept _) (Proof.bothOnce digests) opened root
  have game := onDigests rooms all one twins shaped kept digests (roomOf key)
  rw [← plain] at game
  have honest := onceHonest all.2.1
  have le a b : 2 * indexedError (a + b) ≤ UnderRoot.Pinned.rootError (a + b) := le_add_right (by generalize a + b = q; unfold indexedError collisionError; gcongr <;> omega)
  have m := Kits.Root.pinnedMembers (R := T.rooted) (Y := outers T.beside) (P := P) (key := key) (inner := inner) (count := count) (joinsAlone common).safeguard honest game
  have o := Kits.Root.pinnedOpened (R := T.rooted) (Y := outers T.beside) (safeguards' := someSafeguards T.beside) (inner := inner) (count := count) T.keeps bound
  exact ⟨⟨m.1, m.2, fun a b St c p x y => (o.1 a b St c p x y).trans (le a b), fun a b St c p x y => (o.2 (someSafeguards_ofAll (J := T.beside)) a b St c p x y).trans (le a b)⟩,
    Kits.Root.pinnedSound (R := T.rooted) (Y := outers T.beside) (joinsAlone common).safeguard honest game (fun _ => rfl) (Proof.rightAt key) fun h name => (index_honest (formedOnce all).2 (roomOf key) h name (key name).1.2.2).taken⟩
variable [Lifetime] {seating : Seating (Beside.kits T.beside).Place} (run : T.Run seating) {standIn : T.ring.circle.Secrets}
attribute [local irreducible] blake2b in
theorem Run.atKey (formed : T.beside.FormedOnce) : let A := (run.pinned key standIn).linking.argument fun name => (key name).1.1; let h := endRule.on blake2b; let once kit := (T.sets kit).outer.make.evaluate h
    ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ name, let kit := (key name).1.1; let setup := (T.sets kit).setup (key name).1.2.1; let made := (setup.sealing.make (Final.Proof.facts setup).2.1.some).evaluate h
      ∀ (root masters : List Commitment) (part : Kits.Root.KitFiles) (file : Bytes) (link : Option Keyed.Proof.Sound.Link) request proof, let only := Kits.Outers.Own.only (K := Beside.tagged T.beside) (α := Kits.Root.KitFiles) kit
      (A.acceptsAll keys root masters (name, (only part, only { part with file }), some request, .inr (link.map (·, ()), (part, file), proof))).run blake2b =
        (decides (Kits.Root.checkUnderSeals (Y := Beside.outers T.beside) T.under.twinOnce (key name) ((made.tag, (T.sets kit).outer.pack (key name).1.2 made.sealed (once kit)), stampsOf (once kit) false) root masters (part, file) link request proof)).run blake2b := by
  unfold Run.pinned; intro A h once
  let Y := Beside.outers T.beside; let I := Beside.index T.beside (Beside.roomOf key)
  obtain ⟨keys, ran, k⟩ := Kits.Root.ByKit.atKeys (compare := T.under.twinOnce) (Y := Y) (R := T.rooted) (P := run.providers) (key := key) (index := I) (rows := T.extractor) (safeguards := Beside.someSafeguards T.beside) blake2b
  refine ⟨keys, ran, fun name => ?_⟩
  intro kit setup made root masters part file link request proof only
  replace k := k name (Beside.onceHonest formed h kit).1 (Beside.index_honest (fun i => (formed i).1) (Beside.roomOf key) h name (key name).1.2.2).taken root masters part file link request proof
  rw [← show I.evaluate h name = made from Beside.at_index ..]
  exact k
variable (all : Sets.AllFormedOnce T.beside.sets) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32) (room : T.ring.HasRoom) (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn) {links N : Fin (T.last + 1) → ℕ} {turns : ℕ}
  (within : ∀ kit, links kit ≤ (T.site kit).budget.links ∧ N kit ≤ (T.site kit).budget.batches) (some : ∀ kit, 1 ≤ N kit) (few : turns ≤ Lifetime.turns) {ζ} (le' : T.ring.error + Lifetime.square / 2 ^ 182 ≤ ζ)
include all rooms within few
omit [Lifetime] all rooms within few in
theorem Run.same (name tag) : let names := (Beside.seals T.beside).names key; let R := run.fitting fun name => (Beside.untagged T.beside (names name).1, (names name).2)
    R.holds (name, tag) = (run.fitting key).holds name ∧ R.takes (name, tag) = (run.fitting key).takes name := ⟨rfl, rfl⟩
include some in
theorem Run.serves : Completeness (run.fitting key).withLinks ((run.pinned key standIn).linking.argument fun name => (key name).1.1) (byGroup (fun name => (key name).1.1) turns fun kit => renewing (links kit) (N kit) turns) 0 :=
  have formed := ringFormed all; have F : T.beside.Formed := fun kit => (formed.1 kit).1
  Kits.Root.ByKit.pinnedComplete (R := T.rooted) (Y := Beside.outers T.beside) T.keeps (Kits.Root.ByKit.completeOnce (R := T.rooted) (Y := Beside.outers T.beside) (key := key) (P := run.providers) (run.same key) (fun _ => rfl) (Beside.onceHonest formed.1)
    ⟨(Beside.index_counted F (Beside.roomOf key) rooms).1, Beside.held_few formed.1⟩ (fun h name => Beside.index_honest F (Beside.roomOf key) h name (key name).1.2.2)
    (Kits.Root.ByKit.openingOnce fun x w s r h => opensAt (run.rule r.1) x w s r.2 h) fun made => run.servesHeld formed within few _ made some)
include room quiet stands le'
set_option maxHeartbeats 800000 in
theorem Run.hides : let X := run.pinned key standIn; let kitOf name := (key name).1.1
    ZeroKnowledge (run.fitting key).withLinks (X.linking.argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns) (X.simulator.linked kitOf) fun queries => if queries ≤ 2 ^ 64 then ζ else 1 := by
  let J := T.beside; have formed := ringFormed all
  have f : J.Formed := Final.Ring.Once.formed' formed; have once : J.FormedOnce := formed.1; have kits := Beside.fewKits rooms
  have all := Kits.Root.ByKit.pinnedHidden (rows := T.extractor) (safeguards := Beside.someSafeguards J) (Kits.Root.ByKit.hiddenOnce (R := T.rooted) (Y := Beside.outers J) (compare := T.under.twinOnce) (P := run.providers) (key := key)
    (run.same key) (Beside.index_counted f (Beside.roomOf key) rooms) (Beside.make_few once kits) (fun kit made own => let A := (J.sets kit).setup 0; let c := Final.Proof.checked A.accepted
      Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := (J.sets kit).fronts 0) made c.1.passes c.2.1 ((once kit).2 0).1.2.1 own) (run.hidesTagged formed within few _ room quiet stands))
  refine fun w s t V Z fair bound => (all w s t V Z fair bound).imp_left fun near => ?_
  dsimp only; split; swap; · exact iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))
  have := Lifetime.least; have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * (3 * 2 ^ 48) := Nat.mul_le_mul few (by norm_num)
  have : ((Beside.tagged J).last + 1) * 2 ^ 48 ≤ 32 * 2 ^ 48 := Nat.mul_le_mul_right _ kits
  exact near.trans (le_of_eq_of_le (congrArg (· + _ + _) (if_pos (by unfold Ring.onceMost; omega))) (Ring.onceError_le.trans le'))
include some
/-- All four properties, for requests with room in a total room. -/
theorem Run.secure (one : Sets.OneFrame T.beside.sets) (kept : Sets.Kept T.beside.sets) (twins : T.under.Kept) (shaped : T.under.TwinsFormed) (digests : 2 * (T.last + 1) + T.guards ≤ 35) (common : T.beside.Common) : let ε a b := UnderRoot.Pinned.rootError (a + b)
    (run.pinned key standIn).Secure (T.seatedRelation key) (fun name => (key name).1.1) N links turns 0 ε ε fun queries => if queries ≤ 2 ^ 64 then ζ else 1 := by
  have old := pinnedAny key run.providers all rooms one kept twins shaped digests common (Ring.onceInner standIn) 0
  obtain ⟨a, b⟩ := Kits.Root.ByKit.fromAll (R := T.rooted) (Y := Beside.outers T.beside) old.1 old.2
  have sub name w s x (v : (T.seatedRelation key).holds name w s x) (t : (T.seatedRelation key).takes name x) : (run.fitting key).holds name w s x ∧ (run.fitting key).takes name x :=
    ⟨⟨v _ ((run.rule 0).paired w), List.forall_mem_singleton.2 (run.kits.deals_ofRoom _ s _ _ t)⟩, trivial⟩
  exact .of_linked ⟨(run.serves key all rooms within some few).inside sub, a, b, (run.hides key all rooms room quiet stands within few le').inside sub⟩
end Tree
end KL.Keyed
