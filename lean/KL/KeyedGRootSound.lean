-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRootSound.lean: binding and soundness of the steps of KL/KeyedGRootSystem, from the game on digests; and all four properties. After KL/KeyedGOwnSound. -/
import KL.KeyedGRootGame
import KL.KeyedGRootSteps
import KL.KeyedGRootServes
import KL.KeyedGOwnSecure
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve (OracleAlgorithm prob)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof Keyed.Proof.Sound
local notation "Det" => DeterministicOracleAlgorithm
namespace Kits.Root
open Outers.Own (modelDigest masterDigest eachGiven modelOf safeguardOf checkModelAt checkSafeguardAt)
open Outers.Own.Proof (eachGiven_iff lone)
variable {K : Kits} {R : K.Root} {Y : K.Outers} {compare : Twinned Y} {P : R.Providers Y.Made} {Key : Type} {key : Key → Y.seals.Place × ℕ} {index : Det (Key → Paths.Indexed Y.Tag)} {h : Hash}
  {takes rows e' Valid IsVerdict} {safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards} {inner count} {ε : ℕ → ℝ≥0∞}
  (joins : ∀ kit d log, ∀ g ∈ e' kit (d (K.guardOf kit)) log, ∃ s ∈ safeguards d log, K.safeguard s kit = g) (honest : Y.Honest takes)
  (game : OnDigests ((Once.both index Y.make).underRule endRule) (fun h (c : K.Told) log (x : Σ kit, Tie Y × Y.Brought kit) => R.WrongAt compare takes rows e' Valid IsVerdict h x.1 (K.under c x.1) log x.2.1 x.2.2) ε)
namespace Pinned
theorem index_eq : (pins compare P key index).linking.argument.index = (Indexed.reading endRule (Once.both index Y.make)).bind fun made => .pure (some ((pins compare P key index).relays.keys (Proof.keysOnce compare P key index made))) := by
  rw [Pins.index_eq, Proof.indexOnce_eq]; exact CommitAndProve.Preprocessing.Proof.bind_assoc ..
/-- A given file of the model with its twin, or of a safeguard. -/
def someFile (made : Y.Made) (guard : Bool) (files : K.Kit → Option KitFiles) : Σ kit, Tie Y × Y.Brought kit := let kit : K.Kit := Classical.epsilon fun kit => (files kit).isSome
  let x := (files kit).getD ⟨default, [], [], [], (CodeToy.Argument.noFiles, none, none), []⟩
  ⟨kit, (x.digest, x.bond, (made kit false).tag, (made kit false).sealed), .inl (made kit, guard, x.file)⟩
/-- A request with its files. -/
def someRequest (named : Y.seals.Place × ℕ) (seals : (Y.Tag × Bytes) × Y.Tag × Bytes) (masters : List Commitment) (x : KitFiles × Bytes) (link : Option Link) (r : Request) (proof : Keyed.Proof) : Σ kit, Tie Y × Y.Brought kit := let kit := named.1.1
  ⟨kit, (x.1.digest, x.1.bond, seals.2), .inr (named.2 :: r.words, r.reply, ((named.1.2, seals.1.1), seals.1.2, whole (modelOf kit [x.1.digest] x.1.file) (safeguardOf kit masters x.2) proof, linkFiles link), proof.evidence)⟩
include honest in
theorem noRows {c c' files log} : let made := Y.make.evaluate h; let x := someFile made false files
    Check.at h (eachGiven files fun kit => checkPart compare kit ((Y.outer kit).keys (made kit)).1 ((made kit false).tag, (made kit false).sealed) c) = some () → rows (modelDigest c) log = none →
      R.WrongAt compare takes rows e' Valid IsVerdict h x.1 (K.under (modelDigest c, masterDigest c') x.1) log x.2.1 x.2.2 := by
  intro made x yes no
  obtain ⟨a, b⟩ := eachGiven_iff.1 yes
  obtain ⟨file, m⟩ := Option.isSome_iff_exists.1 (Classical.epsilon_spec a)
  obtain ⟨u, v⟩ := Steps.part_iff.1 (b _ _ m)
  refine ⟨by dsimp only [x, someFile]; rw [m]; exact u, ⟨by dsimp only [made]; rw [Outers.Proof.make_eq]; exact (honest ..).2, by dsimp only [x, someFile]; rw [m]; exact (lone (c := [file.digest])).1 v⟩, no⟩
include joins honest in
theorem noSafeguards {c c' files log} : let made := Y.make.evaluate h; let x := someFile made true files
    Check.at h (eachGiven files fun kit x => checkSafeguardAt kit ((Y.outer kit).keys (made kit)).2 c' x.file) = some () → safeguards (masterDigest c') log = none →
      R.WrongAt compare takes rows e' Valid IsVerdict h x.1 (K.under (modelDigest c, masterDigest c') x.1) log x.2.1 x.2.2 := by
  intro made x yes no
  obtain ⟨a, b⟩ := eachGiven_iff.1 yes
  obtain ⟨file, m⟩ := Option.isSome_iff_exists.1 (Classical.epsilon_spec a)
  refine ⟨⟨by dsimp only [made]; rw [Outers.Proof.make_eq]; exact (honest ..).2, by rw [m]; exact lone.2 (b _ _ m)⟩, Option.eq_none_iff_forall_ne_some.2 fun w u => ?_⟩
  obtain ⟨_, v, -⟩ := joins _ (masterDigest c') _ w u; cases no.symm.trans v
variable (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) {Rel : Relation Key R.Rows K.Safeguards Request Unit}
  (right : ∀ name r s (x : Request), let kit := (key name).1.1; let prompt := (key name).2 :: x.words
    Valid kit (key name).1.2 r prompt x.reply → (∀ bits ∈ x.bits, IsVerdict kit (key name).1.2 r (K.safeguard s kit) prompt x.reply bits) → Rel.holds name r s x)
include joins has right
theorem wrongRequest {name seals c c' x link r proof log} (yes : Check.at h (checkUnderSeals compare (key name) seals c c' x link r proof) = some ()) (wrong : ¬∃ w ∈ rows (modelDigest c) log, ∃ s ∈ safeguards (masterDigest c') log, Rel.holds name w s r) :
    let y := someRequest (key name) seals c' x link r proof; R.WrongAt compare takes rows e' Valid IsVerdict h y.1 (K.under (modelDigest c, masterDigest c') y.1) log y.2.1 y.2.2 := by
  obtain ⟨tied, -, -, client, bits⟩ := (Steps.underSeals_iff has).1 yes
  refine ⟨tied, ⟨rfl, isSome_unit.1 client⟩, fun ⟨w, u, g, v, x, y⟩ => ?_⟩
  obtain ⟨s, z, rfl⟩ := joins _ (masterDigest c') _ g v
  exact wrong ⟨w, u, s, z, right _ _ _ _ x fun b m => y b (bits b m)⟩
end Pinned
open Pinned
local notation "N" => namedPinned compare P key index rows safeguards inner count
include joins honest game
theorem pinnedMembers : let A := (N).linking.argument; let E := (N).linking.extractor (N).extractor
    CheatsAtMost A E (fun keys cm _ (π : A.CommitProof) => A.verifyModel keys.1.1 cm π) (fun found _ _ => found = none) (fun a b => ε (a + b)) ∧
    CheatsAtMost A E (fun keys _ cm' (π : A.CommitProof) => A.verifySafeguards keys.1.2 cm' π) (fun _ found _ => found = none) fun a b => ε (a + b) := by
  constructor <;> refine Indexed.Proof.cheats_of index_eq (fun hash _ _ _ _ => run_decides ..) fun a b St committer prover few few' => ?_
  · refine le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono _ ?_) (game a b _ _ _ committer (fun c => prover c.2.2) few (fun _ => few' _) (fun c => (modelDigest c.1, masterDigest c.2.1))
      fun c x => someFile c.1.2.2.1.2 false x).2
    rintro ⟨⟨⟨cm, cm', made, st⟩, log⟩, x⟩ ⟨m, yes, no⟩
    obtain rfl : made = _ := m.trans (Once.Proof.both_eq ..)
    exact Pinned.noRows (e' := e') (Valid := Valid) (IsVerdict := IsVerdict) honest (isSome_unit.1 yes) no
  · refine le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono _ ?_) (game a b _ _ _ committer (fun c => prover c.2.2) few (fun _ => few' _) (fun c => (modelDigest c.1, masterDigest c.2.1))
      fun c x => someFile c.1.2.2.1.2 true x).2
    rintro ⟨⟨⟨cm, cm', made, st⟩, log⟩, x⟩ ⟨m, yes, no⟩
    obtain rfl : made = _ := m.trans (Once.Proof.both_eq ..)
    exact Pinned.noSafeguards (R := R) (compare := compare) (rows := rows) (Valid := Valid) (IsVerdict := IsVerdict) joins honest (isSome_unit.1 yes) no
variable (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) {Rel : Relation Key R.Rows K.Safeguards Request Unit}
  (right : ∀ name r s (x : Request), let kit := (key name).1.1; let prompt := (key name).2 :: x.words
    Valid kit (key name).1.2 r prompt x.reply → (∀ bits ∈ x.bits, IsVerdict kit (key name).1.2 r (K.safeguard s kit) prompt x.reply bits) → Rel.holds name r s x)
include has right
omit honest in
/-- **Step 7 alone, under any seals.** -/
theorem pinnedUnderSeals : CheatsAtMost (N).argument (N).extractor
    (fun _ root masters (x : ((Y.Tag × Bytes) × Y.Tag × Bytes) × Key × (KitFiles × Bytes) × Option Link × Request × Keyed.Proof) => decides (checkUnderSeals compare (key x.2.1) x.1 root masters x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2))
    (fun rows safeguards x => ¬∃ r ∈ rows, ∃ s ∈ safeguards, Rel.holds x.2.1 r s x.2.2.2.2.1) fun a b => ε (a + b) := by
  refine CommitAndProve.Preprocessing.Proof.cheats_of_linked (L := (N).linking) (judge := fun _ root masters (x : ((Y.Tag × Bytes) × Y.Tag × Bytes) × Key × (KitFiles × Bytes) × Option Link × Request × Keyed.Proof) =>
    decides (checkUnderSeals compare (key x.2.1) x.1 root masters x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)) ?_
  refine Indexed.Proof.cheats_of index_eq (fun hash _ _ _ _ => run_decides ..) fun a b St committer prover few few' => ?_
  refine le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono _ ?_) (game a b _ _ _ committer (fun c => prover c.2.2) few (fun _ => few' _) (fun c => (modelDigest c.1, masterDigest c.2.1))
    fun c x => someRequest (key x.2.1) x.1 c.1.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2).2
  rintro ⟨⟨⟨cm, cm', made, st⟩, log⟩, x⟩ ⟨-, yes, no⟩
  exact wrongRequest (takes := takes) joins has right (isSome_unit.1 yes) no
attribute [local irreducible] Pins.lastStep in
theorem pinnedSound (taken : ∀ hash name, let made := index.evaluate hash name; Check.at hash ((Y.outer (key name).1.1).inner.take ((key name).1.2, made.tag) made.sealed) = some ()) :
    Soundness Rel.withLinks (N).linking.argument ((N).linking.extractor (N).extractor) fun a b => ε (a + b) := by
  refine Indexed.Proof.cheats_of index_eq (fun hash _ _ _ _ => run_acceptsAll hash (run_decides ..) (run_decides ..) (Pins.run_verify ..)) fun a b St committer prover few few' => ?_
  let sent (c : (List Commitment × List Commitment × ((Key → Paths.Indexed Y.Tag) × Y.Made) × St) × QueryLog)
      (x : Key × ((K.Kit → Option KitFiles) × (K.Kit → Option KitFiles)) × Option Request × ((Kits.Proof.Links K × Unit) ⊕ (Option (Kits.Proof.Links K × Unit) × (KitFiles × Bytes) × Keyed.Proof))) : Σ kit, Tie Y × Y.Brought kit :=
    let made := c.1.2.2.1; let kit := (key x.1).1.1; let own := made.1 x.1
    let lone := if rows (modelDigest c.1.1) c.2 = none then someFile made.2 false x.2.1.1 else someFile made.2 true x.2.1.2
    x.2.2.1.elim lone fun r => x.2.2.2.elim (fun _ => lone) fun y =>
      someRequest (key x.1) ((own.tag, (Y.outer kit).pack (key x.1).1.2 own.sealed (made.2 kit)), (made.2 kit false).tag, (made.2 kit false).sealed) c.1.2.1 y.2.1 (Top.linkAt kit (y.1.map (·.1))) r y.2.2
  refine le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono _ ?_) (game a b _ _ _ committer (fun c => prover c.2.2) few (fun _ => few' _) (fun c => (modelDigest c.1, masterDigest c.2.1)) sent).2
  rintro ⟨⟨⟨cm, cm', made, st⟩, log⟩, name, ⟨π, π'⟩, request, proof⟩ ⟨m, yes, wrong⟩
  simp only [Bool.and_eq_true, isSome_unit] at yes
  obtain rfl : made = _ := m.trans (Once.Proof.both_eq ..)
  change ¬∃ w ∈ rows (modelDigest cm) log, ∃ s ∈ safeguards (masterDigest cm') log, ∀ r ∈ request, Rel.holds name w s r at wrong
  generalize HashRule.on endRule hash = h at yes ⊢
  let Lost (x : Σ kit, Tie Y × Y.Brought kit) := R.WrongAt compare takes rows e' Valid IsVerdict h x.1 (K.under (modelDigest cm, masterDigest cm') x.1) log x.2.1 x.2.2
  obtain _ | r := request
  · change Lost (ite ..)
    split; · exact Pinned.noRows (e' := e') (Valid := Valid) (IsVerdict := IsVerdict) honest yes.1.1 ‹_›
    obtain ⟨w, u⟩ := Option.ne_none_iff_exists'.1 ‹_›
    exact Pinned.noSafeguards (R := R) (compare := compare) (rows := rows) (Valid := Valid) (IsVerdict := IsVerdict) joins honest yes.1.2 (Option.eq_none_iff_forall_ne_some.2 fun s v => wrong ⟨w, u, s, v, nofun⟩)
  obtain _ | ⟨link, files, proof⟩ := proof; · unfold Pins.lastStep at yes; cases yes.2
  let kit := (key name).1.1; let made := Y.make.evaluate h
  have ok : (Y.outer kit).Honest h (made kit) := by dsimp only [made]; rw [Outers.Proof.make_eq]; exact (honest ..).1
  have last := yes.2; unfold Pins.lastStep at last
  refine wrongRequest (takes := takes) joins has right ((Steps.own_iff_underSeals (vk := (⟨(key name, (index.evaluate h name).tag, (index.evaluate h name).sealed), (Y.outer kit).keys (made kit)⟩, (made kit false).tag, (made kit false).sealed))
    (taken h name) (ok.own (_, _) _ (taken h name))).1 ?_) fun ⟨w, u, s, v, k⟩ => wrong ⟨w, u, s, v, by rintro _ ⟨⟩; exact k⟩
  cases link <;> exact isSome_unit.1 last
end Kits.Root
namespace Tree
open KL.Final KL.Klv Beside
variable {T : Tree} [Lifetime] {Key : Type} (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32) (formed : Sets.AllFormedOnce T.beside.sets) (common : T.beside.Common)
  (key : Key → (seals T.beside).Place × ℕ) (rule : T.Rule) (standIn : T.ring.circle.Secrets) {ε : ℕ → ℝ≥0∞} (game : OnDigests (Once.both (index T.beside (roomOf key)) (outers T.beside).make) T.WrongOnDigests ε)
omit [Lifetime] in
theorem Proof.rightAt (name r) (s : Beside.Safeguards T.beside) (x : Request) : let kit := (key name).1.1; let prompt := (key name).2 :: x.words; let S := (T.beside.sets kit).setup (key name).1.2.1
    (∀ w, T.under.Of kit r.1.1 w → S.ValidOutput (Rooms.Weights.at w _) prompt x.reply) → (∀ bits ∈ x.bits, ∀ w, T.under.Of kit r.1.1 w → S.IsVerdict (Rooms.Weights.at w _) (Rooms.Safeguard.at (s.1 kit) _) prompt x.reply bits) →
    (T.relation key).holds name r s x := fun a b _ all => ⟨a _ (all _), fun bits m => b bits m _ (all _)⟩
include rooms formed common game
theorem pinnedUnderSeals : let N := pinned key rule standIn; CheatsAtMost N.argument N.extractor
    (fun _ root masters (x : ((Tag × Bytes) × Tag × Bytes) × Key × (Kits.Root.KitFiles × Bytes) × Option Link × Request × Keyed.Proof) =>
      decides (Kits.Root.checkUnderSeals (Y := outers T.beside) T.under.twinOnce (key x.2.1) x.1 root masters x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2))
    (fun rows safeguards x => ¬∃ r ∈ rows, ∃ s ∈ safeguards, (T.relation key).holds x.2.1 r s x.2.2.2.2.1) fun a b => ε (a + b) := by
  rw [← (Beside.Proof.indexingOnce rooms formed (roomOf key)).1.2] at game
  exact Kits.Root.pinnedUnderSeals (R := T.rooted) (Y := outers T.beside) (joinsAlone common).safeguard game (fun _ => rfl) (Proof.rightAt key)
/-- **All four**, from the argument below and the game on digests. -/
theorem pinnedSecure {N links turns α β δ ζ} (few : N ≤ turns) (below : (sealedOnce key rule standIn).Secure (T.relation key) N links turns α β δ ζ) (le : ∀ a b, β a b ≤ ε (a + b)) :
    (pinned key rule standIn).Secure (T.relation key) N links turns α (fun a b => ε (a + b)) (fun a b => ε (a + b)) ζ := by
  rw [← (Beside.Proof.indexingOnce rooms formed (roomOf key)).1.2] at game
  have honest := onceHonest formed.2.1
  have m := Kits.Root.pinnedMembers (R := T.rooted) (Y := outers T.beside) (P := rule.providers) (key := key) (inner := Ring.onceInner standIn) (count := Lifetime.turns) (joinsAlone common).safeguard honest game
  have o := pinnedOpened below
  exact .of_linked few ⟨pinnedComplete below, ⟨m.1, m.2, fun a b St c p x y => (o.1 a b St c p x y).trans (le a b), fun a b St c p x y => (o.2 someSafeguards_ofAll a b St c p x y).trans (le a b)⟩,
    Kits.Root.pinnedSound (R := T.rooted) (Y := outers T.beside) (joinsAlone common).safeguard honest game (fun _ => rfl) (Proof.rightAt key) fun h name => (index_honest (formedOnce formed).2 (roomOf key) h name (key name).1.2.2).taken,
    pinnedHidden below⟩
end Tree
end KL.Keyed
