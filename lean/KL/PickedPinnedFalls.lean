-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedPinnedFalls.lean: kits under a pinned root, with links by kit and any prover, fall to games on digests. No files are named. After KL/PickedSharedFalls and KL/KeyedGRootSound. -/
import KL.PickedSharedFalls
import KL.KeyedRootKeys
noncomputable section
open scoped ENNReal Classical
namespace KL.Picked
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted KL.Keyed
open CommitAndProve CommitAndProve.Preprocessing
open Keyed.Proof.Sound Keyed.Indexed.Proof
open Keyed.Kits.Outers.Own (modelDigest masterDigest modelOf safeguardOf)
open Keyed.Kits.Outers.Own.Proof (eachGiven_iff lone)
open Keyed.Kits.Root (Twinned KitFiles pins onceByKit pinnedByKit commitKeys checkOwn)
local notation "Det" => DeterministicOracleAlgorithm
variable {K : Keyed.Kits} {R : K.Root} {Y : K.Outers} (compare : Twinned Y) (P : R.Providers Y.Made) {Key : Type} (key : Key → Y.seals.Place × ℕ) (index : Det (Key → Paths.Indexed Y.Tag))
  (rows : Commitment → QueryLog → Option R.Rows) (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards)
  (U : Prover ((pins compare P key index).byKey (onceByKit compare P key index) id)) (S : Trace 256 → (Keyed.Kits.Root.byKit (P.behind Y.make) (Y.seals.names key)).Simulator Unit)
/-- Kits.Root.pinnedByKit with these steps of the prover, and a simulator for each list of earlier queries. -/
def madePinned : ByKeyAfter 256 Key R.Rows K.Safeguards Request Unit K.Kit := let X asked := (pinnedByKit compare P key index rows safeguards (S asked)).provedBy U
  ⟨U.argument, U.linking, (X []).extractor, fun asked => (X asked).simulator⟩
variable {compare P key index rows safeguards U S}
theorem index_pinned : (pins compare P key index).argument.index = (Indexed.reading endRule (Once.both index Y.make)).bind fun made =>
    .pure (some ((pins compare P key index).keys ((Keyed.Kits.Root.ahead compare P key index).keys (Keyed.Kits.Root.Proof.keys Y.seals _ key index endRule made.1) (commitKeys Y made.2)))) := by
  simp only [Pins.argument, CommitKeys.argument, Keyed.Kits.Root.sealedBy, Keyed.Kits.Root.ahead, Once.both, Once.Proof.reading_bind, Preprocessing.Proof.bind_assoc, Preprocessing.Proof.pure_bind]; rfl
theorem keysPinned {Q tried} (attempt : Try Q (madePinned compare P key index rows safeguards U S).argument) : ((madePinned compare P key index rows safeguards U S).inOrder attempt tried).argument.GivesKeys := fun f => by
  refine (congrArg (PrCoins f · {none}) ((congrArg (OracleAlgorithm.bind · _) (index_pinned (compare := compare) (P := P) (key := key))).trans (Preprocessing.Proof.bind_assoc ..))).trans ?_
  rw [PrCoins]; erw [CommitAndProve.run_bind, run_reading, PMF.pure_bind]; exact (prob_pure ..).trans (if_neg nofun)
theorem verify_pinned (hash : Hash) (keys vk root masters request) : ∀ (link : Option (Link × Unit)) (x : (KitFiles × Bytes) × Keyed.Proof),
    ((((pins compare P key index).byKey (onceByKit compare P key index) id).argument fun name => (key name).1.1).verify (keys, vk) root masters (some request) (.inr (link, x))).run hash =
      PMF.pure (Check.at (endRule.on hash) (checkOwn compare vk root masters x.1 (link.map (·.1)) request x.2)).isSome
  | none, _ => run_decides ..
  | some _, _ => (CommitAndProve.run_bind ..).trans ((PMF.pure_bind ..).trans ((CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans (PMF.pure_bind ..))))
/-- The message holds one kit's digest, twin and files. However the digest is read later, the twin or the files win. -/
theorem fallsPinned {e : ∀ kit, Commitment → QueryLog → Option (K.Weights kit)} {e' : ∀ kit, Commitment → QueryLog → Option (K.Safeguard kit)} {takes X X' W W' most loud all} {Ok : Hash → Prop} {Bad : Hash → List Commitment → QueryLog → QueryLog → X → Prop} {Bad' : Hash → List Commitment → QueryLog → QueryLog → X' → Prop} {Other Other'}
    (joins : ∀ kit d log, ∀ g ∈ e' kit (d (K.guardOf kit)) log, ∃ s ∈ safeguards d log, K.safeguard s kit = g) (keeps : ∀ master, K.guardOf (K.keeper master) = master)
    (oneSafeguards : ∀ d log s, (∀ master, e' _ (d master) log = some (K.safeguard s (K.keeper master))) → safeguards d log = some s) (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (honest : Y.Honest takes)
    (taken : ∀ hash name, let made := index.evaluate hash name; Check.at hash ((Y.outer (key name).1.1).inner.take ((key name).1.2, made.tag) made.sealed) = some ()) (pays : Pays (Indexed.reading endRule (Once.both index Y.make)) loud all) (few : K.guards + 1 ≤ most)
    {Valid : ∀ kit, Y.Mode kit → K.Weights kit → List Token → List Token → Prop} {IsVerdict : ∀ kit, Y.Mode kit → K.Weights kit → K.Safeguard kit → List Token → List Token → ℕ → Prop} {Paired : ∀ kit, R.Rows → K.Weights kit → Prop}
    {Rel : Relation Key R.Rows K.Safeguards Request Unit} (right : ∀ name r s w (x : Request), let kit := (key name).1.1; let prompt := (key name).2 :: x.words
      Paired kit r w → Valid kit (key name).1.2 w prompt x.reply → (∀ bits ∈ x.bits, IsVerdict kit (key name).1.2 w (K.safeguard s kit) prompt x.reply bits) → Rel.holds name r s x)
    (tie : K.Kit → Commitment → Commitment → Bond.Given × Y.Tag × Bytes → X)
    (tied : ∀ h, Ok h → ∀ kit told log later root own x, root ∈ told → (compare kit root own x).evaluate (endRule.on h) = true → Bad h told log later (tie kit root own x) ∨ ∀ w ∈ e kit own later, ∃ r ∈ rows root log, Paired kit r w)
    (wrap : ∀ kit, Commitment × Commitment → _ → X')
    (wins : ∀ h, Ok h → ∀ kit told c log later m, c.2 ∈ told → (Y.outer kit).Wrong (takes kit) (K.part kit) (fun c _ => e kit c later) (e' kit) (Valid kit) (IsVerdict kit) (endRule.on h) c log m → Bad' h told log later (wrap kit c m))
    (open₁ : _ → _ → Option W) (other : ∀ h, Ok h → ∀ told log r coins, let c := (R.commit r coins).evaluate h; c ∈ told → rows c log ≠ some r → ∃ y ∈ open₁ r coins, Other h told log y)
    (open₂ : ∀ kit, _ → _ → Option W') (other' : ∀ h, Ok h → ∀ kit told log s r, let c := ((K.part kit).commit (K.modes kit).randomString s r).evaluate (endRule.on h); c ∈ told → e' kit c log ≠ some s → ∃ y ∈ open₂ kit s r, Other' h told log y) :
    let Both h told log (z : X × X') := ∀ later, Bad h told log later z.1 ∨ Bad' h told log later z.2
    FallsByKey (madePinned compare P key index rows safeguards U S) Rel (fun name => (key name).1.1) most loud all Ok Both Other Other' Both := by
  intro Both
  have made {hash x} (m : x ∈ ((Indexed.reading endRule (Once.both index Y.make)).run hash).support) : x = (index.evaluate (endRule.on hash), fun kit => (Y.outer kit).make.evaluate (endRule.on hash)) := by
    rwa [run_reading, PMF.mem_support_pure_iff, Once.Proof.both_eq, Keyed.Kits.Outers.Proof.make_eq] at m
  have sure {hash} {a : OracleAlgorithm 256 Bool} {b} (e : a.run hash = .pure b) (m : true ∈ (a.run hash).support) : b = true := by rw [e, PMF.mem_support_pure_iff] at m; exact m.symm
  let name (c c' : List Commitment) : List Commitment := modelDigest c :: List.ofFn (masterDigest (K := K) c')
  have among c c' kit : masterDigest c' (K.guardOf kit) ∈ name c c' := .tail _ (List.mem_ofFn.2 ⟨_, rfl⟩)
  let both (m : Y.Made) (c c' : List Commitment) (kit : K.Kit) (x : KitFiles) (y) := some (tie kit (modelDigest c) x.digest (x.bond, (m kit false).tag, (m kit false).sealed), wrap kit (x.digest, masterDigest c' (K.guardOf kit)) y)
  let given (π : K.Kit → Option KitFiles) : K.Kit := Classical.epsilon fun kit => (π kit).isSome
  let one (m : Y.Made) (c c' : List Commitment) (π : K.Kit → Option KitFiles) := (π (given π)).bind fun x => both m c c' (given π) x (.inl (m (given π), some x.file, none))
  let two (m : Y.Made) (c c' : List Commitment) (π : K.Kit → Option KitFiles) := (π (given π)).bind fun x => both m c c' (given π) x (.inl (m (given π), none, some x.file))
  have first hash (ok : Ok hash) c c' log π : let m kit := (Y.outer kit).make.evaluate (endRule.on hash)
      Check.at (endRule.on hash) (Keyed.Kits.Outers.Own.eachGiven π fun kit => Keyed.Kits.Root.checkPart compare kit ((commitKeys Y m).1.1 kit) ((commitKeys Y m).1.2 kit) c) = some () → rows (modelDigest c) log = none → ∃ y ∈ one m c c' π, Both hash (name c c') log y := fun yes no => by
    obtain ⟨a, b⟩ := eachGiven_iff.1 yes; obtain ⟨x, m⟩ := Option.isSome_iff_exists.1 (Classical.epsilon_spec a)
    obtain ⟨u, v⟩ := Keyed.Kits.Root.Steps.part_iff.1 (b _ _ m)
    refine ⟨_, Option.bind_eq_some_iff.2 ⟨x, m, rfl⟩, fun later => (tied hash ok _ _ log later _ _ _ (.head _) u).imp_right fun all => wins hash ok _ _ _ log later _ (among ..) ⟨⟨(honest ..).2, (lone (c := [x.digest])).1 v, rfl⟩, fun k => ?_⟩⟩
    obtain ⟨_, z, -⟩ := all _ (Option.get_mem (k.1 rfl)); cases no.symm.trans z
  have second hash (ok : Ok hash) c c' log π : let m kit := (Y.outer kit).make.evaluate (endRule.on hash)
      Check.at (endRule.on hash) (Keyed.Kits.Outers.Own.eachGiven π fun kit (x : KitFiles) => Keyed.Kits.Outers.Own.checkSafeguardAt kit ((commitKeys Y m).2 kit) c' x.file) = some () → safeguards (masterDigest c') log = none → ∃ y ∈ two m c c' π, Both hash (name c c') log y := fun yes no => by
    obtain ⟨a, b⟩ := eachGiven_iff.1 yes; obtain ⟨x, m⟩ := Option.isSome_iff_exists.1 (Classical.epsilon_spec a)
    refine ⟨_, Option.bind_eq_some_iff.2 ⟨x, m, rfl⟩, fun later => .inr (wins hash ok _ _ _ log later _ (among ..) ⟨⟨(honest ..).2, rfl, lone.2 (b _ _ m)⟩, fun k => ?_⟩)⟩
    obtain ⟨_, u, -⟩ := joins _ (masterDigest c') _ _ (Option.get_mem (k.2 rfl)); cases no.symm.trans u
  let master (c' : List Commitment) (log : QueryLog) (s : K.Safeguards) := @Classical.epsilon _ ⟨K.guardOf 0⟩ fun j => e' _ (masterDigest c' j) log ≠ some (K.safeguard s (K.keeper j))
  refine ⟨_, _, _, index_pinned, pays, name, fun _ _ => le_of_eq_of_le (congrArg (· + 1) List.length_ofFn) few, ⟨⟨fun m c c' _ => one m.2 c c', ?_⟩, fun m c c' _ => two m.2 c c', ?_⟩,
    ⟨⟨fun _ _ _ _ x => open₁ x.1 x.2, ?_⟩, fun _ _ c' log x => open₂ _ (K.safeguard x.1 _) (x.2 (master c' log x.1)), ?_⟩,
    fun m c c' log (x : Key × ((K.Kit → Option KitFiles) × (K.Kit → Option KitFiles)) × Option Request × ((Link × Unit) ⊕ (Option (Link × Unit) × (KitFiles × Bytes) × Keyed.Proof))) =>
      let kit := (key x.1).1.1; let own := m.1 x.1; let lone := if rows (modelDigest c) log = none then one m.2 c c' x.2.1.1 else two m.2 c c' x.2.1.2
      x.2.2.1.elim lone fun r => x.2.2.2.elim (fun _ => lone) fun y => both m.2 c c' kit y.2.1.1 (.inr ((key x.1).2 :: r.words, r.reply, (((key x.1).1.2, own.tag), (Y.outer kit).pack (key x.1).1.2 own.sealed (m.2 kit),
        whole (modelOf kit [y.2.1.1.digest] y.2.1.1.file) (safeguardOf kit c' y.2.1.2) y.2.2, linkFiles (y.1.map (·.1))), y.2.2.evidence)), ?_⟩ <;>
    rintro hash ok _ m _ ⟨⟩ cm cm' log x yes no <;> obtain rfl := made m
  · exact first hash ok cm cm' log x (isSome_unit.1 (sure (run_decides ..) yes)) no
  · exact second hash ok cm cm' log x (isSome_unit.1 (sure (run_decides ..) yes)) no
  · have e : (R.commit x.1 x.2).evaluate hash = modelDigest cm := of_decide_eq_true (sure ((CommitAndProve.run_bind ..).trans (by rw [RandomizedOracleAlgorithm.run_toCommitAndProve, through_run_step, PMF.pure_bind]; rfl)) yes)
    have k := other hash ok (name cm cm') log x.1 x.2; dsimp only at k; rw [e] at k
    exact k (.head _) no
  · have yes := Keyed.Proof.at_forM.1 (isSome_unit.1 (sure (run_decides ..) yes)) (master cm' log x.1) (List.mem_finRange _)
    simp only [Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard, Option.ite_none_right_eq_some, pins, keeps] at yes
    have k := other' hash ok _ (name cm cm') log (K.safeguard x.1 _) (x.2 (master cm' log x.1)); dsimp only at k; rw [yes.1] at k
    exact k (.tail _ (List.mem_ofFn.2 ⟨_, rfl⟩)) (Classical.epsilon_spec (not_forall.1 (mt (oneSafeguards (masterDigest cm') _ _) no)))
  obtain ⟨name', ⟨π, π'⟩, request, proof⟩ := x
  let O := pins compare P key index; let A := (O.byKey (onceByKit compare P key index) id).argument fun name => (key name).1.1
  let keys : A.Keys := Argument.Keys.withGroups (A := O.argument) (fun name => (key name).1.1) (O.keys ((Keyed.Kits.Root.ahead compare P key index).keys (Keyed.Kits.Root.Proof.keys Y.seals _ key index endRule (index.evaluate (endRule.on hash))) (commitKeys Y fun kit => (Y.outer kit).make.evaluate (endRule.on hash))))
  replace yes : true ∈ ((A.acceptsAll keys cm cm' (name', (π, π'), request, proof)).run hash).support := by rw [← Prover.sameAccepts (T := U)]; exact yes
  obtain _ | r := request
  · obtain ⟨b, last⟩ : ∃ b, (A.verify (keys.2 name').2 cm cm' none proof).run hash = .pure b := by cases proof <;> exact ⟨_, rfl⟩
    replace yes := sure (run_acceptsAll (A := A) hash (run_decides ..) (run_decides ..) last) yes
    simp only [Bool.and_eq_true, isSome_unit] at yes
    dsimp only [Option.elim_none]; split; · exact first hash ok cm cm' log π yes.1.1 ‹_›
    obtain ⟨w, u⟩ := Option.ne_none_iff_exists'.1 ‹_›
    exact second hash ok cm cm' log π' yes.1.2 (Option.eq_none_iff_forall_ne_some.2 fun s v => no ⟨w, u, s, v, nofun⟩)
  obtain _ | ⟨link, files, proof⟩ := proof
  · replace yes := sure (run_acceptsAll (A := A) (c := false) hash (run_decides ..) (run_decides ..) (by exact rfl)) yes
    simp at yes
  replace yes := sure (run_acceptsAll (A := A) hash (run_decides ..) (run_decides ..) (verify_pinned ..)) yes
  simp only [Bool.and_eq_true, isSome_unit] at yes
  let kit := (key name').1.1
  obtain ⟨passes, once, linked, last⟩ := Keyed.Kits.Root.Steps.own_iff.1 yes.2
  refine ⟨_, rfl, fun later => (tied hash ok kit _ log later _ _ _ (.head _) passes).imp_right fun all => wins hash ok kit _ _ log later _ (among ..) ?_⟩
  exact Once.Proof.wrong_of (Y := Y.outer kit) (key := fun _ : Unit => ((key name').1.2, (key name').2)) (name := ()) (Admits := fun _ _ => True) (takes := takes kit) (model := fun c _ => e kit c later) (safeguard := e' kit) (Valid := Valid kit) (IsVerdict := IsVerdict kit) (log := log)
    (cm := (modelOf kit [files.1.digest] files.1.file).1) (cm' := (safeguardOf kit cm' files.2).1) (has kit) ((honest _ kit).1.own (_, _) _ (taken _ name')) (taken _ name') once linked last fun ⟨w, a, s, b, k⟩ => by
      obtain ⟨y, u, paired⟩ := all w a; obtain ⟨s, v, rfl⟩ := joins _ (masterDigest cm') _ s b
      exact no ⟨y, u, s, v, by rintro _ ⟨⟩; exact right _ _ _ _ _ paired k.1 k.2⟩
end KL.Picked
