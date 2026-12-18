-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedSharedFalls.lean: kits whose commitments are digests, with links by kit and tries in order, fall to games on digests, and serve and hide after given answers. No files are named. After KL/PickedKitsFalls, KeyedGOwnByKitProof and KeyedInOrderByKey. -/
import KL.PickedByKeySound
import KL.PickedKitsWraps
import KL.PickedKitsFalls
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
open VerifiableInference.Given Picked Try.ByKey Proof
open Try (seen pick Good claimed)
open Wraps (prob_on)
variable {Key Model Safeguards Request Shown Group : Type}
/-- NamedByKey.inOrder, after each list of earlier queries. -/
def ByKeyAfter.inOrder (X : ByKeyAfter 256 Key Model Safeguards Request Unit Group) {R} (T : Try R X.argument) (tried : Key → Key) : ByKeyAfter 256 Key Model Safeguards Request Bool Group :=
  ⟨T.argument tried, T.byKey tried X.linking, ⟨X.extractor.model, X.extractor.safeguards⟩, fun asked => T.simulatorByKey tried (X.simulator asked)⟩
/-- Perfectly complete, with a short indexer, and hiding after each short list of answers. -/
def ByKeyAfter.Hides (X : ByKeyAfter 256 Key Model Safeguards Request Shown Group) (R : Relation Key Model Safeguards Request Shown) (group : Key → Group) (N links : Group → ℕ) (turns n most : ℕ) (ε c : ℝ≥0∞) : Prop :=
  let L := X.linking.argument group; let budget := byGroup group turns fun g => renewing (links g) (N g) turns
  Coinless n X.argument.index ∧ Completeness R.withLinks L budget 0 ∧ ∀ l, l.length ≤ most + 2 * n → HidesAt l R.withLinks L budget ((X.simulator l).linked group) fun t => if t ≤ most then ε + c * stuckAt l else 1
variable {group : Key → Group} {N links : Group → ℕ} {turns n most : ℕ} {ε c : ℝ≥0∞}
theorem ByKeyAfter.Hides.ifPasses {R : Relation Key Model Safeguards Request Shown} {Passes keyed} (k : ∀ passes : Passes, ByKeyAfter.Hides (keyed passes) R group N links turns n most ε c) : (ByKeyAfter.ifPasses Passes keyed).Hides R group N links turns n most ε c := by
  unfold ByKeyAfter.ifPasses; split; · exact k _
  have none := NamedByKey.ifPasses_secure (lam := 256) (Passes := False) (keyed := nofun) (R := R) (group := group) (N := N) (links := links) (turns := turns) (α := 0) (β := 0) (ε := 0) (ζ := 0) nofun
  rw [NamedByKey.ifPasses, dif_neg id] at none
  exact ⟨⟨trivial, fun _ => ⟨_, rfl⟩⟩, none.linked.completeness, fun _ _ => HidesAt.refused rfl (PMF.pure_map ..)⟩
theorem Completeness.coreByKey {R : Relation Key Model Safeguards Request Shown} {A : Argument 256 Key Model Safeguards Request} {L : LinkingByKey A Group} {α}
    (linked : Completeness R.withLinks (L.argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) α) : Completeness R A (byGroup group turns fun g => upTo (N g)) α := by
  refine ⟨fun model safeguards => ByKey.openExp_up group L model safeguards ▸ linked.opens model safeguards, fun model safeguards V Z fair f => ?_⟩
  refine le_trans ?_ (linked.serves model safeguards (ByKey.upStart group L V) _ (ByKey.fair_up group L fair) f)
  rw [ByKey.realExp_up, PrCoins_map]
  refine prob_mono _ fun out => ?_
  rintro ⟨v, rfl, bad⟩
  exact ⟨_, rfl, fun h => bad ⟨h.1, fun session hs => h.2 (ByKey.upSession group L session) (List.mem_map_of_mem hs)⟩⟩
theorem ByKeyAfter.servesAndHides {C : Claims} {derive} {Digests Group : C.PublicParameters → Type} {digests group} {made : ∀ pp, Digests pp → ByKeyAfter 256 (C.Key pp) (C.Model pp) (C.Safeguards pp) (C.Request pp) (C.Shown pp) (Group pp)} {requests links turns} {ζ : ℝ≥0∞}
    (few : ∀ pp, (digests pp).QueryBound n) (small : ε + c * (1 / 2 ^ 250) ≤ ζ) (each : ∀ spec par d, (made (derive spec par) d).Hides (C.relation _) (group _) (requests _) (links _) (turns par) n most ε c) :
    (ByKeyAfter.scheme derive digests group made requests links turns).ServesAndHides (fun pp d => (made pp d).simulator) 0 fun t => if t ≤ most then ζ else 1 :=
  HashedByKey.servesAndHides few small fun spec par d => have k := each spec par d; ⟨k.1, ⟨k.2.1.coreByKey, k.2.1⟩, k.2.2⟩
/-- Tries over an argument that serves and hides what runs. -/
theorem ByKeyAfter.Hides.inOrder {kept} {X : ByKeyAfter 256 Key Model Safeguards Request Unit Group} {R R' : Relation Key Model Safeguards Request Unit} (T : Try (R.showing kept) X.argument) {tried} (stays : ∀ key, group (tried key) = group key)
    (below : X.Hides R' group N links turns n most ε c) (asked : Key → Key × Bool) (home : ∀ key, group (asked key).1 = group key)
    (runs : ∀ key model guard request, R.holds key model guard request → R.takes key request → let bit := kept key model guard request; let ran := ranAt tried key bit
      (R'.holds ran model guard request ∧ R'.takes ran request) ∧ asked ran = (key, bit)) : (X.inOrder T tried).Hides (R.showing kept) group N links turns n most ε c := by
  obtain ⟨A, L, E, S⟩ := X; obtain ⟨plain, complete, hides⟩ := below
  refine ⟨plain.map _, ⟨fun m s => ?_, fun m s V Z k f => ?_⟩, fun l le => HidesAt.inOrder (X := ⟨A, L, E, S l⟩) T stays (hides l le) asked home runs⟩
  · refine le_of_eq_of_le (MeasureTheory.lintegral_congr fun f => congrArg (prob · _) ?_) (complete.coreByKey.opens m s)
    simp only [openExp]; erw [keys_eq]
    simp only [Argument.withKeys, run_bind]; refine congrArg _ (funext fun | none => rfl | some _ => ?_)
    simp only [ByKeyAfter.inOrder, LinkingByKey.argument, Try.argument, bind, run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  revert V Z k; intro (V : ((T.byKey tried L).argument group).Watcher) (Z : ((T.byKey tried L).argument group).Environment) (k : Fair (R.showing kept).withLinks ((T.byKey tried L).argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) m s Z)
  have good v x (e : Z v = some x) : Good (R.showing kept) tried asked m s x := fun r y => ⟨⟨(k v x e).1 r y, (k v x e).2.1 r y⟩, (runs _ _ _ _ ((k v x e).1 r y) ((k v x e).2.1 r y)).2⟩
  have fair : Fair R'.withLinks (L.argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) m s (asker asked m s Z) := fun v _ e => by
    obtain ⟨⟨key, request⟩, u, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨a, b, c⟩ := k _ _ u
    refine ⟨by rintro r ⟨⟩; exact (runs _ _ _ _ (a r rfl) (b r rfl)).1.1, by rintro r ⟨⟩; exact (runs _ _ _ _ (a r rfl) (b r rfl)).1.2, ?_⟩
    have u (y : (Key × Option Request) × (L.argument group).Proof) : group (y.1.2.elim y.1.1 fun _ => (asked y.1.1).1) = group y.1.1 := by cases y.1.2; exacts [rfl, home _]
    have w : group (request.elim key fun r => ranAt tried key ((R.showing kept).shown key m s r)) = group key := by cases request; exacts [rfl, ran_group stays ..]
    simp only [byGroup, List.filter_map, List.map_map, u, w, renewing, seen, Try.ByKey.back, pick, List.length_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def] at c ⊢; exact c
  obtain ⟨e, u⟩ := real_eq (V := V) stays good f
  refine le_trans ?_ (complete.serves m s (watcher asked V) _ fair f)
  unfold PrCoins; erw [e, prob_map]; refine prob_on ?_
  rintro (_ | ⟨⟨_, p⟩, ss, tr, cs⟩) y ⟨v, ⟨⟩, bad⟩
  obtain ⟨⟨keys, rfl⟩, w⟩ := u _ y
  refine ⟨_, rfl, fun g => bad ⟨g.1, List.forall_mem_map.2 fun z n => ?_⟩⟩
  obtain ⟨⟨key, request⟩, ok, e⟩ := w z n; have yes := g.2 z n; obtain ⟨_, π⟩ := z; cases e
  obtain _ | r := request; · cases π <;> exact yes
  have e := (ok r rfl).2
  simp only [Try.ByKey.back, Option.elim_some, e] at e yes ⊢
  obtain _ | ⟨_ | _, _⟩ := π; iterate 2 exact yes
  simp only [LinkingByKey.argument, Argument.Keys.withGroups, ran_group stays] at yes; exact yes
end CommitAndProve.Preprocessing
namespace KL.Picked
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted KL.Keyed
open CommitAndProve CommitAndProve.Preprocessing
open Keyed.Proof.Sound Keyed.Indexed.Proof
open Keyed.Kits.Outers.Own (Digests modelDigest masterDigest modelOf safeguardOf linksBelow)
open Keyed.Kits.Outers.Own.Proof (checkAt_iff eachGiven_iff lone)
local notation "Det" => DeterministicOracleAlgorithm
/-- A claim under the key tried gives that under the key asked. -/
theorem FallsByKey.inOrder {Key Model Safeguards Request Group U V W X : Type} {M : ByKeyAfter 256 Key Model Safeguards Request Unit Group} {R Q : Relation Key Model Safeguards Request Unit} {kept group tried most loud all Ok Alone Other Other' Bad}
    (T : Try (R.showing kept) M.argument) (same : R.holds = Q.holds) (stays : ∀ key, group (tried key) = group key) (stands : ∀ key model guard request, Q.holds (tried key) model guard request → Q.holds key model guard request)
    (k : FallsByKey (U := U) (V := V) (W := W) (X := X) M Q group most loud all Ok Alone Other Other' Bad) : FallsByKey (M.inOrder T tried) (R.showing kept) group most loud all Ok Alone Other Other' Bad := by
  obtain ⟨Held, step, keysOf, index, pays, name, few, ⟨⟨a, ka⟩, b, kb⟩, ⟨⟨c, kc⟩, e, ke⟩, f, kf⟩ := k
  refine ⟨Held, step, fun made => (keysOf made).map (T.keys tried), (congrArg (OracleAlgorithm.bind · _) index).trans (Preprocessing.Proof.bind_assoc ..), pays, name, few, ⟨⟨a, ?_⟩, b, ?_⟩, ⟨⟨c, ?_⟩, e, ?_⟩, fun made cm cm' log x => f made cm cm' log (atRan tried x), ?_⟩ <;>
    intro hash ok made m keys n <;> obtain ⟨own, u, rfl⟩ := Option.map_eq_some_iff.1 n
  exacts [ka hash ok made m own u, kb hash ok made m own u, kc hash ok made m own u, ke hash ok made m own u, fun cm cm' log x yes no =>
    kf hash ok made m own u cm cm' log _ (by dsimp only; rw [Try.ByKey.accepts (T := T) stays]; exact yes) fun ⟨w, p, g, q, right⟩ => no ⟨w, p, g, q, fun r y => same ▸ Try.claimed stands x right r y⟩]
variable {K : Keyed.Kits} (T : K.Steps) (Y : K.Outers) (provider : Y.Made → K.Provider) {Key : Type} (key : Key → Y.seals.Place × ℕ) (index : Det (Key → Paths.Indexed Y.Tag))
  (model : Commitment → QueryLog → Option K.Model) (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards) (S : Trace 256 → (linksBelow Y provider key index).Simulator Unit)
/-- Kits.Steps.ownNamed, with a simulator for each list of earlier queries. -/
def madeOwn : ByKeyAfter 256 Key K.Model K.Safeguards Request Unit K.Kit := let X asked := T.ownNamed Y provider key index model safeguards (S asked)
  ⟨T.own Y provider key index, T.ownByKit Y provider key index, (X []).extractor, fun asked => (X asked).simulator⟩
variable {T Y provider key index model safeguards S}
theorem index_own : (madeOwn T Y provider key index model safeguards S).argument.index = (Indexed.reading endRule (Once.both index Y.make)).bind fun made =>
    .pure (some (Keyed.Kits.Outers.Own.keys Y provider key index ((Y.ahead provider key index).keys (Keyed.Kits.Seals.Proof.keys Y.seals _ key index endRule made.1) (Y.keysOf made.2)))) :=
  (congrArg (OracleAlgorithm.bind · _) index_kits).trans (Preprocessing.Proof.bind_assoc ..)
theorem keysOwn {R tried} (attempt : Try R (madeOwn T Y provider key index model safeguards S).argument) : ((madeOwn T Y provider key index model safeguards S).inOrder attempt tried).argument.GivesKeys :=
  NamedByKey.inOrder_givesKeys (X := T.ownNamed Y provider key index model safeguards (S [])) attempt tried (Keyed.Kits.Outers.Own.Proof.givesKeys (Y := Y) (provider := provider) (key := key) (index := index) Keyed.Kits.Outers.Proof.givesKeys :)
/-- The message holds the files of one kit. -/
theorem fallsOwn {e e' takes X W W' most loud all} {Ok : Hash → Prop} {Bad Other Other'} (joins : K.JoinsAlone e e' model safeguards) (keeps : ∀ master, K.guardOf (K.keeper master) = master)
    (oneModel : ∀ c log w, e 0 c log = some (K.weights w 0) → model c log = some w) (oneSafeguards : ∀ d log s, (∀ master, e' _ (d master) log = some (K.safeguard s (K.keeper master))) → safeguards d log = some s)
    (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (honest : Y.Honest takes)
    (taken : ∀ hash name, let made := index.evaluate hash name; Check.at hash ((Y.outer (key name).1.1).inner.take ((key name).1.2, made.tag) made.sealed) = some ()) (pays : Pays (Indexed.reading endRule (Once.both index Y.make)) loud all) (few : K.guards + 1 ≤ most)
    {Valid : ∀ kit, Y.Mode kit → K.Weights kit → List Token → List Token → Prop} {IsVerdict : ∀ kit, Y.Mode kit → K.Weights kit → K.Safeguard kit → List Token → List Token → ℕ → Prop} {Admits}
    (wrap : ∀ kit, Commitment × Commitment → _ → Option X)
    (wins : ∀ h, Ok h → ∀ kit told c log m, c.1 ∈ told ∧ c.2 ∈ told → (Y.outer kit).Wrong (takes kit) (K.part kit) (e kit) (e' kit) (Valid kit) (IsVerdict kit) (endRule.on h) c log m → ∃ y ∈ wrap kit c m, Bad h told log y)
    (open₁ : _ → _ → Option W) (other : ∀ h, Ok h → ∀ told log w r, let c := ((K.modes 0).model.commit (K.modes 0).randomString w r).evaluate (endRule.on h); c ∈ told → e 0 c log ≠ some w → ∃ y ∈ open₁ w r, Other h told log y)
    (open₂ : ∀ kit, _ → _ → Option W') (other' : ∀ h, Ok h → ∀ kit told log s r, let c := ((K.part kit).commit (K.modes kit).randomString s r).evaluate (endRule.on h); c ∈ told → e' kit c log ≠ some s → ∃ y ∈ open₂ kit s r, Other' h told log y) :
    FallsByKey (madeOwn T Y provider key index model safeguards S) (relation key (fun m w => Valid m.1 m.2 (K.weights w m.1)) (fun m w s => IsVerdict m.1 m.2 (K.weights w m.1) (K.safeguard s m.1)) Admits) (fun name => (key name).1.1) most loud all Ok Bad Other Other' Bad := by
  have made {hash x} (m : x ∈ ((Indexed.reading endRule (Once.both index Y.make)).run hash).support) : x = (index.evaluate (endRule.on hash), fun kit => (Y.outer kit).make.evaluate (endRule.on hash)) := by
    rwa [run_reading, PMF.mem_support_pure_iff, Once.Proof.both_eq, Keyed.Kits.Outers.Proof.make_eq] at m
  have sure {hash} {a : OracleAlgorithm 256 Bool} {b} (e : a.run hash = .pure b) (m : true ∈ (a.run hash).support) : b = true := by rw [e, PMF.mem_support_pure_iff] at m; exact m.symm
  let name (c c' : Digests) : List Commitment := modelDigest c :: List.ofFn (masterDigest (K := K) c')
  let pair (c c' : Digests) (kit : K.Kit) : Commitment × Commitment := (modelDigest c, masterDigest c' (K.guardOf kit))
  have among c c' kit : (pair c c' kit).1 ∈ name c c' ∧ (pair c c' kit).2 ∈ name c c' := ⟨.head _, .tail _ (List.mem_ofFn.2 ⟨_, rfl⟩)⟩
  let given (π : K.Kit → Option Bytes) : K.Kit := Classical.epsilon fun kit => (π kit).isSome
  let one (m : Y.Made) (c c' : Digests) (π : K.Kit → Option Bytes) := wrap (given π) (pair c c' (given π)) (.inl (m (given π), π (given π), none))
  let two (m : Y.Made) (c c' : Digests) (π : K.Kit → Option Bytes) := wrap (given π) (pair c c' (given π)) (.inl (m (given π), none, π (given π)))
  have first hash (ok : Ok hash) c c' log π : let m kit := (Y.outer kit).make.evaluate (endRule.on hash)
      Check.at (endRule.on hash) (Keyed.Kits.Outers.Own.eachGiven π fun kit => Keyed.Kits.Outers.Own.checkModelAt kit ((Y.keysOf m).1 kit).1 c) = some () → model (modelDigest c) log = none → ∃ y ∈ one m c c' π, Bad hash (name c c') log y := fun yes no => by
    obtain ⟨a, b⟩ := eachGiven_iff.1 yes; obtain ⟨file, m⟩ := Option.isSome_iff_exists.1 (Classical.epsilon_spec a)
    refine wins hash ok _ _ _ log _ (among ..) ⟨⟨(honest ..).2, by rw [show π (given π) = _ from m]; exact lone.1 (b _ _ m), rfl⟩, fun v => ?_⟩
    obtain ⟨_, u, -⟩ := joins.weights _ _ _ _ (Option.get_mem (v.1 (Classical.epsilon_spec a))); cases no.symm.trans u
  have second hash (ok : Ok hash) c c' log π : let m kit := (Y.outer kit).make.evaluate (endRule.on hash)
      Check.at (endRule.on hash) (Keyed.Kits.Outers.Own.eachGiven π fun kit => Keyed.Kits.Outers.Own.checkSafeguardAt kit ((Y.keysOf m).2 kit).1 c') = some () → safeguards (masterDigest c') log = none → ∃ y ∈ two m c c' π, Bad hash (name c c') log y := fun yes no => by
    obtain ⟨a, b⟩ := eachGiven_iff.1 yes; obtain ⟨file, m⟩ := Option.isSome_iff_exists.1 (Classical.epsilon_spec a)
    refine wins hash ok _ _ _ log _ (among ..) ⟨⟨(honest ..).2, rfl, by rw [show π (given π) = _ from m]; exact lone.2 (b _ _ m)⟩, fun v => ?_⟩
    obtain ⟨_, u, -⟩ := joins.safeguard _ (masterDigest c') _ _ (Option.get_mem (v.2 (Classical.epsilon_spec a))); cases no.symm.trans u
  let master (c' : Digests) (log : QueryLog) (s : K.Safeguards) := @Classical.epsilon _ ⟨K.guardOf 0⟩ fun j => e' _ (masterDigest c' j) log ≠ some (K.safeguard s (K.keeper j))
  refine ⟨_, _, _, index_own, pays, name, fun _ _ => le_of_eq_of_le (congrArg (· + 1) List.length_ofFn) few, ⟨⟨fun m c c' _ => one m.2 c c', ?_⟩, fun m c c' _ => two m.2 c c', ?_⟩,
    ⟨⟨fun _ _ _ _ x => open₁ (K.weights x.1 0) x.2, ?_⟩, fun _ _ c' log x => open₂ _ (K.safeguard x.1 _) (x.2 (master c' log x.1)), ?_⟩,
    fun m c c' log (x : Key × ((K.Kit → Option Bytes) × (K.Kit → Option Bytes)) × Option Request × (Link ⊕ (Option Link × (Bytes × Bytes) × Keyed.Proof))) =>
      let kit := (key x.1).1.1; let own := m.1 x.1; let lone := if model (modelDigest c) log = none then one m.2 c c' x.2.1.1 else two m.2 c c' x.2.1.2
      x.2.2.1.elim lone fun r => x.2.2.2.elim (fun _ => lone) fun y => wrap kit (pair c c' kit) (.inr ((key x.1).2 :: r.words, r.reply, (((key x.1).1.2, own.tag), (Y.outer kit).pack (key x.1).1.2 own.sealed (m.2 kit),
        whole (modelOf kit c y.2.1.1) (safeguardOf kit c' y.2.1.2) y.2.2, linkFiles y.1), y.2.2.evidence)), ?_⟩ <;>
    rintro hash ok _ m _ ⟨⟩ cm cm' log x yes no <;> obtain rfl := made m
  · exact first hash ok cm cm' log x (isSome_unit.1 (sure (run_decides ..) yes)) no
  · exact second hash ok cm cm' log x (isSome_unit.1 (sure (run_decides ..) yes)) no
  · replace yes := sure (run_decides ..) yes
    simp only [isSome_unit, Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard, Option.ite_none_right_eq_some] at yes
    have k := other hash ok (name cm cm') log (K.weights x.1 0) x.2; dsimp only at k; rw [yes.1] at k
    exact k (.head _) fun m => no (oneModel _ _ _ m)
  · have yes := Keyed.Proof.at_forM.1 (isSome_unit.1 (sure (run_decides ..) yes)) (master cm' log x.1) (List.mem_finRange _)
    simp only [Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard, Option.ite_none_right_eq_some, keeps] at yes
    have k := other' hash ok _ (name cm cm') log (K.safeguard x.1 _) (x.2 (master cm' log x.1)); dsimp only at k; rw [yes.1] at k
    exact k (.tail _ (List.mem_ofFn.2 ⟨_, rfl⟩)) (Classical.epsilon_spec (not_forall.1 (mt (oneSafeguards (masterDigest cm') _ _) no)))
  obtain ⟨name', ⟨π, π'⟩, request, proof⟩ := x
  let A := Keyed.Kits.Outers.Own.ByKit.linked Y provider key index; let keys := Keyed.Kits.Outers.Own.ByKit.allKeys Y provider key index (index.evaluate (endRule.on hash), fun kit => (Y.outer kit).make.evaluate (endRule.on hash))
  replace yes : true ∈ ((A.acceptsAll keys cm cm' (name', (π, π'), request, proof)).run hash).support := by rw [← Keyed.Kits.Steps.ownAccepts (T := T)]; exact yes
  replace yes := sure (run_acceptsAll (A := A) hash (run_decides ..) (run_decides ..) (Keyed.Kits.Outers.Own.ByKit.run_verify ..)) yes
  simp only [Bool.and_eq_true, isSome_unit] at yes
  obtain ⟨⟨once, once'⟩, last⟩ := yes
  obtain _ | r := request
  · dsimp only [Option.elim_none]; split; · exact first hash ok cm cm' log π once ‹_›
    obtain ⟨w, u⟩ := Option.ne_none_iff_exists'.1 ‹_›
    exact second hash ok cm cm' log π' once' (Option.eq_none_iff_forall_ne_some.2 fun s v => no ⟨w, u, s, v, nofun⟩)
  obtain _ | ⟨link, files, proof⟩ := proof; · cases last
  let kit := (key name').1.1
  obtain ⟨linked, last⟩ := Keyed.Kits.Outers.Own.ByKit.lastStep_iff.1 last; obtain ⟨files', last⟩ := checkAt_iff.1 last
  exact wins hash ok kit _ _ log _ (among ..) (Once.Proof.wrong_of (Y := Y.outer kit) (key := fun _ : Unit => ((key name').1.2, (key name').2)) (name := ()) (Admits := fun _ _ => True) (takes := takes kit) (model := e kit) (safeguard := e' kit) (Valid := Valid kit) (IsVerdict := IsVerdict kit) (log := log)
    (cm := (modelOf kit cm files.1).1) (cm' := (safeguardOf kit cm' files.2).1) (has kit) ((honest _ kit).1.own (_, _) _ (taken _ name')) (taken _ name') files' linked (by cases link <;> exact last) fun ⟨w, a, s, b, k⟩ => by
      obtain ⟨w, u, rfl⟩ := joins.weights _ _ _ w a; obtain ⟨s, v, rfl⟩ := joins.safeguard _ (masterDigest cm') _ s b
      exact no ⟨w, u, s, v, by rintro _ ⟨⟩; exact k⟩)
end KL.Picked
