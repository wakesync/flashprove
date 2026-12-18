-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceRootGame.lean: binding and soundness under a root and commit keys, from two games after the honest indexers: one over the kits at their own digests, and one over the twins. After KL/KeyedRootGame. -/
import KL.KeyedOnceRootSystem
import KL.KeyedOnceKitsGame
import KL.KeyedRootWrap
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Keyed.Kits.Root
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve (OracleAlgorithm prob)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof Keyed.Proof.OneGame Keyed.Proof.Sound
local notation "Det" => DeterministicOracleAlgorithm
variable {K : Kits} (R : K.Root) {Y : K.Outers} (compare : Twinned Y)
/-- **One game over all twins**, under any tags and seals. If a twin passes, the root gives rows, paired with the weights under the kit's digest. -/
def TwinGameOnce (e : ∀ kit, Commitment → QueryLog → Option (K.Weights kit)) (rows : Commitment → QueryLog → Option R.Rows) (Paired : ∀ kit, R.Rows → K.Weights kit → Prop) {P : Type} (pre : Det P) (ε : ℕ → ℝ≥0∞) : Prop :=
  GameOn pre (fun (c : Digests K) (x : K.Kit × Bond.Given × Y.Tag × Bytes) => (compare x.1 c.1 (c.2.1 x.1) x.2).underRule endRule)
    (fun c log x yes => yes = true ∧ ¬∀ w ∈ e x.1 (c.2.1 x.1) log, ∃ r ∈ rows c.1 log, Paired x.1 r w) ε
variable {R compare} {P : R.Providers Y.Made} {Key : Type} {key : Key → Y.seals.Place × ℕ} {index : Det (Key → Paths.Indexed Y.Tag)}
namespace Proof
theorem modelOnce_iff {h keys stamps told shown} : Check.at h (R.checkModelOnce compare keys stamps told shown) = some () ↔
    ∀ kit, Check.at h (Once.checkUnder (K.modes kit).model (K.modes kit).randomString (keys kit) (told.2 kit) (shown.2 kit)) = some () ∧ (compare kit told.1.1 (told.2 kit).1 (R.given told shown kit, stamps kit)).evaluate h = true := by
  have both {a b : Check Unit} : Check.at h (a >>= fun _ => b) = some () ↔ Check.at h a = some () ∧ Check.at h b = some () := by
    rw [Check.at_bind, Option.bind_eq_some_iff]; exact ⟨fun ⟨_, k⟩ => k, fun k => ⟨(), k⟩⟩
  simp only [checkModelOnce, forAll, both, at_forM, List.mem_finRange, forall_true_left, forall_and]
  simp only [Check.at_bind, Check.at_guard, Check.at_liftM, Option.bind_some, Option.ite_none_right_eq_some, and_true]
theorem run_verifyOnce (hash : Hash) (keys vk) (model safeguard : Told K) : ∀ request proof, ((ahead compare P key index).linking.argument.verify (keys, vk) model safeguard request proof).run hash =
    PMF.pure (Outers.Proof.lastStep Y (endRule.on hash) (keys.1.2.1, keys.2.2) vk model.2 safeguard.2 request proof)
  | none, .inl _ | some _, .inr (none, _) => run_decides ..
  | some _, .inr (some _, _) => by
    refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans ((PMF.pure_bind ..).trans ?_))
    exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans (PMF.pure_bind ..))
  | none, .inr _ | some _, .inl _ => rfl
variable (compare P key index) in
/-- The keys, from the indexes of batches and of commit proofs. -/
def keysOnce (made : (Key → Paths.Indexed Y.Tag) × Y.Made) := ((ahead compare P key index).keys (keys Y.seals _ key index endRule made.1) (commitKeys Y made.2)).withCommitKeys
theorem indexOnce_eq : (ahead compare P key index).linking.argument.index = (Indexed.reading endRule (Once.both index Y.make)).bind fun made => .pure (some (keysOnce compare P key index made)) := by
  simp only [Linking.argument, CommitKeys.argument, sealedBy, ahead, Once.both, Once.Proof.reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
end Proof
variable {takes e e' model safeguards rows} {ε ε' δ : ℕ → ℝ≥0∞} (joins : K.Joins e e' model safeguards) {Valid IsVerdict Paired}
section
variable {Q D St Answer : Type} {pre : Det Q} (game : Y.GameAt takes e e' Valid IsVerdict own pre ε) (twins : R.TwinGameOnce compare e rows Paired pre ε')
  {committer : Q → OracleAlgorithm 256 (D × St)} {prover : D × St → OracleAlgorithm 256 Answer} {a b : ℕ} (few : ∀ p, (committer p).QueryBound a) (few' : ∀ c, (prover c).QueryBound b)
  (cm cm' : D × St → Told K) (made : D × St → Y.Made) {event : Hash → Set (((D × St) × QueryLog) × Answer)}
local notation "chanceOf" => ∫⁻ hash, prob (stages hash (pre.asExperimentStep.toCommitAndProve.bind committer) prover) (event hash) ∂uniformRandomOracle
variable (R compare) in
/-- Step 5 for the model, under the keys of these indexes. -/
def PassesOnce (h : Hash) (made : Y.Made) (told : Told K) (shown : Shown K) : Prop :=
  Check.at h (R.checkModelOnce compare (fun kit => ((Y.outer kit).keys (made kit)).1) (fun kit => ((made kit false).tag, (made kit false).sealed)) told shown) = some ()
include few few' cm cm' game
include joins in
theorem noSafeguardsOnce (π : Answer → Shown K) (sub : ∀ hash, ∀ z ∈ event hash, let h := endRule.on hash; (∀ kit, Check.at h (takes kit (made z.1.1 kit)) = some ()) ∧
    Check.at h (Outers.checkSafeguards (fun kit => ((Y.outer kit).keys (made z.1.1 kit)).2) (cm' z.1.1).2 (π z.2).2) = some () ∧ safeguards (digests (cm z.1.1) (cm' z.1.1)).2.2 z.1.2 = none) : chanceOf ≤ ε (a + b) := by
  let pick (c : (D × St) × QueryLog) : K.Kit := Classical.epsilon fun kit => e' kit ((cm' c.1).2 (K.leader kit)).1 c.2 = none
  refine (GameOn.rare game few few' (fun c => digests (cm c) (cm' c)) fun c x => ⟨pick c, .inl (made c.1 (pick c), true, ((cm' c.1).2 (pick c)).2 ++ (π x).2 (pick c))⟩).sub fun hash z m => ?_
  obtain ⟨ok, yes, no⟩ := sub hash z m
  refine ⟨?_, Classical.epsilon_spec (p := fun kit => e' kit ((cm' z.1.1).2 (K.leader kit)).1 z.1.2 = none) (not_forall_not.1 fun all => ?_)⟩
  · have k := Outers.Proof.safeguards_iff.1 yes (pick z.1)
    rw [evaluate_underRule]; refine Outers.Proof.alone_yes (ok _) ?_
    have := Once.Proof.loneFile k.2; rwa [k.1] at this
  obtain ⟨w, u, -⟩ := joins.allSafeguards (fun j => ((cm' z.1.1).2 (K.keeper j)).1) _ all
  cases u.symm.trans no
include twins
theorem noRowsOnce (π : Answer → Shown K) (sub : ∀ hash, ∀ z ∈ event hash, let h := endRule.on hash; Check.at h (takes 0 (made z.1.1 0)) = some () ∧ R.PassesOnce compare h (made z.1.1) (cm z.1.1) (π z.2) ∧ rows (cm z.1.1).1.1 z.1.2 = none) :
    chanceOf ≤ ε (a + b) + ε' (a + b) := by
  refine (GameOn.rare game few few' (fun c => digests (cm c) (cm' c)) fun c x => ⟨0, .inl (made c.1 0, false, ((cm c.1).2 0).2 ++ (π x).2 0)⟩).either
    (GameOn.rare twins few few' (fun c => digests (cm c) (cm' c)) fun c x => (0, R.given (cm c.1) (π x) 0, (made c.1 0 false).tag, (made c.1 0 false).sealed)) fun hash z m tied => ?_
  obtain ⟨ok, yes, no⟩ := sub hash z m
  have k := Proof.modelOnce_iff.1 yes 0
  refine ⟨?_, Option.eq_none_iff_forall_not_mem.2 fun w found => tied ⟨(evaluate_underRule ..).trans k.2, fun all => ?_⟩⟩
  · rw [evaluate_underRule]; exact Outers.Proof.alone_yes ok (Once.Proof.loneFile k.1)
  obtain ⟨r, u, -⟩ := all w found
  cases u.symm.trans no
include joins in
attribute [local irreducible] Outers.Proof.lastStep Once.Proof.lastStep in
/-- All seals are honest, all checks pass and the request is wrong: a loss in one of the games. -/
theorem seldomOnce (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (own' : D × St → Key → Paths.Indexed Y.Tag)
    (told : Answer → Key × (Shown K × Shown K) × Option Request × (Kits.Proof.Links K ⊕ (Option (Kits.Proof.Links K) × Keyed.Proof)))
    {Rel : Relation Key R.Rows K.Safeguards Request Unit} (right : ∀ name r s w tag sealed (x : Request), let kit := (key name).1.1; let m := (((key name).1.2, tag), sealed); let prompt := (key name).2 :: x.words
      Paired kit r w → Valid kit m w prompt x.reply → (∀ bits ∈ x.bits, IsVerdict kit m w (K.safeguard s kit) prompt x.reply bits) → Rel.holds name r s x)
    (sub : ∀ hash, ∀ z ∈ event hash, let h := endRule.on hash; let x := told z.2; let y := made z.1.1; let u := own' z.1.1 x.1; let c := digests (cm z.1.1) (cm' z.1.1)
      let keys : Outers.Held K × Outers.Held K := (fun kit => ((Y.outer kit).keys (y kit)).1, fun kit => ((Y.outer kit).keys (y kit)).2)
      ((∀ kit, (Y.outer kit).Honest h (y kit) ∧ Check.at h (takes kit (y kit)) = some ()) ∧ Check.at h ((Y.outer (key x.1).1.1).inner.take ((key x.1).1.2, u.tag) u.sealed) = some ()) ∧
      ((R.PassesOnce compare h y (cm z.1.1) x.2.1.1 ∧ Check.at h (Outers.checkSafeguards keys.2 (cm' z.1.1).2 x.2.1.2.2) = some ()) ∧
        Outers.Proof.lastStep Y h keys (key x.1, u.tag, u.sealed) (cm z.1.1).2 (cm' z.1.1).2 x.2.2.1 x.2.2.2 = true) ∧
      ¬∃ r ∈ rows c.1 z.1.2, ∃ s ∈ safeguards c.2.2 z.1.2, Rel.withLinks.holds x.1 r s x.2.2.1) : chanceOf ≤ ε (a + b) + ε' (a + b) := by
  let Fails (c : (D × St) × QueryLog) (y : K.Kit × Bool) : Prop := bif y.2 then e' y.1 ((cm' c.1).2 (K.leader y.1)).1 c.2 = none else e y.1 ((cm c.1).2 y.1).1 c.2 = none
  let sent (c : (D × St) × QueryLog) (z : Answer) : Σ kit, ((Bool → Paths.Indexed Y.Tag) × Bool × Bytes) ⊕ Asked (Y.Named kit) := let x := told z
    if ∃ y, Fails c y then let y := Classical.epsilon (Fails c); ⟨y.1, .inl (made c.1 y.1, y.2, bif y.2 then ((cm' c.1).2 y.1).2 ++ x.2.1.2.2 y.1 else ((cm c.1).2 y.1).2 ++ x.2.1.1.2 y.1)⟩ else
      let kit := (key x.1).1.1; let u := own' c.1 x.1
      ⟨kit, .inr (askedOf ((((key x.1).1.2, u.tag), (Y.outer kit).pack (key x.1).1.2 u.sealed (made c.1 kit)), (key x.1).2) ((cm c.1).2 kit, x.2.1.1.2 kit) ((cm' c.1).2 kit, x.2.1.2.2 kit) (x.2.2.1.getD ⟨[], [], none⟩) (Sound.given (Kits.Proof.narrow kit x.2.2.2)))⟩
  refine (GameOn.rare game few few' (fun c => digests (cm c) (cm' c)) sent).either
    (GameOn.rare twins few few' (fun c => digests (cm c) (cm' c)) fun c z => let kit := (key (told z).1).1.1
      (kit, R.given (cm c.1) (told z).2.1.1 kit, (made c.1 kit false).tag, (made c.1 kit false).sealed)) fun hash ⟨c, z⟩ m tied => ?_
  obtain ⟨⟨ok, took⟩, ⟨⟨once, once'⟩, last⟩, wrong⟩ := sub hash _ m
  replace once := Proof.modelOnce_iff.1 once; replace once' := Outers.Proof.safeguards_iff.1 once'
  replace tied := not_not.1 (not_and.1 tied ((evaluate_underRule ..).trans (once _).2))
  replace once kit := (once kit).1
  simp only [evaluate_underRule]
  generalize HashRule.on endRule hash = h at ok took once once' last
  let Lost (x : Σ kit, ((Bool → Paths.Indexed Y.Tag) × Bool × Bytes) ⊕ Asked (Y.Named kit)) := let d := own (digests (cm c.1) (cm' c.1)) x.1
    lost (e x.1) (e' x.1) (Valid x.1) (IsVerdict x.1) d c.2 (x.2.map (·.2) id) ((Y.answer takes x.1 d x.2).evaluate h)
  change Lost (sent c z)
  by_cases some : ∃ y, Fails c y
  · refine (congrArg Lost (if_pos some)).mpr ?_
    have no := Classical.epsilon_spec some
    dsimp only
    generalize Classical.epsilon (Fails c) = y at no
    obtain ⟨kit, _ | _⟩ := y
    · exact ⟨Outers.Proof.alone_yes (ok kit).2 (Once.Proof.loneFile (once kit)), no⟩
    · exact ⟨Outers.Proof.alone_yes (ok kit).2 (by have := Once.Proof.loneFile (once' kit).2; rwa [(once' kit).1] at this), no⟩
  obtain ⟨w, u⟩ := Option.ne_none_iff_exists'.1 fun no => some ⟨((key (told z).1).1.1, false), no⟩
  obtain ⟨r, found, paired⟩ := tied w u
  obtain ⟨s, v, all'⟩ := joins.allSafeguards (fun j => ((cm' c.1).2 (K.keeper j)).1) c.2 fun kit no => some ⟨(kit, true), no⟩
  refine (congrArg Lost (if_neg some)).mpr ?_
  dsimp only at took once once' last wrong u paired ⊢
  generalize told z = x at took once once' last wrong w u paired ⊢
  obtain ⟨name, ⟨π, π'⟩, _ | q, proof⟩ := x; · exact (wrong ⟨r, found, s, v, nofun⟩).elim
  let kit := (key name).1.1
  have k := Outers.Proof.asked_bad (takes := takes) (e := e) (e' := e') (Valid := Valid) (IsVerdict := IsVerdict) (log := c.2) (seals := made c.1 kit) (r := q) (π := Kits.Proof.narrow kit proof) (scoreClass := (key name).2) (has kit)
    (model := ((cm c.1).2 kit, π.2 kit)) (safeguard := ((cm' c.1).2 kit, π'.2 kit)) ((ok kit).1.own (_, _) _ took) ⟨once kit, (once' kit).2⟩ took (Outers.Proof.lastStep_at last) fun ⟨w', a', s', b', x, y⟩ => by
    dsimp only at a' b'; rw [(once' kit).1] at b'; cases a'.symm.trans u; cases b'.symm.trans (all' kit)
    exact wrong ⟨r, found, s, v, by rintro _ ⟨⟩; exact right _ _ _ _ _ _ _ paired x y⟩
  dsimp only at k; rw [(once' kit).1] at k; exact k
end
variable (honest : Y.Honest takes) (game : Y.GameAt takes e e' Valid IsVerdict own ((Once.both index Y.make).underRule endRule) ε)
  (twins : R.TwinGameOnce compare e rows Paired ((Once.both index Y.make).underRule endRule) ε') (both : ∀ q, ε q + ε' q ≤ δ q)
include honest in
theorem Proof.takenOnce {hash} {made : (Key → Paths.Indexed Y.Tag) × Y.Made} (m : made = (Once.both index Y.make).evaluate (endRule.on hash)) (kit) :
    (Y.outer kit).Honest (endRule.on hash) (made.2 kit) ∧ Check.at (endRule.on hash) (takes kit (made.2 kit)) = some () := by
  rw [m, Once.Proof.both_eq]; dsimp only; rw [Outers.Proof.making_eq]; exact honest ..
include joins honest game twins both
/-- **Binding, after the indexers.** -/
theorem boundOnce (opened : K.Opened e e' ((Once.both index Y.make).underRule endRule) δ) (root : R.Opened rows ((Once.both index Y.make).underRule endRule) δ) : let O := ahead compare P key index
    Binding O.linking.argument (O.linking.extractor (O.extractor (extractor _ Y.seals key index rows safeguards))) fun a b => δ (a + b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Indexed.Proof.cheats_of Proof.indexOnce_eq (fun hash _ _ _ _ => run_decides ..) fun a b St committer prover few few' => le_trans ?_ (both _)
    exact noRowsOnce game twins (committer := committer) (prover := fun c => prover c.2.2) few (fun c => few' c.2.2) (·.1) (·.2.1) (·.2.2.1.2) id fun _ _ m => ⟨(Proof.takenOnce honest m.1 0).2, isSome_unit.1 m.2.1, m.2.2⟩
  · refine Indexed.Proof.cheats_of Proof.indexOnce_eq (fun hash _ _ _ _ => run_decides ..) fun a b St committer prover few few' => le_trans ?_ (le_self_add.trans (both _))
    exact noSafeguardsOnce joins game (committer := committer) (prover := fun c => prover c.2.2) few (fun c => few' c.2.2) (·.1) (·.2.1) (·.2.2.1.2) id fun _ _ m => ⟨(Proof.takenOnce honest m.1 · |>.2), isSome_unit.1 m.2.1, m.2.2⟩
  · refine Indexed.Proof.cheats_of Proof.indexOnce_eq (tells := fun hash _ told _ x => (R.commit x.1 x.2).evaluate hash = told.1.1) (fun hash _ _ _ _ => ?_) fun a b St committer prover few few' => ?_
    · refine (CommitAndProve.run_bind ..).trans ?_
      rw [RandomizedOracleAlgorithm.run_toCommitAndProve, through_run_step, PMF.pure_bind]; rfl
    exact (GameOn.rare root (committer := committer) (prover := fun c => prover c.2.2) few (fun c => few' c.2.2) (·.1.1.1) fun _ x => x).sub fun _ _ m => ⟨of_decide_eq_true m.2.1, m.2.2⟩
  · refine Indexed.Proof.cheats_of Proof.indexOnce_eq (fun hash _ _ _ _ => run_decides ..) fun a b St committer prover few few' => ?_
    exact otherSafeguards joins (pre := (Once.both index Y.make).underRule endRule) (committer := committer) (prover := fun c => prover c.2.2) few (fun c => few' c.2.2) (·.1.2) (·.2.1.2) opened id fun _ _ m => m.2
/-- **Soundness with links, under the indexers' seals.** What is right for weights that are paired with the rows holds of the rows. -/
theorem soundOnce (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit))
    (taken : ∀ hash name, let made := index.evaluate hash name; Check.at hash ((Y.outer (key name).1.1).inner.take ((key name).1.2, made.tag) made.sealed) = some ())
    {Rel : Relation Key R.Rows K.Safeguards Request Unit} (right : ∀ name r s w tag sealed (x : Request), let kit := (key name).1.1; let m := (((key name).1.2, tag), sealed); let prompt := (key name).2 :: x.words
      Paired kit r w → Valid kit m w prompt x.reply → (∀ bits ∈ x.bits, IsVerdict kit m w (K.safeguard s kit) prompt x.reply bits) → Rel.holds name r s x) : let O := ahead compare P key index
    Soundness Rel.withLinks O.linking.argument (O.linking.extractor (O.extractor (extractor _ Y.seals key index rows safeguards))) fun a b => δ (a + b) := by
  refine Indexed.Proof.cheats_of Proof.indexOnce_eq (fun hash _ _ _ _ => run_acceptsAll hash (run_decides ..) (run_decides ..) (Proof.run_verifyOnce ..)) fun a b St committer prover few few' => le_trans ?_ (both _)
  refine seldomOnce (key := key) joins game twins (committer := committer) (prover := fun c => prover c.2.2) few (fun c => few' c.2.2) (·.1) (·.2.1) (·.2.2.1.2) has (·.2.2.1.1) id right ?_
  rintro hash ⟨⟨⟨cm, cm', made, st⟩, log⟩, name, ⟨π, π'⟩, request, proof⟩ ⟨m, yes, wrong⟩
  simp only [Bool.and_eq_true, isSome_unit] at yes
  have ok := Proof.takenOnce honest m
  obtain rfl : made = _ := m.trans (Once.Proof.both_eq ..)
  exact ⟨⟨ok, taken _ name⟩, yes, wrong⟩
end KL.Keyed.Kits.Root
