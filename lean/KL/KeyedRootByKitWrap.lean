-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootByKitWrap.lean: all four properties of KL/KeyedRootByKit, from the argument whose keys name tags and from the pinned argument whose links renew all kits. After KL/KeyedGKitsWrap, KeyedOnceRootWrap and KeyedGRootServes. -/
import KL.KeyedRootByKit
import KL.KeyedGKitsWrap
import KL.KeyedGKitsServes
import KL.KeyedGByKeyCore
import KL.KeyedGRootServes
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob PrCoins)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof.Sound Indexed.Proof
local notation "Det" => DeterministicOracleAlgorithm
local notation "Yes" => CommitAndProve.Preprocessing.Passes
namespace Pins.ByKey
variable {Key Model Safeguards Request Shown Group : Type} {A : Argument 256 Key Model Safeguards Request} {L : Linking A} (P : Pins L) (M : LinkingByKey A Group) (read : M.Link × M.LinkProof → P.Link) (group : Key → Group)
def relays : Relays (M.argument group) ((P.byKey M read).argument group) where
  keys below := Argument.Keys.withGroups (A := P.argument) group (P.keys (CommitAndProve.Preprocessing.Proof.ByKey.downKeys group M below))
  published := P.published
  proof p name := Sum.map (·, ()) (Prod.map (Option.map (·, ())) (P.brought name p, ·))
  state p s := (fun g => (s.1 g).map (·, ()), p, s.2)
variable {P M read group}
theorem more {α : Type} {one other : DecidableEq Group} (l : Group → List α) (k a) : @Function.update _ (fun _ => List (α × Unit)) one (fun j => (l j).map (·, ())) k ((a, ()) :: (l k).map (·, ())) = fun j => (@Function.update _ (fun _ => List α) other l k (a :: l k) j).map (·, ()) :=
  funext fun j => by by_cases e : j = k <;> simp [e]
theorem runs {f} {names : A.Keys} (named : A.index.run f = .pure (some names)) : (relays P M read group).Runs f (names.withGroups group) := by
  refine ⟨?_, ?_, fun model guard => ?_, fun p s name request => ?_⟩
  iterate 2 · simp only [LinkingByKey.argument, argument, CommitAndProve.run_bind, named, PMF.pure_bind, OracleAlgorithm.run]; rfl
  · simp only [Argument.commits, LinkingByKey.argument, argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
  cases request <;> simp only [relays, LinkingByKey.argument, byKey, argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, List.length_map, List.head?_map]
  exacts [congrArg _ (funext fun _ => congrArg (fun l => PMF.pure (_, l, _)) (more ..)), rfl]
def simulates (S : M.Simulator Shown) : (relays P M read group).Simulates (S.linked group) ((P.simulatorByKey read S).linked group) where
  state p s := (fun g => (s.1 g).map (·, ()), p, s.2)
  start := by
    simp only [LinkingByKey.Simulator.linked, simulatorByKey, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun | none => rfl | some _ => rfl)
  answer _ _ _ := by simp only [LinkingByKey.Simulator.linked, simulatorByKey, PMF.map_comp]; rfl
  prove _ _ x shown := by
    obtain ⟨_, _ | _⟩ := x <;> cases shown <;> simp only [LinkingByKey.Simulator.linked, simulatorByKey, PMF.map_comp]
    iterate 3 exact congrArg (PMF.map · _) (funext fun _ => Prod.ext rfl (Prod.ext (more ..) rfl))
    exact congrArg (PMF.map · _) (funext fun _ => Prod.ext (congrArg (fun l => Sum.inr (l, _)) List.head?_map) rfl)
variable {R : Relation Key Model Safeguards (Option Request) (Option Shown)} {budget}
theorem completeness {α} (below : Completeness R (M.argument group) budget α)
    (opens : (∀ key c, A.opensModel key (P.asModel (P.ofModel c)) = A.opensModel key c) ∧ ∀ key c, A.opensSafeguards key (P.asSafeguards (P.ofSafeguards c)) = A.opensSafeguards key c)
    (passes : ∀ f, ∃ names, A.index.run f = .pure (some names) ∧ ∀ p : A.Published, let h := endRule.on f; let c := P.ofModel p.1.1; let c' := P.ofSafeguards p.2.1
      Yes f (A.verifyModel names.1.1 p.1.1 p.1.2) → Yes f (A.verifySafeguards names.1.2 p.2.1 p.2.2) →
      (Check.at h (P.checkModel names.1.1 c (P.showModel p.1)) = some () ∧ Check.at h (P.checkSafeguards names.1.2 c' (P.showSafeguards p.2)) = some ()) ∧
      ∀ name request link π, Yes f ((M.argument group).verify ((names.1, group name), (names.2 name).2) p.1.1 p.2.1 (some request) (.inr (link, π))) →
        Check.at h (P.check (P.key names name) c c' (P.brought name p) (link.map read) request π) = some ()) : Completeness R ((P.byKey M read).argument group) budget α := by
  refine Relays.completeness (X := relays P M read group) below fun f => ?_
  obtain ⟨names, k, passes⟩ := passes f
  refine ⟨_, runs k, fun model guard => ?_, fun p => ?_⟩
  · simp only [Argument.opens, LinkingByKey.argument, argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, opens.1, opens.2]; rfl
  intro q keys a b
  obtain ⟨u, v⟩ := passes p a b
  refine ⟨⟨CommitKeys.decides_iff.2 u.1, CommitKeys.decides_iff.2 u.2⟩, fun name request π yes => ?_⟩
  match request, π, yes with
  | none, .inl _, _ => exact (passes_iff rfl).2 rfl
  | some _, .inr (none, _), yes => exact CommitKeys.decides_iff.2 (v _ _ _ _ yes)
  | some _, .inr (some _, _), yes =>
    refine (passes_iff ?_).2 (isSome_unit.2 (v _ _ _ _ yes))
    refine (CommitAndProve.run_bind ..).trans ((PMF.pure_bind ..).trans ?_)
    exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans (PMF.pure_bind ..))
  | none, .inr _, yes | some _, .inl _, yes => exact (never_yes yes).elim
/-- One group's link, as a link of all. -/
def spread (all : M.Link × M.LinkProof → L.Link × L.LinkProof) {C : Type} (x : Key × C × Option Request × ((P.byKey M read).argument group).Proof) : Key × C × Option Request × P.linking.argument.Proof :=
  (x.1, x.2.1, x.2.2.1, Sum.map (Prod.map all id) (Prod.map (Option.map (Prod.map all id)) id) x.2.2.2)
theorem accepts {all} (same : ∀ key l, P.link key (all l) = read l) (keys : P.argument.Keys) (c c' x) :
    P.linking.argument.acceptsAll keys.withCommitKeys c c' (spread all x) = ((P.byKey M read).argument group).acceptsAll (keys.withGroups group) c c' x := by
  obtain ⟨key, p, _ | r, _ | ⟨_ | _, _⟩⟩ := x <;> first | rfl | (simp only [Argument.acceptsAll, Linking.argument, LinkingByKey.argument, spread, linking, byKey, Sum.map_inr, Prod.map, Option.map_some, same]; rfl)
theorem soundness {all : M.Link × M.LinkProof → L.Link × L.LinkProof} (same : ∀ key l, P.link key (all l) = read l) {E ε} (below : Soundness R P.linking.argument (P.linking.extractor E) ε) : Soundness R ((P.byKey M read).argument group) ((P.byKey M read).extractor group E) ε :=
  (CommitAndProve.Preprocessing.Proof.ByKey.cheats_iff ..).2 (CommitAndProve.Preprocessing.Proof.cheats_map (A := P.argument) (spread all) (accepts same) (fun _ _ _ => id) (CommitAndProve.Preprocessing.Proof.cheats_of_linked _ below :))
end Pins.ByKey
namespace Kits.Root.ByKit
open Seals.ByKit (heads heads_link budget budgetBelow)
open Seals.Proof (Brief)
section
variable {K : Kits} {T : K.Root} {X : K.Seals} {provider : T.Provider} {Key : Type} {key : Key → X.Place × ℕ} {index : Det (Key → Paths.Indexed X.Tag)}
variable (X provider key) in
abbrev below := (byKit provider (X.names key)).argument fun name => (X.names key name).1.1
variable (X provider key index) in
abbrev above (rule) := (sealedByKit provider X key index rule).argument fun name => (key name).1.1
def kits (files : (Told K × Shown K) × Told K × Shown K) := ((files.1.1.2, files.1.2.2), files.2.1.2, files.2.2.2)
variable (provider key) in
def wraps {rule first each} (brief : Brief X index rule first each) (turns : ℕ) : Wraps (below X provider key) (above X provider key index rule) where
  Held := Key → Paths.Indexed X.Tag
  names := Argument.Keys.withGroups (A := argument provider (X.names key)) _ (((), ()), fun name => (X.names key name, X.names key name))
  index := index.underRule rule
  keys made := (Root.Proof.keys X provider key index rule made).withGroups _
  published := id
  up all name := (name, (all.2 name).1.2.2.tag)
  down := Prod.fst
  paste start x := fun
    | .inl link => .done (.inl link)
    | .inr (link, proof) => let pk := (start.1.2 x.1).1.2
      ((X.pasted pk.1.1 pk.2 (heads (kits start.2) fun _ => link) proof).underRule rule).bind fun proof => .done (.inr (link, proof))
  state _ files st := (st.1, heads (kits files) fun kit => (st.1 kit).head?, st.2)
  first := first
  each := each
  turns := turns
  named := rfl
  indexed := by rw [alg_eq]; exact CommitAndProve.Preprocessing.Proof.bind_assoc ..
  same _ _ := rfl
  few := ⟨few_of brief.index, fun | _, _, .inl _ => trivial | _, _, .inr _ => few_of (Q := Any) (FewAlg.bind (brief.paste ..) (fun _ _ => trivial) le_rfl)⟩
  commits f made model guard := by
    simp only [Argument.commits, LinkingByKey.argument, sealedBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    rfl
  proves f made files st name request := by
    cases request
    · simp only [LinkingByKey.argument, sealedByKit, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
      exact congrArg₂ _ rfl (funext fun out => congrArg (fun h => PMF.pure (_, _, h, _)) (heads_link (kits files) st.1 _ (out.1, out.2.1)))
    · simp only [LinkingByKey.argument, sealedBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading,
        through_evaluate_bind, evaluate_underRule]
      rfl
variable {rule : HashRule} {first each turns : ℕ} {links N : K.Kit → ℕ} (brief : Brief X index rule first each) {R : Relation (Key × X.Tag) T.Rows K.Safeguards Request Unit} {R' : Relation Key T.Rows K.Safeguards Request Unit}
theorem carries (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name) :
    (wraps provider key brief turns).Carries R.withLinks R'.withLinks (budgetBelow X key turns links N) (budget key turns links N) := by
  refine ⟨fun all name w s r right r' m => (congrFun₃ (same ..).1 ..).mpr (right r' m), fun all name r taken r' m => (congrFun (same ..).2 _).mpr (taken r' m), fun _ _ _ _ _ => rfl, fun all served x serves => ?_⟩
  obtain ⟨_, request⟩ := x
  simp only [byGroup, renewing, List.filter_map, List.length_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def, Prod.map_snd, Prod.map_fst, id] at serves ⊢
  exact ⟨serves, serves.1⟩
def simulates (brief : Brief X index plainly first each) (S : (byKit provider (X.names key)).Simulator Unit) :
    (wraps provider key brief turns).Simulates (S.linked _) ((simulatorByKit provider X key index S).linked _) where
  state made files st := (st.1, made, heads (kits files) fun kit => (st.1 kit).head?, st.2)
  start := by
    have k s := on_map (answer := S.answer) (answer' := (S.linked fun name => (X.names key name).1.1).answer) (fun _ => [], ·) (fun _ _ => rfl) id index s
    simp only [id, bind_done] at k
    simp only [LinkingByKey.Simulator.linked, simulatorByKit, wraps, plainly_eq, PMF.map_bind, PMF.bind_map, Function.comp_def] at k ⊢
    refine congrArg _ (funext fun | none => PMF.pure_map .. | some _ => ?_)
    simp only [Option.map_some, Option.elim_some, k, PMF.map_comp]; rfl
  answer _ _ _ _ := by simp only [LinkingByKey.Simulator.linked, simulatorByKit, PMF.map_comp]; rfl
  prove made files st x shown := by
    have (d : Det Keyed.Proof) (s l) := on_map (answer := S.answer) (answer' := (S.linked fun name => (X.names key name).1.1).answer) (st.1, ·) (fun _ _ => rfl) (fun proof => (.inr (l, proof) : Link ⊕ (Option Link × Keyed.Proof))) d s
    obtain ⟨name, _ | request⟩ := x <;> cases shown <;>
      simp only [LinkingByKey.Simulator.linked, simulatorByKit, wraps, plainly_eq, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, Wrap.on, PMF.pure_map] at this ⊢
    iterate 3 exact congrArg (PMF.map · _) (funext fun out => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext (heads_link (kits files) st.1 _ out.1) rfl))))
    refine congrArg _ (funext fun o => ?_)
    erw [this, PMF.map_comp]; rfl
theorem real_same (brief : Brief X index rule first each) {first' each'} (brief' : Brief X index endRule first' each') {h} (e : rule.on h = endRule.on h) (model guard V Z) :
    (realExp (above X provider key index endRule) model guard V Z).run h = (realExp (above X provider key index rule) model guard V Z).run h := by
  have v : (wraps provider key brief' 0).index.evaluate h = (wraps provider key brief 0).index.evaluate h := (evaluate_underRule ..).trans ((congrArg (index.evaluate ·) e.symm).trans (evaluate_underRule ..).symm)
  rw [Wraps.real_run (Wraps.index_run (X := wraps provider key brief 0) h), Wraps.real_run (Wraps.index_run (X := wraps provider key brief' 0) h), v]
  let A r := above X provider key index r
  have k (all : (A rule).Keys) : (fun s (x : Key × Option Request) => ((A endRule).prove (all.2 x.1).1 s x.2).run h) = fun s x => ((A rule).prove (all.2 x.1).1 s x.2).run h := by
    funext st ⟨name, request⟩; cases request; · rfl
    simp only [A, LinkingByKey.argument, sealedBy, CommitAndProve.run_bind, run_reading, e]; rfl
  exact congrArg (PMF.bind _) (funext fun o => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ o.2) (k _)))
variable (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name) (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (X.pasted place made heads proof) each Any)
include same short
omit brief
theorem completeness (honest : ∀ h name, (X.sealing (key name).1.1).Honest h (index.evaluate h name) (key name).1.2) {α} (complete : Completeness R.withLinks (below X provider key) (budgetBelow X key turns links N) α) :
    Completeness R'.withLinks (above X provider key index endRule) (budget key turns links N) α := by
  have brief : Brief X index endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  refine (wraps provider key brief turns).completeness (carries brief same) complete (fun f made model guard => ?_) fun f files => ⟨id, id, fun name request π => ?_⟩
  · simp only [Argument.opens, LinkingByKey.argument, sealedBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  have k := honest (endRule.on f) name; rw [← evaluate_underRule] at k
  have eval {α β : Type} (d : Det α) (g : α → β) : ((d.underRule endRule).bind fun a => .done (g a)).evaluate f = g (d.evaluate (endRule.on f)) := by
    rw [through_evaluate_bind, evaluate_underRule]; rfl
  match request, π with
  | none, .inl _ => exact id
  | some _, .inr (none, _) => exact fun yes => (congrArg (Yes f <| (above X provider key index endRule).verify _ _ _ _ ·) (eval ..)).mpr (CommitKeys.decides_iff.2 (pasted_passes k (CommitKeys.decides_iff.1 yes)))
  | some _, .inr (some _, _) => exact fun yes => (congrArg (Yes f <| (above X provider key index endRule).verify _ _ _ _ ·) (eval ..)).mpr (both_iff.2 ((both_iff.1 yes).imp_right (pasted_passes k)))
  | none, .inr (_, _) | some _, .inl _ => exact fun yes => (never_yes yes).elim
theorem zeroKnowledge {S : (byKit provider (X.names key)).Simulator Unit} {ζ} (hidden : ZeroKnowledge R.withLinks (below X provider key) (budgetBelow X key turns links N) (S.linked _) ζ) :
    ZeroKnowledge R'.withLinks (above X provider key index endRule) (budget key turns links N) ((simulatorByKit provider X key index S).linked _) fun queries => ζ (queries + turns * each + first) + 1 / 2 ^ 250 := by
  have brief : Brief X index plainly first each := ⟨(plainly_eq _).symm ▸ short.1, fun _ _ _ _ => (plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  have brief' : Brief X index endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  obtain ⟨near, once⟩ := (wraps provider key brief turns).zeroKnowledge (carries brief same) (simulates brief S) hidden model guard t V Z fair bound
  have ideal : idealExp R'.withLinks (above X provider key index endRule) ((simulatorByKit provider X key index S).linked _) model guard V Z =
      idealExp R'.withLinks (above X provider key index plainly) ((simulatorByKit provider X key index S).linked _) model guard V Z := by
    simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  have real h (e : endRule.on h = h) := real_same (provider := provider) (key := key) brief brief' (h := h) e.symm model guard V Z
  rw [ideal]; refine ⟨iSup_le fun T => ?_, once⟩
  obtain ⟨a, b⟩ := max_le_iff.1 ((le_iSup _ T).trans near)
  refine max_le (tsub_le_iff_right.2 ((rarely real T).trans ?_)) (tsub_le_iff_right.2 ((tsub_le_iff_right.1 b).trans ?_))
  · rw [add_right_comm]; exact add_le_add (tsub_le_iff_right.1 a) le_rfl
  · rw [add_assoc, add_comm (1 / 2 ^ 250)]; exact add_le_add le_rfl (rarely (fun h e => (real h e).symm) T)
end
variable {K : Kits} {Y : K.Outers} {R : K.Root} {compare : Twinned Y} {P : R.Providers Y.Made} {Key : Type} {key : Key → Y.seals.Place × ℕ} {index : Det (Key → Paths.Indexed Y.Tag)} {takes}
  {first each turns : ℕ} {links N : K.Kit → ℕ} {Rel : Relation (Key × Y.Tag) R.Rows K.Safeguards Request Unit} {Rel' : Relation Key R.Rows K.Safeguards Request Unit}
  (same : ∀ name tag, Rel.holds (name, tag) = Rel'.holds name ∧ Rel.takes (name, tag) = Rel'.takes name)
variable (compare P key index) in
abbrev once := (onceByKit compare P key index).argument fun name => (key name).1.1
include same
open Outers.Proof (kept kept_steps) in
set_option maxHeartbeats 800000 in
theorem completeOnce (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (honest : Y.Honest takes) (short : FewAlg index first Any ∧ ∀ x place made heads proof, FewAlg ((Y.heldSeals x).pasted place made heads proof) each Any)
    (indexed : ∀ h name, (Y.outer (key name).1.1).inner.Honest h (index.evaluate h name) (key name).1.2) (opens : ∀ rows guard, CommitAndProve.Pr (openExp (once compare P key index) rows guard) (fun _ => {some false}) ≤ 0)
    (held : ∀ x, Completeness Rel.withLinks (below (Y.heldSeals x) (heldBy compare P x) key) (budgetBelow Y.seals key turns links N) 0) : Completeness Rel'.withLinks (once compare P key index) (budget key turns links N) 0 := by
  refine CommitKeys.ByKey.completeness (fun f => ⟨_, Held.index_run f⟩) opens fun f names e => ?_
  obtain rfl := Option.some.inj (Once.Proof.pure_inj (e.symm.trans (Held.index_run f)))
  let h := endRule.on f; let x := Y.make.evaluate h; let made := index.evaluate h; let X := Y.heldSeals x; let B := heldBy compare P x
  refine ⟨above X B key index endRule, ⟨fun s => .done ((Root.Proof.keys Y.seals _ key index endRule made).withGroups fun name => (key name).1.1, s.2), id, fun st => (st.1, st.2.1, kept x st.2.2)⟩,
    (Root.Proof.keys X B key index endRule made).withGroups fun name => (key name).1.1, ⟨?_, ?_, fun _ => rfl, fun w s => ?_, fun st name request => ?_⟩,
    completeness (X := X) (provider := B) (key := key) same ⟨short.1, short.2 x⟩ (fun h name => (indexed h name).held _) (held x), fun p => ?_⟩
  iterate 2 · simp only [LinkingByKey.argument, CommitAndProve.run_bind, Held.index_run, PMF.pure_bind]; rfl
  · simp only [Argument.commits, LinkingByKey.argument, sealedBy, argument, Kits.argument, Providers.behind, Provider.behind, bind, pure, CommitAndProve.run_bind, OracleAlgorithm.run, Keyed.Proof.Hides.run_ruled, Ride.run_bind, Ride.run_step, RandomizedOracleAlgorithm.run,
      PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
  · cases request
    · simp only [LinkingByKey.argument, sealedByKit, byKit, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
      erw [Outers.ByKit.kept_link (provider := P.kits) _ f x (X.names key) st.2.2, PMF.bind_map]; rfl
    · simp only [LinkingByKey.argument, sealedBy, argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading]
      erw [(kept_steps (provider := P.kits) _ f x (X.names key) st.2.2).1, PMF.bind_map]
      exact congrArg _ (funext fun o => congrArg (fun π => PMF.pure (Sum.inr (_, π), _)) (Once.Proof.pasted_held (has _) _ ..).symm)
  intro q _ keys a b
  have k : keys = commitKeys Y x := through_evaluate_bind ..
  rw [k]
  refine ⟨⟨Held.model_held honest ((passes_iff (run_verifyModel ..)).1 a), Held.safeguards_held has honest (CommitKeys.decides_iff.1 b)⟩, fun name request π => ?_⟩
  let kit := (key name).1.1; let H := Y.held x
  have link (m g : Sealed) (l π : Bytes × Bytes) : (checkOnce ((H.modes kit).model.via (H.modes kit).modelLink) (H.modes kit).randomString 1 (m.1, l.1) π.1 >>= fun _ => checkOnce ((H.part kit).via (H.modes kit).safeguardLink) (H.modes kit).randomString 1 (g.1, l.2) π.2) =
      Once.checkLinks (K.part kit) (((Y.keysOf x).1 kit).1, ((Y.keysOf x).2 kit).1) m g l π := by
    simp only [H, x, Outers.Proof.make_eq]
    exact congrArg₂ (fun (a b : Sealed → Bytes → Check Unit) => a (m.1, l.1) π.1 >>= fun _ => b (g.1, l.2) π.2)
      (Once.Proof.linked_of_direct (honest h kit).1.model (K.modes kit).modelLink) (Once.Proof.linked_of_direct ((honest h kit).1.safeguard _ (has kit)) (K.modes kit).safeguardLink)
  match request, π with
  | none, .inl _ => exact fun yes => CommitKeys.decides_iff.2 ((congrArg (Check.at h) (link ..)).symm.trans (CommitKeys.decides_iff.1 yes))
  | some _, .inr (none, _) => exact fun yes => CommitKeys.decides_iff.2 (Once.Proof.request_held (has _) _ (CommitKeys.decides_iff.1 yes))
  | some _, .inr (some _, _) => exact fun yes => both_iff.2 ((both_iff.1 yes).imp (congrArg (Check.at h) (link ..)).symm.trans (Once.Proof.request_held (has _) _))
  | none, .inr (_, _) | some _, .inl _ => exact fun yes => (never_yes yes).elim
theorem hiddenOnce {n m} (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (Y.seals.pasted place made heads proof) each Any) (makes : FewAlg Y.make n Any)
    (pastes : ∀ kit (made own : Bool → Paths.Indexed Y.Tag), let M := K.modes kit; let keys := (Y.outer kit).keys made
      (∀ c π, FewAlg (Once.pasted M.model M.randomString (keys.1, own false) c π) m Any) ∧ ∀ c π, FewAlg (Once.pasted (K.part kit) M.randomString (keys.2, own true) c π) m Any) {ζ}
    {S : (byKit (P.behind Y.make) (Y.seals.names key)).Simulator Unit} (hidden : ZeroKnowledge Rel.withLinks (below Y.seals (P.behind Y.make) key) (budgetBelow Y.seals key turns links N) (S.linked _) ζ) :
    ZeroKnowledge Rel'.withLinks (once compare P key index) (budget key turns links N) (((ahead compare P key index).simulatorByKey checkLinkAt (simulatorByKit _ Y.seals key index S)).linked _)
      fun q => ζ (q + (n + 2 * (n + (K.last + 1) * m)) + turns * each + first) + 1 / 2 ^ 250 + 1 / 2 ^ 250 := by
  let O := ahead compare P key index
  have brief : FewAlg O.index n fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) (n + (K.last + 1) * m) Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) (n + (K.last + 1) * m) Any :=
    FewAlg.bind makes (fun x _ => ⟨fun _ _ => FewAlg.bind makes (fun y _ => FewAlg.bind (Each.few fun kit => (pastes kit (x kit) (y kit)).1 ..) (fun _ _ => trivial) (by omega)) (Nat.le_add_right ..),
      fun _ _ => FewAlg.bind makes (fun y _ => FewAlg.bind (Each.few fun kit => (pastes kit (x kit) (y kit)).2 ..) (fun _ _ => trivial) (by omega)) (Nat.le_add_right ..)⟩) le_rfl
  exact CommitKeys.ByKey.zeroKnowledge (O := O) (fun h => ⟨_, by simp only [sealedBy, CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind]; rfl⟩) brief (zeroKnowledge same short hidden)
omit same
variable {Q : Relation Key R.Rows K.Safeguards (Option Request) (Option Unit)} {bound : Budget Key (Option Request)} {rows safeguards} {S : (byKit (P.behind Y.make) (Y.seals.names key)).Simulator Unit}
open Outers.Own (modelDigest masterDigest modelOf safeguardOf checkModelAt checkSafeguardAt)
open Outers.Own.Proof (eachGiven_iff checkAt_iff master_ofFn cut_joined)
theorem pinnedComplete (keeps : ∀ master, K.guardOf (K.keeper master) = master) {α} (below : Completeness Q (once compare P key index) bound α) :
    Completeness Q ((pinnedByKit compare P key index rows safeguards S).linking.argument fun name => (key name).1.1) bound α := by
  refine Pins.ByKey.completeness below ⟨fun _ _ => rfl, fun _ c => ?_⟩ fun f => ⟨_, Served.steady f, fun p => ?_⟩
  · simp only [pins, CommitKeys.argument, sealedBy, argument, Kits.argument, master_ofFn, keeps]
  intro h c c' a b
  replace a := Root.Proof.modelOnce_iff.1 (CommitKeys.decides_iff.1 a); replace b := Outers.Proof.safeguards_iff.1 (CommitKeys.decides_iff.1 b)
  have e kit : modelOf kit [(p.1.1.2 kit).1] ((p.1.1.2 kit).2 ++ p.1.2.2 kit) = (p.1.1.2 kit, p.1.2.2 kit) := cut_joined rfl (Once.Proof.under_iff.1 (a kit).1).1.2
  have d kit : masterDigest c' (K.guardOf kit) = (p.2.1.2 kit).1 := (congrFun (master_ofFn _) _).trans (b kit).1.symm
  have e' kit : safeguardOf kit c' ((p.2.1.2 kit).2 ++ p.2.2.2 kit) = (p.2.1.2 kit, p.2.2.2 kit) := cut_joined (d kit).symm (Once.Proof.under_iff.1 (b kit).2).1.2
  have u kit ck (k : Check.at h (Once.checkUnder (K.modes kit).model (K.modes kit).randomString ck (p.1.1.2 kit) (p.1.2.2 kit)) = some ()) : Check.at h (checkModelAt kit ck [(p.1.1.2 kit).1] ((p.1.1.2 kit).2 ++ p.1.2.2 kit)) = some () := by
    rw [checkModelAt, e]; exact k
  have v kit ck (k : Check.at h (Once.checkUnder (K.part kit) (K.modes kit).randomString ck (p.2.1.2 kit) (p.2.2.2 kit)) = some ()) : Check.at h (checkSafeguardAt kit ck c' ((p.2.1.2 kit).2 ++ p.2.2.2 kit)) = some () := by
    rw [checkSafeguardAt, e']; exact k
  refine ⟨⟨eachGiven_iff.2 ⟨⟨0, rfl⟩, by rintro kit _ ⟨⟩; exact Served.guarded (a kit).2 (u kit _ (a kit).1)⟩, eachGiven_iff.2 ⟨⟨0, rfl⟩, by rintro kit _ ⟨⟩; exact v kit _ (b kit).2⟩⟩, fun name request link π yes => ?_⟩
  let kit := (key name).1.1
  refine Served.guarded (a kit).2 ((Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨(), ?_, checkAt_iff.2 ⟨⟨u _ _ (a kit).1, v _ _ (b kit).2⟩, ?_⟩⟩))
  · obtain _ | l := link; · rfl
    have := (both_iff.1 yes).1
    erw [Option.map_some, Option.elim_some, d]; exact this
  · erw [e, e']; cases link; exacts [CommitKeys.decides_iff.1 yes, (both_iff.1 yes).2]
theorem pinnedHidden {ζ} (below : ZeroKnowledge Q (once compare P key index) bound (((ahead compare P key index).simulatorByKey checkLinkAt (simulatorByKit _ Y.seals key index S)).linked _) ζ) : let X := pinnedByKit compare P key index rows safeguards S
    ZeroKnowledge Q (X.linking.argument fun name => (key name).1.1) bound (X.simulator.linked _) ζ := Relays.zeroKnowledge (fun f => ⟨_, Pins.ByKey.runs (Served.steady f)⟩) (Pins.ByKey.simulates _) below
theorem pinnedSound {inner count ε} : let W := namedPinned compare P key index rows safeguards inner count; let X := pinnedByKit compare P key index rows safeguards S
    Soundness Q W.linking.argument (W.linking.extractor W.extractor) ε → Soundness Q (X.linking.argument fun name => (key name).1.1) (X.linking.extractor _ X.extractor) ε :=
  Pins.ByKey.soundness (P := pins compare P key index) (all := fun l => (fun _ => l.1, fun _ => l.2)) fun _ _ => rfl
end Kits.Root.ByKit
end KL.Keyed
