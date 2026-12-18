-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGKitsWrap.lean: completeness and zero knowledge with links by kit, through the indexer of batches and the commit keys. After KL/KeyedKitsWrap, KL/OnceKeys and KL/KeyedOnceKitsWrap. -/
import KL.KeyedGKitsSound
import KL.KeyedOnceKitsWrap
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
theorem both_iff {f} {c d : Check Unit} : Yes f ((decides c).bind fun a => (decides d).bind fun b => .pure (a && b)) ↔ Check.at (endRule.on f) c = some () ∧ Check.at (endRule.on f) d = some () := by
  refine (passes_iff ((CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans ((PMF.pure_bind ..).trans
    ((CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans (PMF.pure_bind ..))))))).trans ?_
  rw [Bool.and_eq_true, isSome_unit, isSome_unit]
theorem never_yes {f} : ¬Yes f (.pure false : OracleAlgorithm 256 Bool) := fun yes => nomatch (passes_iff (b := false) rfl).1 yes
namespace Kits.Seals.ByKit
variable {K : Kits} {X : K.Seals} {provider : K.Provider} {Key : Type} {key : Key → X.Place × ℕ} {index : Det (Key → Paths.Indexed X.Tag)}
variable (X provider key) in
abbrev below := (Kits.byKit provider (X.names key)).argument fun name => (X.names key name).1.1
variable (X provider key index) in
abbrev above (rule) := (X.byKit provider key index rule).argument fun name => (key name).1.1
def heads (files : ((K.Kit → Sealed) × (K.Kit → Bytes)) × (K.Kit → Sealed) × (K.Kit → Bytes)) (link : K.Kit → Option Link) : Heads K :=
  (fun kit => ((files.1.1 kit).1, (link kit).elim (files.1.1 kit).2 (·.1.1)), fun kit => ((files.2.1 kit).1, (link kit).elim (files.2.1 kit).2 (·.1.2)))
theorem heads_link {inst} (files) (links : K.Kit → List Link) (kit l) : onLinkAt (heads files fun j => (links j).head?) kit l.1 = heads files fun j => (@Function.update _ _ inst links kit (l :: links kit) j).head? := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> by_cases e : j = kit <;> simp [onLinkAt, heads, e]
variable (provider key) in
def wraps {rule first each} (brief : Proof.Brief X index rule first each) (turns : ℕ) : Wraps (below X provider key) (above X provider key index rule) where
  Held := Key → Paths.Indexed X.Tag
  names := (Kits.Proof.keys ..).withGroups _
  index := index.underRule rule
  keys made := (Proof.keys X provider key index rule made).withGroups _
  published := id
  up all name := (name, (all.2 name).1.2.2.tag)
  down := Prod.fst
  paste start x := fun
    | .inl link => .done (.inl link)
    | .inr (link, proof) => let pk := (start.1.2 x.1).1.2
      ((X.pasted pk.1.1 pk.2 (heads start.2 fun _ => link) proof).underRule rule).bind fun proof => .done (.inr (link, proof))
  state _ files st := (st.1, heads files fun kit => (st.1 kit).head?, st.2)
  first := first
  each := each
  turns := turns
  named := rfl
  indexed := by rw [alg_eq]; exact CommitAndProve.Preprocessing.Proof.bind_assoc ..
  same _ _ := rfl
  few := ⟨few_of brief.index, fun | _, _, .inl _ => trivial | _, _, .inr _ => few_of (Q := Any) (FewAlg.bind (brief.paste ..) (fun _ _ => trivial) le_rfl)⟩
  commits f made model guard := by
    simp only [Argument.commits, LinkingByKey.argument, argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    rfl
  proves f made files st name request := by
    cases request
    · simp only [LinkingByKey.argument, byKit, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
      exact congrArg₂ _ rfl (funext fun out => congrArg (fun h => PMF.pure (_, _, h, _)) (heads_link files st.1 _ (out.1, out.2.1)))
    · simp only [LinkingByKey.argument, argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading,
        through_evaluate_bind, evaluate_underRule]
      rfl
variable {rule : HashRule} {first each turns : ℕ} {links N : K.Kit → ℕ} (brief : Proof.Brief X index rule first each) {R : Relation (Key × X.Tag) K.Model K.Safeguards Request Unit} {R' : Relation Key K.Model K.Safeguards Request Unit}
variable (X key links N turns) in
abbrev budgetBelow : Budget (Key × X.Tag) (Option Request) := byGroup (fun name => (X.names key name).1.1) turns fun kit => renewing (links kit) (N kit) turns
variable (key links N turns) in
abbrev budget : Budget Key (Option Request) := byGroup (fun name => (key name).1.1) turns fun kit => renewing (links kit) (N kit) turns
theorem carries (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name) :
    (wraps provider key brief turns).Carries R.withLinks R'.withLinks (budgetBelow X key turns links N) (budget key turns links N) := by
  refine ⟨fun all name w s r right r' m => (congrFun₃ (same ..).1 ..).mpr (right r' m), fun all name r taken r' m => (congrFun (same ..).2 _).mpr (taken r' m), fun _ _ _ _ _ => rfl, fun all served x serves => ?_⟩
  obtain ⟨_, request⟩ := x
  simp only [byGroup, renewing, List.filter_map, List.length_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def, Prod.map_snd, Prod.map_fst, id] at serves ⊢
  exact ⟨serves, serves.1⟩
def simulates (brief : Proof.Brief X index plainly first each) (S : (Kits.byKit provider (X.names key)).Simulator Unit) :
    (wraps provider key brief turns).Simulates (S.linked _) ((X.simulatorByKit provider key index S).linked _) where
  state made files st := (st.1, made, heads files fun kit => (st.1 kit).head?, st.2)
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
    iterate 3 exact congrArg (PMF.map · _) (funext fun out => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext (heads_link files st.1 _ out.1) rfl))))
    refine congrArg _ (funext fun o => ?_)
    erw [this, PMF.map_comp]; rfl
theorem real_same (brief : Proof.Brief X index rule first each) {first' each'} (brief' : Proof.Brief X index endRule first' each') {h} (e : rule.on h = endRule.on h) (model guard V Z) :
    (realExp (above X provider key index endRule) model guard V Z).run h = (realExp (above X provider key index rule) model guard V Z).run h := by
  have v : (wraps provider key brief' 0).index.evaluate h = (wraps provider key brief 0).index.evaluate h := (evaluate_underRule ..).trans ((congrArg (index.evaluate ·) e.symm).trans (evaluate_underRule ..).symm)
  rw [Wraps.real_run (Wraps.index_run (X := wraps provider key brief 0) h), Wraps.real_run (Wraps.index_run (X := wraps provider key brief' 0) h), v]
  let A r := above X provider key index r
  have k (all : (A rule).Keys) : (fun s (x : Key × Option Request) => ((A endRule).prove (all.2 x.1).1 s x.2).run h) = fun s x => ((A rule).prove (all.2 x.1).1 s x.2).run h := by
    funext st ⟨name, request⟩; cases request; · rfl
    simp only [A, LinkingByKey.argument, argumentBy, CommitAndProve.run_bind, run_reading, e]; rfl
  exact congrArg (PMF.bind _) (funext fun o => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ o.2) (k _)))
variable (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name) (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (X.pasted place made heads proof) each Any)
include same short
omit brief
theorem completeness (honest : ∀ h name, (X.sealing (key name).1.1).Honest h (index.evaluate h name) (key name).1.2) {α} (complete : Completeness R.withLinks (below X provider key) (budgetBelow X key turns links N) α) :
    Completeness R'.withLinks (above X provider key index endRule) (budget key turns links N) α := by
  have brief : Proof.Brief X index endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  refine (wraps provider key brief turns).completeness (carries brief same) complete (fun f made model guard => ?_) fun f files => ⟨id, id, fun name request π => ?_⟩
  · simp only [Argument.opens, LinkingByKey.argument, argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  have k := honest (endRule.on f) name; rw [← evaluate_underRule] at k
  have eval {α β : Type} (d : Det α) (g : α → β) : ((d.underRule endRule).bind fun a => .done (g a)).evaluate f = g (d.evaluate (endRule.on f)) := by
    rw [through_evaluate_bind, evaluate_underRule]; rfl
  match request, π with
  | none, .inl _ => exact id
  | some _, .inr (none, _) => exact fun yes => (congrArg (Yes f <| (above X provider key index endRule).verify _ _ _ _ ·) (eval ..)).mpr (CommitKeys.decides_iff.2 (pasted_passes k (CommitKeys.decides_iff.1 yes)))
  | some _, .inr (some _, _) => exact fun yes => (congrArg (Yes f <| (above X provider key index endRule).verify _ _ _ _ ·) (eval ..)).mpr (both_iff.2 ((both_iff.1 yes).imp_right (pasted_passes k)))
  | none, .inr (_, _) | some _, .inl _ => exact fun yes => (never_yes yes).elim
theorem zeroKnowledge {S : (Kits.byKit provider (X.names key)).Simulator Unit} {ζ} (hidden : ZeroKnowledge R.withLinks (below X provider key) (budgetBelow X key turns links N) (S.linked _) ζ) :
    ZeroKnowledge R'.withLinks (above X provider key index endRule) (budget key turns links N) ((X.simulatorByKit provider key index S).linked _) fun queries => ζ (queries + turns * each + first) + 1 / 2 ^ 250 := by
  have brief : Proof.Brief X index plainly first each := ⟨(plainly_eq _).symm ▸ short.1, fun _ _ _ _ => (plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  have brief' : Proof.Brief X index endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  obtain ⟨near, once⟩ := (wraps provider key brief turns).zeroKnowledge (carries brief same) (simulates brief S) hidden model guard t V Z fair bound
  have ideal : idealExp R'.withLinks (above X provider key index endRule) ((X.simulatorByKit provider key index S).linked _) model guard V Z =
      idealExp R'.withLinks (above X provider key index plainly) ((X.simulatorByKit provider key index S).linked _) model guard V Z := by
    simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  have real h (e : endRule.on h = h) := real_same (provider := provider) (key := key) brief brief' (h := h) e.symm model guard V Z
  rw [ideal]; refine ⟨iSup_le fun T => ?_, once⟩
  obtain ⟨a, b⟩ := max_le_iff.1 ((le_iSup _ T).trans near)
  refine max_le (tsub_le_iff_right.2 ((rarely real T).trans ?_)) (tsub_le_iff_right.2 ((tsub_le_iff_right.1 b).trans ?_))
  · rw [add_right_comm]; exact add_le_add (tsub_le_iff_right.1 a) le_rfl
  · rw [add_assoc, add_comm (1 / 2 ^ 250)]; exact add_le_add le_rfl (rarely (fun h e => (real h e).symm) T)
end Kits.Seals.ByKit

namespace CommitKeys.ByKey
variable {Key Model Safeguards Request Shown Group : Type} {A : Argument 256 Key Model Safeguards Request} {L : Linking A} (O : CommitKeys L) (M : LinkingByKey A Group)
  (check : O.ModelKey × O.SafeguardsKey → Group → A.Commitment → A.Commitment → M.Link → M.LinkProof → Check Unit) (group : Key → Group)
def downKeys (keys : (M.argument group).Keys) : A.Keys := (keys.1, fun key => ((keys.2 key).1.2, (keys.2 key).2.2))
def lifts (rule : HashRule) : Lifts (M.argument group) ((O.byKey M check).argument group) where
  opening start := ((O.opening (downKeys M group start.1, start.2)).underRule rule).bind fun r => .done (r.1.withGroups group, r.2)
  proof := id
  state := id
variable {O M check group} {R : Relation Key Model Safeguards (Option Request) (Option Shown)} {budget} {f : Hash} {names : A.Keys}
theorem opening_eq (rule start) : ((lifts O M check group rule).opening start).evaluate f = let h := rule.on f; let made := O.index.evaluate h
    ((O.keys (downKeys M group start.1) made).withGroups group, (start.2.1.1, (O.pasteModel made.1 start.2.1.1 start.2.1.2).evaluate h), start.2.2.1, (O.pasteSafeguards made.2 start.2.2.1 start.2.2.2).evaluate h) := by
  simp only [lifts, through_evaluate_bind, evaluate_underRule, opening, evaluate_bind, evaluate_pure]; rfl
theorem runs {rule : HashRule} (same : rule.on f = endRule.on f) (named : A.index.run f = .pure (some names)) :
    (lifts O M check group rule).Runs f (names.withGroups group) ((O.keys names (O.index.evaluate (endRule.on f))).withGroups group) := by
  refine ⟨?_, ?_, fun p => by rw [opening_eq, same]; rfl, fun model guard => ?_, fun s key request => ?_⟩
  · simp only [LinkingByKey.argument, CommitAndProve.run_bind, named, PMF.pure_bind]; rfl
  · simp only [LinkingByKey.argument, CommitAndProve.run_bind, index_run named, PMF.pure_bind]; rfl
  · simp only [opening_eq, same]
    simp only [Argument.commits, LinkingByKey.argument, argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading]
    rfl
  · exact Eq.trans (by cases request <;> rfl) (PMF.map_id _).symm
def simulates (S : M.Simulator Shown) : (lifts O M check group plainly).Simulates (S.linked group) ((O.simulatorByKey check S).linked group) where
  state := id
  start := by
    have k d s := on_map (answer := S.answer) (answer' := (S.linked group).answer) (fun _ => [], ·) (fun _ _ => rfl) (fun r : O.argument.Keys × O.argument.Published => (r.1.withGroups group, r.2)) d s
    simp only [LinkingByKey.Simulator.linked, simulatorByKey, lifts, plainly_eq, PMF.map_bind, PMF.bind_map, Function.comp_def] at k ⊢
    refine congrArg _ (funext fun | none => PMF.pure_map .. | some _ => ?_)
    simp only [Option.map_some, Option.elim_some, PMF.map_comp]; erw [k, PMF.map_comp]; rfl
  answer _ _ := (PMF.map_id _).symm
  prove _ x shown := Eq.trans (by obtain ⟨_, _ | _⟩ := x <;> cases shown <;> rfl) (PMF.map_id _).symm
variable (steady : ∀ f, ∃ names, A.index.run f = .pure (some names)) {first each : ℕ}
  (short : FewAlg O.index first fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) each Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) each Any)
include steady short in
theorem zeroKnowledge {S : M.Simulator Shown} {ζ} (below : ZeroKnowledge R (M.argument group) budget (S.linked group) ζ) :
    ZeroKnowledge R ((O.byKey M check).argument group) budget ((O.simulatorByKey check S).linked group) fun t => ζ (t + (first + 2 * each)) + 1 / 2 ^ 250 := by
  refine Lifts.zeroKnowledge (X := lifts O M check group plainly) (Good := fun h => endRule.on h = h) (fun _ _ => rarely) (fun f e => let ⟨_, k⟩ := steady f; ⟨_, _, runs e.symm k⟩) (fun start => few_of (Q := Any) ?_) (simulates S) below
  simp only [lifts, plainly_eq]
  exact FewAlg.bind (P := Any) (FewAlg.bind short (fun _ k => FewAlg.bind (k.1 ..) (fun _ _ => FewAlg.bind (k.2 ..) (fun _ _ => trivial) (by omega)) (by omega)) le_self_add) (fun _ _ => trivial) le_rfl
include steady in
theorem completeness {α} (opens : ∀ model guard, CommitAndProve.Pr (openExp ((O.byKey M check).argument group) model guard) (fun _ => {some false}) ≤ α)
    (below : ∀ f (names : A.Keys), A.index.run f = .pure (some names) → ∃ (B : Argument 256 Key Model Safeguards (Option Request)) (Y : Lifts B (M.argument group)) (own : B.Keys), Y.Runs f own (names.withGroups group) ∧ Completeness R B budget α ∧ ∀ p,
      let q := ((Y.opening (own, p)).evaluate f).2; let h := endRule.on f; let made := O.index.evaluate h
      Yes f (B.verifyModel own.1.1 p.1.1 p.1.2) → Yes f (B.verifySafeguards own.1.2 p.2.1 p.2.2) →
      (Check.at h (O.checkModel made.1 q.1.1 ((O.pasteModel made.1 q.1.1 q.1.2).evaluate h)) = some () ∧ Check.at h (O.checkSafeguards made.2 q.2.1 ((O.pasteSafeguards made.2 q.2.1 q.2.2).evaluate h)) = some ()) ∧
      ∀ key request π, Yes f (B.verify (own.2 key).2 p.1.1 p.2.1 request π) → Yes f (((O.byKey M check).argument group).verify (((O.keys names made).withGroups group).2 key).2 q.1.1 q.2.1 request (Y.proof π))) :
    Completeness R ((O.byKey M check).argument group) budget α := by
  refine ⟨opens, fun model guard V Z fair f => ?_⟩
  obtain ⟨names : A.Keys, k⟩ := steady f; obtain ⟨B, Y, own, a, complete, passes⟩ := below f names k
  have b := runs (O := O) (check := check) (group := group) (rule := endRule) rfl k
  let X : Lifts B ((O.byKey M check).argument group) := ⟨fun s => (Y.opening s).bind (lifts O M check group endRule).opening, Y.proof, Y.state⟩
  have e p : (X.opening (own, p)).evaluate f = ((lifts O M check group endRule).opening (names.withGroups group, ((Y.opening (own, p)).evaluate f).2)).evaluate f := by rw [← a.same p]; exact through_evaluate_bind ..
  refine Lifts.serves (X := X) ⟨a.named, b.keyed, fun p => e p ▸ b.same _, fun m g => ?_, fun s key request => (b.proves ..).trans ((PMF.map_id _).trans (a.proves ..))⟩ complete fair fun p => ?_
  · rw [b.commits, a.commits, PMF.map_comp]; exact congrArg (PMF.map · _) (funext fun o => congrArg (·, _) (congrArg Prod.snd (e _).symm))
  · intro q x y; obtain ⟨u, v⟩ := passes p x y
    simp only [q, e, opening_eq]; exact ⟨⟨decides_iff.2 u.1, decides_iff.2 u.2⟩, v⟩
end CommitKeys.ByKey

namespace Kits.Outers.ByKit
open Kits.Outers.Proof (kept kept_steps index_run pasted_held model_held safeguards_held make_eq)
open Seals.ByKit (budget budgetBelow below above)
variable {K : Kits} {Y : K.Outers} {provider : Y.Made → K.Provider} {Key : Type} {key : Key → Y.seals.Place × ℕ} {index : Det (Key → Paths.Indexed Y.Tag)} {takes}
  (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (honest : Y.Honest takes)
theorem kept_link {N : Type} (key : N → K.Place × ℕ) (f x) (key' : N → (Y.held x).Place × ℕ) (st kit n) :
    ((Kits.byKit (Y.serving provider) key).renew ((), ()) kit n (kept x st)).run f = (((Kits.byKit (Y.heldBy x (provider x)) key').renew ((), ()) kit n st).run f).map fun o => (o.1, o.2.1, kept x o.2.2) := by
  have up (s) : (Function.update (fun j => (⟨x, st.state j⟩ : Σ x, ((provider x).service st.model st.safeguards j).State)) kit ⟨x, s⟩) = fun j => ⟨x, Function.update st.state kit s j⟩ := by
    funext j; by_cases e : j = kit
    · subst e; simp only [Function.update_self]
    · simp only [Function.update_of_ne e]
  simp only [Kits.byKit, Provider.behind, LinkingService.behind, heldBy, kept, bind, pure, Keyed.Proof.Hides.run_ruled, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  exact congrArg _ (funext fun z => congrArg (fun s => PMF.pure (_, _, (⟨_, _, _, s, _, _⟩ : (Y.serving provider).State))) (up _))
variable {first each turns : ℕ} {links N : K.Kit → ℕ} {R : Relation (Key × Y.Tag) K.Model K.Safeguards Request Unit} {R' : Relation Key K.Model K.Safeguards Request Unit}
  (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name)
include has honest same in
theorem completeness (short : FewAlg index first Any ∧ ∀ x place made heads proof, FewAlg ((Y.heldSeals x).pasted place made heads proof) each Any)
    (indexed : ∀ h name, (Y.outer (key name).1.1).inner.Honest h (index.evaluate h name) (key name).1.2)
    (opens : ∀ model guard, CommitAndProve.Pr (openExp (linked Y provider key index) model guard) (fun _ => {some false}) ≤ 0)
    (held : ∀ x, Completeness R.withLinks (below (Y.heldSeals x) (Y.heldBy x (provider x)) key) (budgetBelow Y.seals key turns links N) 0) :
    Completeness R'.withLinks (linked Y provider key index) (budget key turns links N) 0 := by
  refine CommitKeys.ByKey.completeness (fun f => ⟨_, index_run f⟩) opens fun f names e => ?_
  obtain rfl := Option.some.inj (Once.Proof.pure_inj (e.symm.trans (index_run f)))
  let h := endRule.on f; let x := Y.make.evaluate h; let made := index.evaluate h; let X := Y.heldSeals x; let P := Y.heldBy x (provider x)
  refine ⟨above X P key index endRule, ⟨fun s => .done ((Seals.Proof.keys Y.seals _ key index endRule made).withGroups fun name => (key name).1.1, s.2), id, fun st => (st.1, st.2.1, kept x st.2.2)⟩,
    (Seals.Proof.keys X P key index endRule made).withGroups fun name => (key name).1.1, ⟨?_, ?_, fun _ => rfl, fun w s => ?_, fun st name request => ?_⟩,
    Seals.ByKit.completeness (X := X) (provider := P) (key := key) same ⟨short.1, short.2 x⟩ (fun h name => (indexed h name).held _) (held x), fun p => ?_⟩
  iterate 2 · simp only [LinkingByKey.argument, CommitAndProve.run_bind, index_run, PMF.pure_bind]; rfl
  · simp only [Argument.commits, LinkingByKey.argument, Seals.argumentBy, Kits.argument, Provider.behind, bind, pure, CommitAndProve.run_bind, OracleAlgorithm.run, Keyed.Proof.Hides.run_ruled, Ride.run_bind, Ride.run_step, RandomizedOracleAlgorithm.run,
      PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
  · cases request
    · simp only [LinkingByKey.argument, Seals.byKit, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
      erw [kept_link _ f x (X.names key) st.2.2, PMF.bind_map]; rfl
    · simp only [LinkingByKey.argument, Seals.argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading, X, pasted_held has]
      erw [(kept_steps _ f x (X.names key) st.2.2).1, PMF.bind_map]
      rfl
  intro q _ keys a b
  have k : keys = Y.keysOf x := through_evaluate_bind ..
  rw [k]
  refine ⟨⟨model_held honest (CommitKeys.decides_iff.1 a), safeguards_held has honest (CommitKeys.decides_iff.1 b)⟩, fun name request π => ?_⟩
  let kit := (key name).1.1; let H := Y.held x
  have link (m g : Sealed) (l π : Bytes × Bytes) : (checkOnce ((H.modes kit).model.via (H.modes kit).modelLink) (H.modes kit).randomString 1 (m.1, l.1) π.1 >>= fun _ => checkOnce ((H.part kit).via (H.modes kit).safeguardLink) (H.modes kit).randomString 1 (g.1, l.2) π.2) =
      Once.checkLinks (K.part kit) (((Y.keysOf x).1 kit).1, ((Y.keysOf x).2 kit).1) m g l π := by
    simp only [H, x, make_eq]
    exact congrArg₂ (fun (a b : Sealed → Bytes → Check Unit) => a (m.1, l.1) π.1 >>= fun _ => b (g.1, l.2) π.2)
      (Once.Proof.linked_of_direct (honest h kit).1.model (K.modes kit).modelLink) (Once.Proof.linked_of_direct ((honest h kit).1.safeguard _ (has kit)) (K.modes kit).safeguardLink)
  match request, π with
  | none, .inl _ => exact fun yes => CommitKeys.decides_iff.2 ((congrArg (Check.at h) (link ..)).symm.trans (CommitKeys.decides_iff.1 yes))
  | some _, .inr (none, _) => exact fun yes => CommitKeys.decides_iff.2 (Once.Proof.request_held (has _) _ (CommitKeys.decides_iff.1 yes))
  | some _, .inr (some _, _) => exact fun yes => both_iff.2 ((both_iff.1 yes).imp (congrArg (Check.at h) (link ..)).symm.trans (Once.Proof.request_held (has _) _))
  | none, .inr (_, _) | some _, .inl _ => exact fun yes => (never_yes yes).elim
include same in
theorem zeroKnowledge {n m} (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (Y.seals.pasted place made heads proof) each Any) (once : FewAlg Y.make n Any)
    (pastes : ∀ made, let O := Y.ahead provider key index; (∀ c π, FewAlg (O.pasteModel (Y.keysOf made).1 c π) m Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards (Y.keysOf made).2 c π) m Any)
    {S : (Kits.byKit (Y.serving provider) (Y.seals.names key)).Simulator Unit} {ζ} (hidden : ZeroKnowledge R.withLinks (below Y.seals (Y.serving provider) key) (budgetBelow Y.seals key turns links N) (S.linked _) ζ) :
    ZeroKnowledge R'.withLinks (linked Y provider key index) (budget key turns links N) (((Y.ahead provider key index).simulatorByKey Y.checkLinkAt (Y.seals.simulatorByKit _ key index S)).linked _)
      fun q => ζ (q + (n + 2 * m) + turns * each + first) + 1 / 2 ^ 250 + 1 / 2 ^ 250 :=
  CommitKeys.ByKey.zeroKnowledge (O := Y.ahead provider key index) (fun f => ⟨_, index_run f⟩) (FewAlg.bind once (fun x _ => pastes x) le_rfl) (Seals.ByKit.zeroKnowledge (X := Y.seals) (key := key) same short hidden)
end Kits.Outers.ByKit
end KL.Keyed
