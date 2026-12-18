-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunKitsKeysWrap.lean: what carries over to other steps of the prover: zero knowledge through indexer and commit keys, games of cheating, and completeness where the steps give nothing new. After KL/KeyedGKitsWrap. -/
import KL.KeyedGRunKitsKeys
import KL.KeyedGRunKitsAny
set_option linter.unusedSectionVars false
noncomputable section
namespace CommitAndProve.Preprocessing
open Wrap
theorem Wrap.loop_within {IVK X Pf : Type} {W W' : World X Pf} {Z : View 256 IVK X Pf → Option X} (Rel : W'.State → W.State → Prop)
    (answer : ∀ s' s q, Rel s' s → ∀ o' ∈ (W'.answer s' q).support, ∃ o ∈ (W.answer s q).support, o.1 = o'.1 ∧ Rel o'.2 o.2)
    (prove : ∀ s' s x, Rel s' s → ∀ o' ∈ (W'.prove s' x).support, ∃ o ∈ (W.prove s x).support, o.1 = o'.1 ∧ Rel o'.2 o.2) :
    ∀ (V : AdvVerifier 256 X Pf) v s' s, Rel s' s → ∀ u ∈ (loop W' Z V v s').support, u ∈ (loop W Z V v s).support
  | .halt, _, _, _, _, _, m => m
  | .query q k, v, s', s, r, u, m => by
    obtain ⟨o', a, m⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨o, b, e, r⟩ := answer _ _ q r o' a
    exact (PMF.mem_support_bind_iff ..).2 ⟨o, b, e ▸ loop_within Rel answer prove _ _ _ _ r u m⟩
  | .sample _ k, v, s', s, r, u, m => by
    obtain ⟨c, a, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact (PMF.mem_support_bind_iff ..).2 ⟨c, a, loop_within Rel answer prove _ _ _ _ r u m⟩
  | .request k, v, s', s, r, u, m => by
    simp only [loop] at m ⊢; revert m; cases Z v; · exact id
    intro m; obtain ⟨o', a, m⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨o, b, e, r⟩ := prove _ _ _ r o' a
    exact (PMF.mem_support_bind_iff ..).2 ⟨o, b, e ▸ loop_within Rel answer prove _ _ _ _ r u m⟩
end CommitAndProve.Preprocessing
namespace KL.Keyed.Kits.Steps
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob PrCoins)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof.Sound Indexed.Proof
open Seals (Heads onLinkAt)
open Seals.ByKit (heads heads_link budget budgetBelow)
local notation "Det" => DeterministicOracleAlgorithm
variable {K : Kits} {T : K.Steps} {Key : Type}
section
variable {X : K.Seals} {provider : K.Provider} {key : Key → X.Place × ℕ} {index : Det (Key → Paths.Indexed X.Tag)}
variable (T X provider key) in
abbrev below := (T.byKit provider (X.names key)).argument fun name => (X.names key name).1.1
variable (T X provider key index) in
abbrev above (rule) := (T.sealedByKit X provider key index rule).argument fun name => (key name).1.1
variable (T provider key) in
def wraps {rule first each} (brief : Seals.Proof.Brief X index rule first each) (turns : ℕ) : Wraps (below T X provider key) (above T X provider key index rule) := let old := Seals.ByKit.wraps provider key brief turns
  { Held := Key → Paths.Indexed X.Tag
    names := (Kits.Proof.keys provider (X.names key)).withGroups _
    index := index.underRule rule
    keys made := (Seals.Proof.keys X provider key index rule made).withGroups _
    published := id
    up all name := (name, (all.2 name).1.2.2.tag)
    down := Prod.fst
    paste := old.paste
    state _ files st := (st.1, heads files fun kit => (st.1 kit).head?, st.2)
    first := first
    each := each
    turns := turns
    named := rfl
    indexed := old.indexed
    same _ _ := rfl
    few := old.few
    commits f made model guard := by
      simp only [Argument.commits, LinkingByKey.argument, sealed, argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
      rfl
    proves f made files st name request := by
      cases request
      · simp only [LinkingByKey.argument, sealedByKit, byKit, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
        exact congrArg₂ _ rfl (funext fun out => congrArg (fun h => PMF.pure (_, _, h, _)) (heads_link files st.1 _ (out.1, out.2.1)))
      · simp only [LinkingByKey.argument, sealed, argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading, old, Seals.ByKit.wraps]
        exact congrArg₂ _ rfl (funext fun a => congrArg (fun z => PMF.pure (z, _)) (Eq.symm ((through_evaluate_bind ..).trans (congrArg (fun z => Sum.inr (_, z)) (evaluate_underRule ..))))) }
variable {rule : HashRule} {first each turns : ℕ} {links N : K.Kit → ℕ} {R : Relation (Key × X.Tag) K.Model K.Safeguards Request Unit} {R' : Relation Key K.Model K.Safeguards Request Unit}
variable (T) in
/-- The same simulators. -/
abbrev under {N : Type} {key : N → K.Place × ℕ} (S : (Kits.byKit provider key).Simulator Unit) : (T.byKit provider key).Simulator Unit := ⟨⟨S.State, S.start, S.answer, S.prove⟩, S.renew⟩
variable (T) in
abbrev atop (S : (X.byKit provider key index rule).Simulator Unit) : (T.sealedByKit X provider key index rule).Simulator Unit := ⟨⟨S.State, S.start, S.answer, S.prove⟩, S.renew⟩
theorem real_same (brief : Seals.Proof.Brief X index rule first each) {first' each'} (brief' : Seals.Proof.Brief X index endRule first' each') {h} (e : rule.on h = endRule.on h) (model guard V Z) :
    (realExp (above T X provider key index endRule) model guard V Z).run h = (realExp (above T X provider key index rule) model guard V Z).run h := by
  have v : (wraps T provider key brief' 0).index.evaluate h = (wraps T provider key brief 0).index.evaluate h := (evaluate_underRule ..).trans ((congrArg (index.evaluate ·) e.symm).trans (evaluate_underRule ..).symm)
  rw [Wraps.real_run (Wraps.index_run (X := wraps T provider key brief 0) h), Wraps.real_run (Wraps.index_run (X := wraps T provider key brief' 0) h), v]
  let A r := above T X provider key index r
  have k (all : (A rule).Keys) : (fun s (x : Key × Option Request) => ((A endRule).prove (all.2 x.1).1 s x.2).run h) = fun s x => ((A rule).prove (all.2 x.1).1 s x.2).run h := by
    funext st ⟨name, request⟩; cases request; · rfl
    simp only [A, LinkingByKey.argument, sealed, CommitAndProve.run_bind, run_reading, e]; rfl
  exact congrArg (PMF.bind _) (funext fun o => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ o.2) (k _)))
theorem sealedHides (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name) (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (X.pasted place made heads proof) each Any)
    {S : (Kits.byKit provider (X.names key)).Simulator Unit} {ζ} (hidden : ZeroKnowledge R.withLinks (below T X provider key) (budgetBelow X key turns links N) ((T.under S).linked _) ζ) :
    ZeroKnowledge R'.withLinks (above T X provider key index endRule) (budget key turns links N) ((T.atop (X.simulatorByKit provider key index S)).linked _) fun queries => ζ (queries + turns * each + first) + 1 / 2 ^ 250 := by
  have brief : Seals.Proof.Brief X index plainly first each := ⟨(plainly_eq _).symm ▸ short.1, fun _ _ _ _ => (plainly_eq _).symm ▸ short.2 ..⟩
  intro model guard t V Z fair bound
  have brief' : Seals.Proof.Brief X index endRule _ _ := ⟨few_ruled rule_few short.1, fun _ _ _ _ => few_ruled rule_few (short.2 ..)⟩
  have c := Seals.ByKit.carries (provider := provider) (key := key) (turns := turns) (links := links) (N := N) brief same; let m := Seals.ByKit.simulates (provider := provider) (key := key) (turns := turns) brief S
  obtain ⟨near, once⟩ := (wraps T provider key brief turns).zeroKnowledge (S := (T.under S).linked _) (S' := (T.atop (X.simulatorByKit provider key index S)).linked _) ⟨c.1, c.2, c.3, c.4⟩ ⟨m.state, m.start, m.answer, fun held p s x shown => by have := m.prove held p s x shown; obtain ⟨name, _ | r⟩ := x <;> cases shown <;> exact this⟩ hidden model guard t V Z fair bound
  have ideal : idealExp R'.withLinks (above T X provider key index endRule) ((T.atop (X.simulatorByKit provider key index S)).linked _) model guard V Z =
      idealExp R'.withLinks (above T X provider key index plainly) ((T.atop (X.simulatorByKit provider key index S)).linked _) model guard V Z := by
    simp only [idealExp, Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  have real h (e : endRule.on h = h) := real_same (T := T) (provider := provider) (key := key) brief brief' (h := h) e.symm model guard V Z
  rw [ideal]; refine ⟨iSup_le fun T => ?_, once⟩
  obtain ⟨a, b⟩ := max_le_iff.1 ((le_iSup _ T).trans near)
  refine max_le (tsub_le_iff_right.2 ((rarely real T).trans ?_)) (tsub_le_iff_right.2 ((tsub_le_iff_right.1 b).trans ?_))
  · rw [add_right_comm]; exact add_le_add (tsub_le_iff_right.1 a) le_rfl
  · rw [add_assoc, add_comm (1 / 2 ^ 250)]; exact add_le_add le_rfl (rarely (fun h e => (real h e).symm) T)
end
open Outers.ByKit (linked allKeys index_eq)
variable {Y : K.Outers} {provider : Y.Made → K.Provider} {key : Key → Y.seals.Place × ℕ} {index : Det (Key → Paths.Indexed Y.Tag)} {first each turns : ℕ} {links N : K.Kit → ℕ}
variable (T Y provider key index) in
abbrev top := ((T.ahead Y provider key index).byKey (T.sealedByKit Y.seals _ key index endRule) Y.checkLinkAt).argument fun name => (key name).1.1
theorem zeroKnowledge {R : Relation (Key × Y.Tag) K.Model K.Safeguards Request Unit} {R' : Relation Key K.Model K.Safeguards Request Unit} (same : ∀ name tag, R.holds (name, tag) = R'.holds name ∧ R.takes (name, tag) = R'.takes name)
    {n m} (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (Y.seals.pasted place made heads proof) each Any) (once : FewAlg Y.make n Any)
    (pastes : ∀ made, let O := Y.ahead provider key index; (∀ c π, FewAlg (O.pasteModel (Y.keysOf made).1 c π) m Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards (Y.keysOf made).2 c π) m Any)
    {S : (Kits.byKit (Y.serving provider) (Y.seals.names key)).Simulator Unit} {ζ} (hidden : ZeroKnowledge R.withLinks (below T Y.seals (Y.serving provider) key) (budgetBelow Y.seals key turns links N) ((T.under S).linked _) ζ) (E) :
    ZeroKnowledge R'.withLinks (top T Y provider key index) (budget key turns links N) ((T.named Y provider key index E ((Y.ahead provider key index).simulatorByKey Y.checkLinkAt (Y.seals.simulatorByKit _ key index S))).simulator.linked _)
      fun q => ζ (q + (n + 2 * m) + turns * each + first) + 1 / 2 ^ 250 + 1 / 2 ^ 250 := by
  have k := CommitKeys.ByKey.zeroKnowledge (O := T.ahead Y provider key index) (check := Y.checkLinkAt) (fun f => ⟨_, (Outers.Proof.index_run (X := Y.seals) (provider := Y.serving provider) (key := key) (index := index) f :)⟩) (FewAlg.bind once (fun x _ => pastes x) le_rfl) (sealedHides (X := Y.seals) (key := key) same short hidden)
  have e : (T.ahead Y provider key index).opening = (Y.ahead provider key index).opening := funext fun ⟨_, ⟨_, _⟩, _, _⟩ => rfl
  unfold CommitKeys.simulatorByKey at k; rw [e] at k
  exact k
theorem sameIndex : (top T Y provider key index).index = (linked Y provider key index).index := by
  rw [index_eq]
  simp only [LinkingByKey.argument, CommitKeys.argument, sealed, Seals.argumentBy, ahead, Outers.ahead, Once.both, Once.Proof.reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
theorem cheats {E : Extractor (Y.ahead provider key index).argument} {Answer : Type} {judge} {Wrong : _ → _ → Answer → Prop} {ε} (k : CheatsAtMost (linked Y provider key index) (LinkingByKey.extractor _ _ E) judge Wrong ε) :
    CheatsAtMost (top T Y provider key index) (LinkingByKey.extractor _ _ ⟨E.model, E.safeguards⟩) judge Wrong ε := fun a b St c p x y => by
  refine le_of_eq_of_le (congrArg (CommitAndProve.Pr · _) ?_) (k a b St c p x y)
  unfold Argument.withKeysAndTrace
  rw [sameIndex]
  exact congrArg _ (funext fun o => by rcases o with ⟨_ | keys, first⟩ <;> rfl)
theorem sameVerify : (top T Y provider key index).verify = (linked Y provider key index).verify := by
  funext vk cm cm' r π; rcases r with _ | r <;> rcases π with _ | ⟨_ | _, _⟩ <;> rfl
theorem sameAccepts : (top T Y provider key index).acceptsAll = (linked Y provider key index).acceptsAll := by
  funext keys cm cm' ⟨k, c, r, π⟩; rcases r with _ | r <;> rcases π with _ | ⟨_ | _, _⟩ <;> rfl
section
variable {E : Extractor (Y.ahead provider key index).argument}
theorem binding {β} (k : Binding (linked Y provider key index) (LinkingByKey.extractor _ _ E) β) : Binding (top T Y provider key index) (LinkingByKey.extractor _ _ ⟨E.model, E.safeguards⟩) β :=
  ⟨(cheats (T := T) k.1 :), (cheats (T := T) k.2 :), (cheats (T := T) k.3 :), (cheats (T := T) k.4 :)⟩
theorem soundness {R : Relation Key K.Model K.Safeguards (Option Request) (Option Unit)} {ε} (k : Soundness R (linked Y provider key index) (LinkingByKey.extractor _ _ E) ε) : Soundness R (top T Y provider key index) (LinkingByKey.extractor _ _ ⟨E.model, E.safeguards⟩) ε := by
  unfold Soundness; rw [sameAccepts]; exact cheats (T := T) k
variable (T E) in
theorem same (S') : let own := T.named Y provider key index E S'; let A := top T Y provider key index; let B := linked Y provider key index; let S := own.simulator
    (A.Keys = B.Keys ∧ A.Commitment = B.Commitment ∧ A.CommitProof = B.CommitProof ∧ A.Proof = B.Proof ∧ A.index ≍ B.index ∧ A.verifyModel ≍ B.verifyModel ∧ A.verifySafeguards ≍ B.verifySafeguards ∧ A.verify ≍ B.verify ∧
      A.opensModel ≍ B.opensModel ∧ A.opensSafeguards ≍ B.opensSafeguards ∧ own.extractor.model ≍ E.model ∧ own.extractor.safeguards ≍ E.safeguards ∧ A.acceptsAll ≍ B.acceptsAll) ∧
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  ⟨⟨rfl, rfl, rfl, rfl, heq_of_eq sameIndex, .rfl, .rfl, heq_of_eq sameVerify, .rfl, .rfl, .rfl, .rfl, heq_of_eq sameAccepts⟩, rfl, .rfl, .rfl, .rfl, .rfl⟩
end
variable (T) in
/-- At each hash function the steps give only what the provider's steps can give. -/
structure Within (P : K.Provider) {N : Type} (key : N → K.Place × ℕ) where
  Begun : T.ModelState → (Kits.argument P key).ModelState → Prop
  Rel : T.State → P.State → Prop
  model : ∀ f w, ∀ a ∈ ((T.commitModel w).run f).support, ∃ st, (a.1, a.2.1, st) ∈ (((Kits.argument P key).commitModel () w).run f).support ∧ Begun a.2.2 st ∧ T.modelCoins a.2.2 = (Kits.argument P key).modelCoins st
  safeguards : ∀ f s' st s, Begun s' st → ∀ a ∈ ((T.commitSafeguards s' s).run f).support, ∃ σ, (a.1, a.2.1, σ) ∈ (((Kits.argument P key).commitSafeguards () st s).run f).support ∧ Rel a.2.2 σ ∧ T.safeguardsCoins a.2.2 = (Kits.argument P key).safeguardsCoins σ
  prove : ∀ f pk s' σ x, Rel s' σ → ∀ a ∈ ((T.prove pk s' x).run f).support, ∃ τ, (a.1, τ) ∈ (((Kits.argument P key).prove pk σ x).run f).support ∧ Rel a.2 τ
  renew : ∀ f kit n s' σ, Rel s' σ → ∀ a ∈ ((T.renew kit n s').run f).support, ∃ τ, (a.1, a.2.1, τ) ∈ (((Kits.byKit P key).renew ((), ()) kit n σ).run f).support ∧ Rel a.2.2 τ
open Keyed.Proof.Serving (mem_then mem_done)
variable (within : T.Within (Y.serving provider) (Y.seals.names key))
theorem modelWithin (f ck w) : let A := linked Y provider key index; let B := top T Y provider key index
    ∀ a ∈ ((B.commitModel ck w).run f).support, ∃ π st, (a.1, π, st) ∈ (((Kits.argument (Y.serving provider) (Y.seals.names key)).commitModel () w).run f).support ∧ (a.1, a.2.1, (a.1, st)) ∈ ((A.commitModel ck w).run f).support ∧
      a.2.2.1 = a.1 ∧ within.Begun a.2.2.2 st ∧ T.modelCoins a.2.2.2 = (Kits.argument (Y.serving provider) (Y.seals.names key)).modelCoins st := fun a m₀ => by
  obtain ⟨b, m₁, u₁⟩ := mem_then.1 m₀; obtain ⟨c, m₂, e⟩ := mem_then.1 m₁; obtain ⟨π, u₂, e'⟩ := mem_then.1 u₁
  clear m₀ m₁ u₁; obtain rfl := mem_done.1 e; obtain rfl := mem_done.1 e'
  obtain ⟨st, v, r⟩ := within.model f w c m₂
  exact ⟨_, st, v, mem_then.2 ⟨_, mem_then.2 ⟨_, v, mem_done.2 rfl⟩, mem_then.2 ⟨π, u₂, mem_done.2 rfl⟩⟩, rfl, r⟩
theorem safeguardsWithin (f ck c s' st s) (r : within.Begun s' st) : let A := linked Y provider key index; let B := top T Y provider key index
    ∀ a ∈ ((B.commitSafeguards ck (c, s') s).run f).support, ∃ π σ, (a.1, π, σ) ∈ (((Kits.argument (Y.serving provider) (Y.seals.names key)).commitSafeguards () st s).run f).support ∧
      (a.1, a.2.1, (a.2.2.1, a.2.2.2.1, σ)) ∈ ((A.commitSafeguards ck (c, st) s).run f).support ∧ within.Rel a.2.2.2.2 σ ∧ T.safeguardsCoins a.2.2.2.2 = (Kits.argument (Y.serving provider) (Y.seals.names key)).safeguardsCoins σ := fun a m₀ => by
  obtain ⟨d, m₁, e''⟩ := mem_then.1 m₀; obtain ⟨b, m₂, u₁⟩ := mem_then.1 m₁; obtain ⟨x, m₃, e⟩ := mem_then.1 m₂; obtain ⟨π, u₂, e'⟩ := mem_then.1 u₁
  clear m₀ m₁ m₂ u₁; obtain rfl := mem_done.1 e; obtain rfl := mem_done.1 e'; obtain rfl := mem_done.1 e''
  obtain ⟨σ, v, r'⟩ := within.safeguards f _ _ s r x m₃
  exact ⟨_, σ, v, mem_then.2 ⟨_, mem_then.2 ⟨_, mem_then.2 ⟨_, v, mem_done.2 rfl⟩, mem_then.2 ⟨π, u₂, mem_done.2 rfl⟩⟩, mem_done.2 rfl⟩, r'⟩
theorem proveWithin (f pk L H s' σ x) (r : within.Rel s' σ) : let A := linked Y provider key index; let B := top T Y provider key index
    ∀ a ∈ ((B.prove pk (L, H, s') x).run f).support, ∃ τ, (a.1, a.2.1, a.2.2.1, τ) ∈ ((A.prove pk (L, H, σ) x).run f).support ∧ within.Rel a.2.2.2 τ := fun a m₀ => by
  cases x
  · obtain ⟨b, m₁, e⟩ := mem_then.1 m₀; obtain ⟨c, m₂, e'⟩ := mem_then.1 m₁
    clear m₀ m₁; obtain rfl := mem_done.1 e'; obtain rfl := mem_done.1 e
    obtain ⟨τ, v, r⟩ := within.renew f _ _ _ _ r c m₂
    exact ⟨τ, mem_then.2 ⟨_, mem_then.2 ⟨_, v, mem_done.2 rfl⟩, mem_done.2 rfl⟩, r⟩
  · obtain ⟨b, m₁, e⟩ := mem_then.1 m₀; obtain ⟨c, m₂, u₁⟩ := mem_then.1 m₁; obtain ⟨π, u₂, e'⟩ := mem_then.1 u₁
    clear m₀ m₁ u₁; obtain rfl := mem_done.1 e'; obtain rfl := mem_done.1 e
    obtain ⟨τ, v, r⟩ := within.prove f _ _ _ _ r c m₂
    exact ⟨τ, mem_then.2 ⟨_, mem_then.2 ⟨_, v, mem_then.2 ⟨π, u₂, mem_done.2 rfl⟩⟩, mem_done.2 rfl⟩, r⟩
omit within in
theorem top_run (f) : (top T Y provider key index).index.run f = .pure (some (allKeys Y provider key index ((Once.both index Y.make).evaluate (endRule.on f)))) := by
  refine (congrArg (OracleAlgorithm.run f) sameIndex).trans (?_ : (linked Y provider key index).index.run f = _)
  rw [index_eq, CommitAndProve.run_bind, run_reading, PMF.pure_bind]; rfl
include within
theorem opening (opens : Opens (Y.serving provider)) (w s) : CommitAndProve.Pr (openExp (top T Y provider key index) w s) (fun _ => {some false}) ≤ 0 := by
  refine Keyed.Proof.Serving.never fun f out m₀ bad => ?_
  rw [Once.Proof.open_run (top_run f)] at m₀
  obtain ⟨yes, m₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₀
  obtain ⟨⟨cm, π, c, s'⟩, m₂, m₃⟩ := mem_then.1 m₁; obtain ⟨⟨cm', π', L, H, σ'⟩, m₄, m₅⟩ := mem_then.1 m₃
  obtain ⟨_, st, x, -, -, r, e⟩ := modelWithin within f _ w _ m₂; obtain ⟨_, σ, y, -, -, e'⟩ := safeguardsWithin within f _ _ _ st s r _ m₄
  obtain ⟨a, ha, m₆⟩ := mem_then.1 m₅; obtain ⟨b, hb, m₇⟩ := mem_then.1 m₆
  replace ha : a ∈ (((Kits.argument (Y.serving provider) (Y.seals.names key)).opensModel () cm w (T.modelCoins s')).run f).support := ha
  replace hb : b ∈ (((Kits.argument (Y.serving provider) (Y.seals.names key)).opensSafeguards () cm' s (T.safeguardsCoins σ')).run f).support := hb
  dsimp only at x y e e'; rw [e] at ha; rw [e'] at hb
  clear m₀ m₁ m₂ m₃ m₄ m₅ m₆ e e' r
  obtain ⟨r, -, rfl, -, rfl, rfl, -, z⟩ := Kits.Proof.Serving.committed (provider := Y.serving provider) (key := Y.seals.names key) (st := (none, σ)) x (mem_then.2 ⟨_, y, mem_done.2 rfl⟩)
  obtain rfl := (Prod.mk.inj z).2
  have k := opens w s r (endRule.on f)
  have said {a} {check : Check Unit} (m : a ∈ ((decides check).run f).support) (yes : Check.at (endRule.on f) check = some ()) : a = true := (PMF.mem_support_pure_iff ..).1 (Keyed.Proof.Serving.run_decides yes ▸ m)
  have ha := said ha (by rw [Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard]; exact if_pos k.1.symm)
  have hb := said hb (Kits.Proof.Serving.forM_passes (fun master => by rw [Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard]; exact if_pos (k.2 master).symm) _)
  rw [mem_done.1 m₇, ha, hb] at bad
  cases bad
theorem completeness (opens : Opens (Y.serving provider)) {R : Relation Key K.Model K.Safeguards (Option Request) (Option Unit)} {budget} (k : Completeness R (linked Y provider key index) budget 0) :
    Completeness R (top T Y provider key index) budget 0 := by
  let A := linked Y provider key index; let B := top T Y provider key index
  have runs f : A.index.run f = .pure (some (allKeys Y provider key index ((Once.both index Y.make).evaluate (endRule.on f)))) := by rw [index_eq, CommitAndProve.run_bind, run_reading, PMF.pure_bind]; rfl
  refine ⟨opening within opens, fun w s V Z fair f => le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun u m₀ ⟨v, e, bad⟩ => ?_))⟩
  refine Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).1 (le_antisymm (k.serves w s V Z fair f) zero_le)) (show u ∈ ((realExp A w s V Z).run f).support from ?_) ⟨v, e, fun yes => bad ⟨yes.1, fun x m => by rw [sameVerify]; exact yes.2 x m⟩⟩
  clear bad e v
  rw [Wraps.real_run (top_run f)] at m₀; erw [Wraps.real_run (runs f)]
  obtain ⟨o, m₁, u₁⟩ := (PMF.mem_support_bind_iff ..).1 m₀; obtain ⟨v, u₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 u₁
  obtain ⟨⟨cm, π, c, s'⟩, m₂, m₃⟩ := mem_then.1 m₁; obtain ⟨b, m₄, e⟩ := mem_then.1 m₃
  clear m₀ m₁ m₃ u₁; obtain rfl := mem_done.1 e
  obtain ⟨_, st, -, x, c', r, -⟩ := modelWithin within f _ w _ m₂; obtain ⟨_, σ, -, y, r', -⟩ := safeguardsWithin within f _ _ _ st s r b m₄
  obtain rfl : c = cm := c'
  refine (PMF.mem_support_bind_iff ..).2 ⟨(_, b.2.2.1, b.2.2.2.1, σ), mem_then.2 ⟨_, x, mem_then.2 ⟨_, y, mem_done.2 rfl⟩⟩, (PMF.mem_support_map_iff ..).2 ⟨v,
    Wrap.loop_within (W := Wraps.honest A _ f) (W' := Wraps.honest B _ f) (fun s' σ => s'.1 = σ.1 ∧ s'.2.1 = σ.2.1 ∧ within.Rel s'.2.2 σ.2.2) ?_ ?_ _ _ _ _ ⟨rfl, rfl, r'⟩ v u₂, rfl⟩⟩
  · intro s' σ q r o m; obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, rfl, r⟩
  rintro ⟨L, H, s'⟩ ⟨_, _, σ⟩ x ⟨⟨⟩, ⟨⟩, r⟩ o m
  obtain ⟨τ, v, r⟩ := proveWithin within f _ L H s' σ x.2 r o m
  exact ⟨_, v, rfl, rfl, rfl, r⟩
end KL.Keyed.Kits.Steps
