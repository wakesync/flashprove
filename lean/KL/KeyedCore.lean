-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedCore.lean: general facts on KL/KeyedNotion.lean. The seven steps follow from their form with links, and an indexer may refuse. -/
import KL.KeyedNotion
import ZKCP.Lemmas
noncomputable section
namespace CommitAndProve.Preprocessing
open scoped ENNReal Classical
variable {lam : ℕ} {Key Model Safeguards Request Shown : Type} {R : Relation Key Model Safeguards Request Shown}
namespace Proof
variable {α β γ : Type}
theorem bind_assoc (c : OracleAlgorithm lam α) (g : α → OracleAlgorithm lam β) (h : β → OracleAlgorithm lam γ) : (c.bind g).bind h = c.bind fun a => (g a).bind h := by
  induction c with
  | pure a => rfl
  | query q k ih => simp only [OracleAlgorithm.bind, ih]
  | sample n k ih => simp only [OracleAlgorithm.bind, ih]
theorem pure_bind (a : α) (g : α → OracleAlgorithm lam β) : (OracleAlgorithm.pure a).bind g = g a := rfl
/-- Renaming the output asks no query. -/
theorem queryBound_map (c : OracleAlgorithm lam α) (g : α → β) : ∀ t, c.QueryBound t → (c.bind fun a => .pure (g a)).QueryBound t := by
  induction c with
  | pure a => exact fun _ _ => trivial
  | query q k ih => exact fun | 0, h => h | t + 1, h => fun r => ih r t (h r)
  | sample n k ih => intro t h; cases t <;> exact fun r => ih r _ (h r)
theorem prob_map (p : PMF α) (g : α → β) (E : Set β) : prob (p.map g) E = prob p (g ⁻¹' E) := PMF.toOuterMeasure_map_apply g p E
theorem PrCoins_map (f : Oracle lam) (c : OracleAlgorithm lam α) (g : α → β) (E : Set β) : PrCoins f (c.bind fun a => .pure (g a)) E = PrCoins f c (g ⁻¹' E) := by
  unfold PrCoins; rw [run_bind]; exact prob_map _ g _
theorem Pr_map (c : OracleAlgorithm lam α) (g : α → β) (E : Oracle lam → Set β) : Pr (c.bind fun a => .pure (g a)) E = Pr c fun f => g ⁻¹' E f :=
  MeasureTheory.lintegral_congr fun f => PrCoins_map f c g _
theorem Pr_le (c : OracleAlgorithm lam α) {E F : Oracle lam → Set α} (h : ∀ f, E f ⊆ F f) : Pr c E ≤ Pr c F :=
  MeasureTheory.lintegral_mono fun f => prob_mono _ (h f)
theorem withKeys_map (A : Argument lam Key Model Safeguards Request) (rest : A.Keys → OracleAlgorithm lam α) (g : α → β) :
    (A.withKeys fun keys => (rest keys).bind fun a => .pure (g a)) = (A.withKeys rest).bind fun o => .pure (o.map g) := by
  unfold Argument.withKeys; rw [bind_assoc]; congr 1; funext o
  cases o with
  | none => rfl
  | some keys => simp only [bind_assoc, pure_bind, Option.map_some]
theorem withKeysAndTrace_map (A : Argument lam Key Model Safeguards Request) (rest : A.Keys → Trace lam → OracleAlgorithm lam α) (g : α → β) :
    (A.withKeysAndTrace fun keys first => (rest keys first).bind fun a => .pure (g a)) = (A.withKeysAndTrace rest).bind fun o => .pure (o.map g) := by
  unfold Argument.withKeysAndTrace; rw [bind_assoc]; congr 1; funext o
  rcases o with ⟨_ | keys, first⟩
  · rfl
  · simp only [bind_assoc, pure_bind, Option.map_some]
/-- Renaming the output leaves the trace as it is. -/
theorem withTrace_map (c : OracleAlgorithm lam α) (g : α → β) : (c.bind fun a => .pure (g a)).withTrace = c.withTrace.bind fun out => .pure (g out.1, out.2) := by
  induction c with
  | pure a => rfl
  | query q k ih => simp only [OracleAlgorithm.bind, OracleAlgorithm.withTrace, ih, bind_assoc]
  | sample n k ih => simp only [OracleAlgorithm.bind, OracleAlgorithm.withTrace, ih]
/-- A distance does not grow when both sides are read back through a one-to-one renaming. -/
theorem SD_le {X Y : Set α → ℝ≥0∞} {X' Y' : Set β → ℝ≥0∞} {g : α → β} (hg : g.Injective) (hX : ∀ T, X' T = X (g ⁻¹' T)) (hY : ∀ T, Y' T = Y (g ⁻¹' T)) : SD X Y ≤ SD X' Y' := by
  refine iSup_le fun T => le_iSup_of_le (g '' T) ?_
  rw [hX, hY, hg.preimage_image]

section Linked
variable {A : Argument lam Key Model Safeguards Request} (L : Linking A)
/-- A cheating answer may be renamed, if the judge decides alike and what is wrong stays wrong. -/
theorem cheats_map {E : Extractor A} {Answer Answer' : Type} {judge Wrong judge' Wrong' ε} (g : Answer → Answer') (same : ∀ keys cm cm' x, judge' keys cm cm' (g x) = judge keys cm cm' x)
    (wrong : ∀ m s x, Wrong m s x → Wrong' m s (g x)) (h : CheatsAtMost A E judge' Wrong' ε) : CheatsAtMost A E judge Wrong ε := by
  intro tC tP St committer prover hC hP
  refine le_trans ?_ (h tC tP St committer (fun st => (prover st).bind fun x => .pure (g x)) hC fun st => queryBound_map _ _ _ (hP st))
  have e := withKeysAndTrace_map A (fun keys first => do
          let ((cm, cm', st), trace) ← (committer keys).withTrace
          let answer ← prover st
          let yes ← judge keys cm cm' answer
          pure (yes, E.model keys.1.1 cm (first ++ trace), E.safeguards keys.1.2 cm' (first ++ trace), answer)) fun o => (o.1, o.2.1, o.2.2.1, g o.2.2.2)
  simp only [bind_eq, pure_eq, bind_assoc, pure_bind, same] at e ⊢
  rw [e, Pr_map]
  refine Pr_le _ fun f out => ?_
  rintro ⟨o, rfl, yes, bad⟩
  exact ⟨_, rfl, yes, wrong _ _ _ bad⟩
theorem withKeys_linked (rest : L.argument.Keys → OracleAlgorithm lam α) : L.argument.withKeys rest = A.withKeys fun keys => rest keys.withCommitKeys :=
  (bind_assoc A.index _ _).trans (congrArg A.index.bind (funext fun o => by cases o <;> rfl))
theorem withKeysAndTrace_linked (rest : L.argument.Keys → Trace lam → OracleAlgorithm lam α) :
    L.argument.withKeysAndTrace rest = A.withKeysAndTrace fun keys => rest keys.withCommitKeys := by
  have e : L.argument.index.withTrace = _ := withTrace_map A.index _
  unfold Argument.withKeysAndTrace; rw [e]
  exact (bind_assoc A.index.withTrace _ _).trans (congrArg A.index.withTrace.bind (funext fun o => by rcases o with ⟨_ | keys, first⟩ <;> rfl))
/-- The keys without their copies of the commit keys. -/
def downKeys (keys : L.argument.Keys) : A.Keys := (keys.1, fun key => ((keys.2 key).1.2, (keys.2 key).2.2))
/-- Links change neither commitments nor the extractor, and add nothing new to the keys. -/
theorem cheats_of_linked {E : Extractor A} {Answer : Type} {judge} {Wrong : _ → _ → Answer → Prop} {ε} (h : CheatsAtMost L.argument (L.extractor E) judge Wrong ε) :
    CheatsAtMost A E (fun keys => judge keys.withCommitKeys) Wrong ε := by
  intro tC tP St committer prover hC hP
  have := h tC tP St (fun keys => committer (downKeys L keys)) prover (fun _ => hC _) hP
  rw [withKeysAndTrace_linked] at this
  exact this
/-- A request as a turn that asks for no link. -/
def upRequest (x : Key × Request) : Key × Option Request := (x.1, some x.2)
/-- A session, before any link. -/
def upSession (s : (Key × Request) × A.Proof) : (Key × Option Request) × L.argument.Proof := (upRequest s.1, .inr (none, s.2))
def upView (v : A.View) : L.argument.View := ⟨(v.ivk.1.withCommitKeys, v.ivk.2), v.sessions.map (upSession L), v.trace, v.coins⟩
def upWatcher : AdvVerifier lam (Key × Request) A.Proof → AdvVerifier lam (Key × Option Request) L.argument.Proof
  | .halt => .halt
  | .query q k => .query q fun r => upWatcher (k r)
  | .sample m k => .sample m fun r => upWatcher (k r)
  | .request k => .request fun
    | (key, some request), .inr (_, π) => upWatcher (k (key, request) π)
    | _, _ => .halt
def upStart (V : A.Watcher) : L.argument.Watcher := fun start => upWatcher L (V (downKeys L start.1, start.2))
def upEnvironment (Z : A.Environment) : L.argument.Environment := Function.extend (upView L) (fun v => (Z v).map upRequest) fun _ => none
theorem upSession_injective : (upSession L).Injective := by
  rintro ⟨⟨k, r⟩, π⟩ ⟨⟨k', r'⟩, π'⟩ h
  simp only [upSession, upRequest, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, h⟩ := h
  cases Sum.inr.inj h; rfl
theorem upView_injective : (upView L).Injective := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  injection h with h1 h2 h3 h4
  have h1 : a = a' := congrArg (fun s : L.argument.Keys × L.argument.Published => ((downKeys L s.1, s.2) : A.Keys × A.Published)) h1
  cases h1; cases h3; cases h4; cases List.map_injective_iff.2 (upSession_injective L) h2; rfl
theorem upEnvironment_upView (Z : A.Environment) (v : A.View) : upEnvironment L Z (upView L v) = (Z v).map upRequest := (upView_injective L).extend_apply _ _ _
theorem upWatcher_queryBound (V : AdvVerifier lam (Key × Request) A.Proof) : ∀ t, V.QueryBound t → (upWatcher L V).QueryBound t := by
  induction V with
  | halt => exact fun _ _ => trivial
  | query q k ih => exact fun | 0, h => h | t + 1, h => fun r => ih r t (h r)
  | sample n k ih => intro t h; cases t <;> exact fun r => ih r _ (h r)
  | request k ih =>
    intro t h
    have h : ∀ x π, (k x π).QueryBound t := by cases t <;> exact h
    rw [upWatcher, AdvVerifier.QueryBound]
    rintro ⟨key, _ | r⟩ (l | ⟨l, π⟩) <;> first | exact ih _ _ _ (h _ _) | (cases t <;> exact trivial)
theorem fair_up {N links turns : ℕ} (few : N ≤ turns) {model safeguards} {Z : A.Environment} (fair : Fair R A (upTo N) model safeguards Z) :
    Fair R.withLinks L.argument (renewing links N turns) model safeguards (upEnvironment L Z) := by
  intro view x hx
  by_cases h : ∃ v, upView L v = view
  · obtain ⟨v, rfl⟩ := h
    rw [upEnvironment_upView, Option.map_eq_some_iff] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨right, taken, served⟩ := fair v x hx
    have count : ((upView L v).sessions.map (·.1)).length < N := by simpa [upView, upTo] using served
    refine ⟨fun r hr => by cases hr; exact right, fun r hr => by cases hr; exact taken, count.trans_le few, lt_of_le_of_lt ?_ count⟩
    exact (List.takeWhile_sublist _).length_le.trans_eq List.length_reverse
  · rw [upEnvironment, Function.extend_apply' _ _ _ h] at hx; cases hx
theorem upView_session (v : A.View) (x π) : upView L { v with sessions := v.sessions ++ [(x, π)] } = { upView L v with sessions := (upView L v).sessions ++ [(upRequest x, .inr (none, π))] } := by
  simp only [upView, List.map_append, List.map_cons, List.map_nil, upSession]
theorem realLoop_up (Z : A.Environment) (V : AdvVerifier lam (Key × Request) A.Proof) : ∀ v st,
    realLoop L.argument (upEnvironment L Z) (upWatcher L V) (upView L v) (none, st) = (realLoop A Z V v st).bind fun v => .pure (upView L v) := by
  induction V with
  | halt => exact fun _ _ => rfl
  | query q k ih => exact fun v st => congrArg (OracleAlgorithm.query q) (funext fun r => ih r { v with trace := v.trace ++ [(q, r)] } st)
  | sample n k ih => exact fun v st => congrArg (OracleAlgorithm.sample n) (funext fun r => ih r { v with coins := v.coins ++ [r.val] } st)
  | request k ih =>
    intro v st
    rw [upWatcher, realLoop, realLoop, upEnvironment_upView]
    cases Z v with
    | none => rfl
    | some x =>
      refine (bind_assoc (A.prove (v.ivk.1.2 x.1).1 st x.2) _ _).trans (Eq.trans ?_ (bind_assoc _ _ _).symm)
      congr 1; funext out
      rw [← ih, upView_session]; rfl
theorem realExp_up (model safeguards) (V : A.Watcher) (Z : A.Environment) :
    realExp L.argument model safeguards (upStart L V) (upEnvironment L Z) = (realExp A model safeguards V Z).bind fun o => .pure (o.map (upView L)) := by
  unfold realExp
  rw [← withKeys_map, withKeys_linked]
  refine congrArg A.withKeys (funext fun keys => ?_)
  simp only [bind_eq, bind_assoc]
  refine congrArg (A.commitModel keys.1.1 model).bind (funext fun a => ?_)
  refine (bind_assoc (A.commitSafeguards keys.1.2 a.2.2 safeguards) _ _).trans (congrArg _ (funext fun b => ?_))
  exact realLoop_up L Z _ ⟨(keys, (a.1, a.2.1), (b.1, b.2.1)), [], [], []⟩ b.2.2
theorem openExp_up (model safeguards) : openExp L.argument model safeguards = openExp A model safeguards := by
  unfold openExp
  rw [withKeys_linked]
  refine congrArg A.withKeys (funext fun keys => ?_)
  refine congrArg (A.commitModel keys.1.1 model).bind (funext fun a => ?_)
  exact bind_assoc (A.commitSafeguards keys.1.2 a.2.2 safeguards) _ _
variable {L} (S : L.Simulator Shown)
theorem idealLoop_up (shown : Key × Request → Shown) (shown') (same : ∀ x, shown' (upRequest x) = some (shown x)) (Z : A.Environment) (V : AdvVerifier lam (Key × Request) A.Proof) : ∀ v st,
    idealLoop L.argument S.linked shown' (upEnvironment L Z) (upWatcher L V) (upView L v) (none, st) = (idealLoop A S.toSimulator shown Z V v st).map (upView L) := by
  induction V with
  | halt => exact fun _ _ => (PMF.pure_map _ _).symm
  | query q k ih =>
    intro v st
    refine (PMF.bind_map (S.answer st q) _ _).trans (Eq.trans ?_ (PMF.map_bind _ _ _).symm)
    exact congrArg _ (funext fun out => ih out.1 { v with trace := v.trace ++ [(q, out.1)] } out.2)
  | sample n k ih =>
    intro v st
    exact Eq.trans (congrArg (PMF.bind _) (funext fun r => ih r { v with coins := v.coins ++ [r.val] } st)) (PMF.map_bind _ _ _).symm
  | request k ih =>
    intro v st
    rw [upWatcher, idealLoop, idealLoop, upEnvironment_upView]
    cases Z v with
    | none => exact (PMF.pure_map _ _).symm
    | some x =>
      simp only [Option.map_some, same]
      refine (PMF.bind_map (S.prove st x (shown x)) _ _).trans (Eq.trans ?_ (PMF.map_bind _ _ _).symm)
      congr 1; funext out
      rw [← ih, upView_session]; rfl
theorem idealExp_up (model safeguards) (V : A.Watcher) (Z : A.Environment) :
    idealExp R.withLinks L.argument S.linked model safeguards (upStart L V) (upEnvironment L Z) =
      (idealExp R A S.toSimulator model safeguards V Z).map (Option.map (upView L)) := by
  refine (PMF.bind_map S.start _ _).trans (Eq.trans ?_ (PMF.map_bind _ _ _).symm)
  congr 1; funext o
  rcases o with _ | ⟨start, st⟩
  · exact (PMF.pure_map (Option.map (upView L)) none).symm
  · refine (congrArg (PMF.map some) (idealLoop_up S (fun x => R.shown x.1 model safeguards x.2) _ (fun _ => rfl) Z (V start) ⟨start, [], [], []⟩ st)).trans ?_
    simp only [PMF.map_comp]; rfl
theorem served_of_up {f} {v : A.View} (h : Served L.argument f (upView L v)) : Served A f v :=
  ⟨h.1, fun session hs => h.2 (upSession L session) (List.mem_map_of_mem hs)⟩
end Linked

theorem Pr_pure (a : α) (E : Oracle lam → Set α) (h : ∀ f, a ∉ E f) : Pr (.pure a) E = 0 := by
  simp [Pr, PrCoins, OracleAlgorithm.run, prob_pure, h]
/-- Without keys nothing is accepted, nothing is owed and nothing is seen. -/
theorem without_keys {A : Argument lam Key Model Safeguards Request} {budget E} {S : Simulator A Shown} {α β ε ζ} (index : A.index = .pure none) (start : S.start = .pure none) :
    IsArgument R A budget E S α β ε ζ := by
  have keys : ∀ {γ : Type} (rest : A.Keys → OracleAlgorithm lam γ), A.withKeys rest = .pure none := fun rest => by unfold Argument.withKeys; rw [index]; rfl
  have traced : ∀ {γ : Type} (rest : A.Keys → Trace lam → OracleAlgorithm lam γ), A.withKeysAndTrace rest = .pure none := fun rest => by unfold Argument.withKeysAndTrace; rw [index]; rfl
  have cheats : ∀ {Answer : Type} judge (Wrong : _ → _ → Answer → Prop) ε, CheatsAtMost A E judge Wrong ε := fun judge Wrong ε tC tP St c p _ _ => by
    rw [traced, Pr_pure _ _ (by simp)]; exact zero_le
  refine ⟨⟨fun model safeguards => ?_, fun model safeguards V Z _ f => ?_⟩, ⟨cheats _ _ _, cheats _ _ _, cheats _ _ _, cheats _ _ _⟩, cheats _ _ _, fun model safeguards t V Z _ _ => ?_⟩
  · rw [openExp, keys, Pr_pure _ _ (by simp)]; exact zero_le
  · rw [realExp, keys]; simp [PrCoins, OracleAlgorithm.run, prob_pure]
  · rw [realExp, keys, idealExp, start, PMF.pure_bind]
    exact ⟨by simp [SD, Pr, PrCoins, OracleAlgorithm.run], by simp [prob_pure]⟩
end Proof
/-- The seven steps are the linked ones on runs that never ask for a link. -/
theorem IsArgumentWithLinks.of_linked {A : Argument lam Key Model Safeguards Request} {L : Linking A} {N links turns E} {S : L.Simulator Shown} {α β ε ζ} (few : N ≤ turns)
    (linked : IsArgument R.withLinks L.argument (renewing links N turns) (L.extractor E) S.linked α β ε ζ) : IsArgumentWithLinks R A L N links turns E S α β ε ζ := by
  refine ⟨⟨⟨fun model safeguards => ?_, fun model safeguards V Z fair f => ?_⟩, ?_, ?_, fun model safeguards t V Z fair bound => ?_⟩, linked⟩
  · exact Proof.openExp_up L model safeguards ▸ linked.completeness.opens model safeguards
  · refine le_trans ?_ (linked.completeness.serves model safeguards (Proof.upStart L V) _ (Proof.fair_up L few fair) f)
    rw [Proof.realExp_up, Proof.PrCoins_map]
    refine prob_mono _ fun out => ?_
    rintro ⟨v, rfl, bad⟩
    exact ⟨_, rfl, fun h => bad (Proof.served_of_up h)⟩
  · obtain ⟨a, b, c, d⟩ := linked.binding
    exact ⟨(Proof.cheats_of_linked L a :), (Proof.cheats_of_linked L b :), (Proof.cheats_of_linked L c :), (Proof.cheats_of_linked L d :)⟩
  · refine Proof.cheats_map (A := A) (E := E) (judge' := fun keys => L.argument.acceptsAll keys.withCommitKeys) (fun x => (x.1, x.2.1, some x.2.2.1, .inr (none, x.2.2.2))) (fun _ _ _ _ => rfl) ?_
      (Proof.cheats_of_linked L linked.soundness :)
    rintro model safeguards x bad ⟨m, hm, s, hs, right⟩
    exact bad ⟨m, hm, s, hs, right _ rfl⟩
  · obtain ⟨near, oneWay⟩ := linked.zeroKnowledge model safeguards t (Proof.upStart L V) _ (Proof.fair_up L few fair)
      fun start => Proof.upWatcher_queryBound L _ t (bound _)
    rw [Proof.idealExp_up] at near oneWay
    rw [Proof.realExp_up] at near
    refine ⟨le_trans (Proof.SD_le (Option.map_injective (Proof.upView_injective L)) (fun T => Proof.Pr_map _ _ _) fun T => Proof.prob_map _ _ _) near, ?_⟩
    rw [Proof.prob_map] at oneWay
    refine le_antisymm (le_trans (prob_mono _ ?_) oneWay.le) zero_le
    rintro out ⟨v, rfl, bad⟩
    exact ⟨_, rfl, bad⟩
/-- An argument with its links, extractor and simulator. -/
structure Named (lam : ℕ) (Key Model Safeguards Request Shown : Type) where
  argument : Argument lam Key Model Safeguards Request
  linking : Linking argument
  extractor : Extractor argument
  simulator : linking.Simulator Shown
/-- The indexer gives no keys. -/
def Named.refusing : Named lam Key Model Safeguards Request Shown :=
  let A : Argument lam Key Model Safeguards Request := ⟨Empty, Empty, Empty, Empty, Empty, Empty, Empty, Empty, Empty, Empty, Empty, .pure none, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
  ⟨A, ⟨Empty, Empty, nofun, nofun, nofun⟩, ⟨nofun, nofun⟩, ⟨⟨Empty, .pure none, nofun, nofun⟩, nofun⟩⟩
/-- **The indexer's check**: keys only if it passes. -/
def Named.ifPasses (Passes : Prop) (keyed : Passes → Named lam Key Model Safeguards Request Shown) : Named lam Key Model Safeguards Request Shown :=
  if passes : Passes then keyed passes else .refusing
def Named.Secure (X : Named lam Key Model Safeguards Request Shown) (R : Relation Key Model Safeguards Request Shown) (N links turns : ℕ) (α : ℝ≥0∞) (β ε : ℕ → ℕ → ℝ≥0∞) (ζ : ℕ → ℝ≥0∞) : Prop :=
  IsArgumentWithLinks R X.argument X.linking N links turns X.extractor X.simulator α β ε ζ
theorem Named.refusing_secure {N links turns α β ε ζ} : (refusing : Named lam Key Model Safeguards Request Shown).Secure R N links turns α β ε ζ :=
  ⟨Proof.without_keys rfl rfl, Proof.without_keys rfl (PMF.pure_map _ _)⟩
theorem Named.ifPasses_secure {Passes keyed N links turns α β ε ζ} (k : ∀ passes : Passes, (keyed passes : Named lam Key Model Safeguards Request Shown).Secure R N links turns α β ε ζ) :
    (ifPasses Passes keyed).Secure R N links turns α β ε ζ := by
  unfold ifPasses; split; exacts [k _, refusing_secure]
theorem Named.ifPasses_givesKeys {Passes} {keyed : Passes → Named lam Key Model Safeguards Request Shown} (k : ∀ passes, (keyed passes).argument.GivesKeys) :
    (ifPasses Passes keyed).argument.GivesKeys ↔ Passes := by
  unfold ifPasses; split
  · exact iff_of_true (k _) ‹_›
  · refine iff_of_false (fun h => ?_) ‹_›
    have one : prob (PMF.pure none) {none} = 0 := h fun _ _ => false
    simp [prob_pure] at one
/-- Security for all inputs, from both forms at each input and keys at the admitted ones. -/
theorem Scheme.WithLinks.isSecure_of {C : Claims} (X : Scheme.WithLinks lam C) {Admits : C.Spec → C.Par → Prop} {E S α β ε ζ}
    (secure : ∀ spec par, let pp := X.derive spec par
      IsArgumentWithLinks (C.relation pp) (X.argument pp) (X.linking pp) (X.requests par) (X.links par) (X.turns par) (E pp) (S pp) α β ε ζ)
    (keys : ∀ spec par, Admits spec par → (X.argument (X.derive spec par)).GivesKeys ∧ Nonempty (C.Key (X.derive spec par)) ∧ 0 < X.requests par) : X.IsSecure Admits E S α β ε ζ :=
  ⟨fun spec par => ⟨(secure spec par).core, keys spec par⟩, fun spec par => (secure spec par).linked⟩
/-- The scheme that has a named argument at each value of the public parameters. -/
def Named.scheme {C : Claims} (derive : C.Spec → C.Par → C.PublicParameters) (named : ∀ pp, Named lam (C.Key pp) (C.Model pp) (C.Safeguards pp) (C.Request pp) (C.Shown pp))
    (requests links turns : C.Par → ℕ) : Scheme.WithLinks lam C :=
  { derive, requests, links, turns, argument := fun pp => (named pp).argument, linking := fun pp => (named pp).linking }
theorem Named.scheme_isSecure {C : Claims} {derive : C.Spec → C.Par → C.PublicParameters} {named : ∀ pp, Named lam (C.Key pp) (C.Model pp) (C.Safeguards pp) (C.Request pp) (C.Shown pp)}
    {requests links turns : C.Par → ℕ} {Admits : C.Spec → C.Par → Prop} {α β ε ζ}
    (secure : ∀ spec par, (named (derive spec par)).Secure (C.relation (derive spec par)) (requests par) (links par) (turns par) α β ε ζ)
    (keys : ∀ spec par, Admits spec par → (named (derive spec par)).argument.GivesKeys ∧ Nonempty (C.Key (derive spec par)) ∧ 0 < requests par) :
    (scheme derive named requests links turns).IsSecure Admits (fun pp => (named pp).extractor) (fun pp => (named pp).simulator) α β ε ζ :=
  Scheme.WithLinks.isSecure_of _ secure keys
end CommitAndProve.Preprocessing
