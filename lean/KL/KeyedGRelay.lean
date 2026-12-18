-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRelay.lean: an argument whose keys, commitments and proofs are those of another, laid out anew with what was published. No query is added, so zero knowledge and completeness carry over as they are. After KL/OnceLift. -/
import KL.PathsWrap
noncomputable section
namespace CommitAndProve.Preprocessing
open Wrap Proof Wraps
open scoped ENNReal Classical
variable {K M G Rq Sh : Type} (B B' : Argument 256 K M G Rq)
structure Relays where
  keys : B.Keys → B'.Keys
  published : B.Published → B'.Published
  proof : B.Published → K → B.Proof → B'.Proof
  state : B.Published → B.State → B'.State
namespace Relays
variable {B B'} (X : Relays B B') {R : Relation K M G Rq Sh} {budget : Budget K Rq}
/-- At this oracle the honest steps of B' are those of B. -/
structure Runs (f : Oracle 256) (names : B.Keys) : Prop where
  named : B.index.run f = .pure (some names)
  keyed : B'.index.run f = .pure (some (X.keys names))
  commits : ∀ model guard, (B'.commits (X.keys names).1 model guard).run f = ((B.commits names.1 model guard).run f).map fun o => (X.published o.1, X.state o.1 o.2)
  proves : ∀ p s key request, (B'.prove ((X.keys names).2 key).1 (X.state p s) request).run f = ((B.prove (names.2 key).1 s request).run f).map fun o => (X.proof p key o.1, X.state p o.2)
def start (i : B.Keys × B.Published) : B'.Keys × B'.Published := (X.keys i.1, X.published i.2)
structure Simulates (S : Simulator B Sh) (S' : Simulator B' Sh) where
  state : B.Published → S.State → S'.State
  start : S'.start = S.start.map (Option.map fun a => (X.start a.1, state a.1.2 a.2))
  answer : ∀ p s q, S'.answer (state p s) q = (S.answer s q).map fun o => (o.1, state p o.2)
  prove : ∀ p s x shown, S'.prove (state p s) x shown = (S.prove s x shown).map fun o => (X.proof p x.1 o.1, state p o.2)
def down (i : B.Published) : AdvVerifier 256 (K × Rq) B'.Proof → AdvVerifier 256 (K × Rq) B.Proof
  | .halt => .halt
  | .query q k => .query q fun r => down i (k r)
  | .sample m k => .sample m fun r => down i (k r)
  | .request k => .request fun x π => down i (k x (X.proof i x.1 π))
def watcher (V : B'.Watcher) : B.Watcher := fun i => X.down i.2 (V (X.start i))
def back (v : B.View) : B'.View := ⟨X.start v.ivk, v.sessions.map fun s => (s.1, X.proof v.ivk.2 s.1.1 s.2), v.trace, v.coins⟩
variable {X} {V : B'.Watcher} {Z : B'.Environment} {model : M} {guard : G}
theorem down_bound (i) (U : AdvVerifier 256 (K × Rq) B'.Proof) : ∀ t, U.QueryBound t → (X.down i U).QueryBound t := by
  induction U with
  | halt => exact fun _ _ => bound_halt _
  | query q k ih => exact fun | 0, h => h.elim | t + 1, h => fun r => ih r t (h r)
  | sample m k ih => exact fun t h => bound_sample.2 fun r => ih r t (bound_sample.1 h r)
  | request k ih => exact fun t h => bound_request.2 fun x π => ih _ _ t (bound_request.1 h ..)
theorem fair_back (fair : Fair R B' budget model guard Z) : Fair R B budget model guard (Z ∘ X.back) := fun v x e => by
  have := fair _ _ e; simpa only [back, List.map_map, Function.comp_def] using this
theorem loop_back {W : World (K × Rq) B.Proof} {W' : World (K × Rq) B'.Proof} (i : B.Keys × B.Published) (ψ : W.State → W'.State) (answer : ∀ s q, W'.answer (ψ s) q = (W.answer s q).map fun o => (o.1, ψ o.2))
    (prove : ∀ s x, W'.prove (ψ s) x = (W.prove s x).map fun o => (X.proof i.2 x.1 o.1, ψ o.2)) (U : AdvVerifier 256 (K × Rq) B'.Proof) : ∀ ss tr cs s,
    let run := loop W (Z ∘ X.back) (X.down i.2 U) ⟨i, ss, tr, cs⟩ s
    loop W' Z U (X.back ⟨i, ss, tr, cs⟩) (ψ s) = run.map X.back ∧ ∀ w ∈ run.support, w.ivk = i := by
  have stop (v : B.View) (e : v.ivk = i) : PMF.pure (X.back v) = (PMF.pure v).map X.back ∧ ∀ w ∈ (PMF.pure v).support, w.ivk = i :=
    ⟨by rw [PMF.pure_map], fun w m => by cases (PMF.mem_support_pure_iff ..).1 m; exact e⟩
  have both {γ} (p : PMF γ) {f : γ → PMF _} {g : γ → PMF B.View} {P : B.View → Prop} (h : ∀ a, f a = (g a).map X.back ∧ ∀ w ∈ (g a).support, P w) : p.bind f = (p.bind g).map X.back ∧ ∀ w ∈ (p.bind g).support, P w :=
    ⟨by rw [PMF.map_bind]; exact congrArg _ (funext fun a => (h a).1), fun w m => let ⟨a, _, y⟩ := (PMF.mem_support_bind_iff ..).1 m; (h a).2 w y⟩
  induction U with
  | halt => exact fun _ _ _ _ => stop _ rfl
  | query q k ih =>
    intro ss tr cs s; simp only [down, loop, answer, PMF.bind_map, Function.comp_def]
    exact both _ fun o => ih o.1 ss (tr ++ [(q, o.1)]) cs o.2
  | sample m k ih => intro ss tr cs s; simp only [down, loop]; exact both _ fun o => ih o ss tr (cs ++ [o.1]) s
  | request k ih =>
    intro ss tr cs s; simp only [down, loop, Function.comp_apply]
    obtain _ | x := Z _; · exact stop _ rfl
    simp only [prove, PMF.bind_map, Function.comp_def]
    exact both _ fun o => by have := ih x (X.proof i.2 x.1 o.1) (ss ++ [(x, o.1)]) tr cs o.2; rw [back, List.map_append] at this; exact this
theorem real_eq {f names} (runs : X.Runs f names) : let run := (realExp B model guard (X.watcher V) (Z ∘ X.back)).run f
    (realExp B' model guard V Z).run f = run.map (Option.map X.back) ∧ ∀ w, some w ∈ run.support → w.ivk.1 = names := by
  have k (o : B.Published × B.State) := loop_back (X := X) (Z := Z) (W := honest B names f) (W' := honest B' (X.keys names) f) (names, o.1) (X.state o.1) (fun s q => (PMF.pure_map (fun y : _ × B.State => (y.1, X.state o.1 y.2)) (f q, s)).symm)
    (fun s x => runs.proves ..) (V (X.start (names, o.1))) [] [] [] o.2
  simp only [real_run runs.named, real_run runs.keyed, runs.commits, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, Option.map_some]
  refine ⟨congrArg _ (funext fun o => ?_), fun w m => ?_⟩
  · erw [(k o).1, PMF.map_comp]; rfl
  · obtain ⟨o, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨_, y, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 m
    rw [(k o).2 w y]
theorem ideal_eq {S S'} (T : X.Simulates S S') : idealExp R B' S' model guard V Z = (idealExp R B S model guard (X.watcher V) (Z ∘ X.back)).map (Option.map X.back) := by
  simp only [idealExp, T.start, ideal_loop, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun o => ?_)
  obtain _ | a := o; · simp only [Function.comp_def, PMF.pure_map, Option.map_none]
  have k := loop_back (X := X) (Z := Z) (W := ⟨S.State, S.answer, fun s x => S.prove s x (R.shown x.1 model guard x.2)⟩)
    (W' := ⟨S'.State, S'.answer, fun s x => S'.prove s x (R.shown x.1 model guard x.2)⟩) a.1 (T.state a.1.2) (T.answer _) (fun s x => T.prove ..) (V (X.start a.1)) [] [] [] a.2
  simp only [Function.comp_def, Option.map_some]
  erw [k.1, PMF.map_comp, PMF.map_comp]; rfl
/-- **Zero knowledge**, at the same error. -/
theorem zeroKnowledge (runs : ∀ f, ∃ names, X.Runs f names) {S S' ζ} (T : X.Simulates S S') (h : ZeroKnowledge R B budget S ζ) : ZeroKnowledge R B' budget S' ζ := by
  intro model guard t V Z fair bound
  obtain ⟨near, once⟩ := h model guard _ (X.watcher V) _ (fair_back (X := X) fair) fun _ => down_bound _ _ _ (bound _)
  rw [ideal_eq T]; refine ⟨le_trans (iSup_le fun E => le_iSup_of_le (Option.map X.back ⁻¹' E) (le_of_eq ?_)) near, le_antisymm (le_trans ?_ once.le) zero_le⟩
  · have : Pr (realExp B' model guard V Z) (fun _ => E) = Pr (realExp B model guard (X.watcher V) (Z ∘ X.back)) fun _ => Option.map X.back ⁻¹' E := MeasureTheory.lintegral_congr fun f => by
      obtain ⟨_, k⟩ := runs f; unfold PrCoins; rw [(real_eq k).1, prob_map]
    simp only [this, prob_map]
  · rw [prob_map]; refine prob_on ?_
    rintro (_ | w) - ⟨v, ⟨⟩, bad⟩
    exact ⟨w, rfl, bad⟩
/-- **Completeness**, if what passes under B passes under B'. -/
theorem completeness {α} (h : Completeness R B budget α) (runs : ∀ f, ∃ names, X.Runs f names ∧ (∀ model guard, (B'.opens (X.keys names).1 model guard).run f = (B.opens names.1 model guard).run f) ∧
    ∀ p, let q := X.published p; let keys := X.keys names
      Passes f (B.verifyModel names.1.1 p.1.1 p.1.2) → Passes f (B.verifySafeguards names.1.2 p.2.1 p.2.2) → (Passes f (B'.verifyModel keys.1.1 q.1.1 q.1.2) ∧ Passes f (B'.verifySafeguards keys.1.2 q.2.1 q.2.2)) ∧
      ∀ key request π, Passes f (B.verify (names.2 key).2 p.1.1 p.2.1 request π) → Passes f (B'.verify (keys.2 key).2 q.1.1 q.2.1 request (X.proof p key π))) : Completeness R B' budget α := by
  refine ⟨fun model guard => le_trans (le_of_eq (MeasureTheory.lintegral_congr fun f => congrArg (prob · _) ?_)) (h.opens model guard), fun model guard V Z fair f => ?_⟩
  · obtain ⟨_, k, opens, -⟩ := runs f
    simp only [openExp, Argument.withKeys, run_bind, k.named, k.keyed, OracleAlgorithm.run, PMF.pure_bind]
    exact congrArg (PMF.bind · fun a => .pure (some a)) (opens ..)
  obtain ⟨names, k, -, passes⟩ := runs f
  refine le_trans ?_ (h.serves model guard (X.watcher V) _ (fair_back (X := X) fair) f)
  obtain ⟨e, k⟩ := real_eq (V := V) (Z := Z) (model := model) (guard := guard) k
  unfold PrCoins; rw [e, prob_map]; refine prob_on ?_
  rintro (_ | ⟨⟨_, p⟩, ss, tr, cs⟩) m ⟨v, ⟨⟩, bad⟩
  obtain rfl := k _ m
  refine ⟨_, rfl, fun g => bad ?_⟩
  obtain ⟨u, v⟩ := passes p g.1.1 g.1.2
  exact ⟨u, List.forall_mem_map.2 fun s m => v _ _ _ (g.2 s m)⟩
/-- **A cheat is one below**, on commitments that are read back. -/
theorem cheats (index : B'.index = B.index.bind fun o => .pure (o.map X.keys)) (plain plain' : B'.Commitment → B.Commitment) {E : Extractor B} {E' : Extractor B'} {A : Type} {judge judge' Wrong Wrong' ε}
    (h : CheatsAtMost B E (Answer := A) judge Wrong ε) (judges : ∀ k c c' a, judge' (X.keys k) c c' a = judge k (plain c) (plain' c') a)
    (wrong : ∀ k c c' tr a, Wrong' (E'.model (X.keys k).1.1 c tr) (E'.safeguards (X.keys k).1.2 c' tr) a → Wrong (E.model k.1.1 (plain c) tr) (E.safeguards k.1.2 (plain' c') tr) a) : CheatsAtMost B' E' judge' Wrong' ε := by
  intro a b St committer prover x y
  refine le_trans (MeasureTheory.lintegral_mono fun f => ?_) (h a b St (fun k => (committer (X.keys k)).bind fun o => .pure (plain o.1, plain' o.2.1, o.2.2)) prover (fun _ => queryBound_map _ _ _ (x _)) y)
  simp only [PrCoins, Argument.withKeysAndTrace, index, withTrace_map, bind, pure, run_bind, OracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind, prob_bind]
  refine expect_mono _ fun | (none, _) => by simp [OracleAlgorithm.run, prob_pure] | (some k, first) => ?_
  simp only [Option.map_some, run_bind, OracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind, prob_bind, judges]
  refine expect_mono _ fun o => expect_mono _ fun π => expect_mono _ fun yes => ?_
  simp only [prob_pure]; split_ifs with u v; exacts [le_rfl, absurd (by obtain ⟨_, ⟨⟩, p, q⟩ := u; exact ⟨_, rfl, p, wrong _ _ _ _ _ q⟩) v, zero_le, le_rfl]
end Relays
end CommitAndProve.Preprocessing
