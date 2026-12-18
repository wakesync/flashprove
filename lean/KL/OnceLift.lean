-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceLift.lean: an argument whose keys and commit proofs are made from those of another argument by public programs. Zero knowledge and completeness carry over. -/
import KL.PathsWrap
noncomputable section
namespace CommitAndProve.Preprocessing
open Wrap Proof Wraps
open scoped ENNReal Classical
variable {K M G Rq Sh : Type} (B B' : Argument 256 K M G Rq)
structure Lifts where
  opening : B.Keys × B.Published → Det (B'.Keys × B'.Published)
  proof : B.Proof → B'.Proof
  state : B.State → B'.State
namespace Lifts
variable {B B'} (X : Lifts B B') {R : Relation K M G Rq Sh} {budget : Budget K Rq}
/-- At this oracle the honest steps of B' are those of B, with the opening between commitments and requests. -/
structure Runs (f : Oracle 256) (names : B.Keys) (keys : B'.Keys) : Prop where
  named : B.index.run f = .pure (some names)
  keyed : B'.index.run f = .pure (some keys)
  same : ∀ p, ((X.opening (names, p)).evaluate f).1 = keys
  commits : ∀ model guard, (B'.commits keys.1 model guard).run f = ((B.commits names.1 model guard).run f).map fun o => (((X.opening (names, o.1)).evaluate f).2, X.state o.2)
  proves : ∀ s key request, (B'.prove (keys.2 key).1 (X.state s) request).run f = ((B.prove (names.2 key).1 s request).run f).map fun o => (X.proof o.1, X.state o.2)
structure Simulates (S : Simulator B Sh) (S' : Simulator B' Sh) where
  state : S.State → S'.State
  start : S'.start = S.start.bind fun o => o.elim (.pure none) fun a => (on S.answer (X.opening a.1) a.2).map fun r => some (r.1, state r.2.2)
  answer : ∀ s q, S'.answer (state s) q = (S.answer s q).map fun o => (o.1, state o.2)
  prove : ∀ s x shown, S'.prove (state s) x shown = (S.prove s x shown).map fun o => (X.proof o.1, state o.2)
def down : AdvVerifier 256 (K × Rq) B'.Proof → AdvVerifier 256 (K × Rq) B.Proof
  | .halt => .halt
  | .query q k => .query q fun r => down (k r)
  | .sample m k => .sample m fun r => down (k r)
  | .request k => .request fun x π => down (k x (X.proof π))
def watcher (V : B'.Watcher) : B.Watcher := fun start => watch (X.opening start) fun i => X.down (V i)
def back (v : B.View) : B'.View := let r := (reread (X.opening v.ivk) v.trace).getD ((X.opening v.ivk).evaluate default, [])
  ⟨r.1, v.sessions.map (Prod.map id X.proof), r.2, v.coins⟩
variable {X} {V : B'.Watcher} {Z : B'.Environment} {model : M} {guard : G}
theorem down_bound (U : AdvVerifier 256 (K × Rq) B'.Proof) : ∀ t, U.QueryBound t → (X.down U).QueryBound t := by
  induction U with
  | halt => exact fun _ _ => bound_halt _
  | query q k ih => exact fun | 0, h => h.elim | t + 1, h => fun r => ih r t (h r)
  | sample m k ih => exact fun t h => bound_sample.2 fun r => ih r t (bound_sample.1 h r)
  | request k ih => exact fun t h => bound_request.2 fun x π => ih _ _ t (bound_request.1 h ..)
theorem fair_back (fair : Fair R B' budget model guard Z) : Fair R B budget model guard (Z ∘ X.back) := fun v x e => by
  have := fair _ _ e; simpa only [back, List.map_map, Function.comp_def, Prod.map_fst, id] using this
section
variable {W : World (K × Rq) B.Proof} {W' : World (K × Rq) B'.Proof} (ψ : W.State → W'.State) (answer : ∀ s q, W'.answer (ψ s) q = (W.answer s q).map fun o => (o.1, ψ o.2))
  (prove : ∀ s x, W'.prove (ψ s) x = (W.prove s x).map fun o => (X.proof o.1, ψ o.2))
include answer prove
theorem loop_back {start i pre} (read : ∀ tr, reread (X.opening start) (pre ++ tr) = some (i, tr)) (U : AdvVerifier 256 (K × Rq) B'.Proof) : ∀ ss tr cs s,
    let run := loop W (Z ∘ X.back) (X.down U) ⟨start, ss, pre ++ tr, cs⟩ s
    loop W' Z U ⟨i, ss.map (Prod.map id X.proof), tr, cs⟩ (ψ s) = run.map X.back ∧ ∀ w ∈ run.support, w.ivk = start ∧ (X.back w).ivk = i ∧ (X.back w).trace ⊆ w.trace := by
  have now ss tr cs : X.back ⟨start, ss, pre ++ tr, cs⟩ = ⟨i, ss.map (Prod.map id X.proof), tr, cs⟩ := by simp only [back, read, Option.getD_some]
  have stop ss tr cs : PMF.pure ⟨i, ss.map (Prod.map id X.proof), tr, cs⟩ = (PMF.pure ⟨start, ss, pre ++ tr, cs⟩).map X.back ∧ ∀ w ∈ (PMF.pure (⟨start, ss, pre ++ tr, cs⟩ : B.View)).support, w.ivk = start ∧ (X.back w).ivk = i ∧ (X.back w).trace ⊆ w.trace :=
    ⟨by rw [PMF.pure_map, now], fun w m => by cases (PMF.mem_support_pure_iff ..).1 m; rw [now]; exact ⟨rfl, rfl, List.subset_append_right ..⟩⟩
  have both {γ} (p : PMF γ) {f : γ → PMF _} {g : γ → PMF B.View} {P : B.View → Prop} (h : ∀ a, f a = (g a).map X.back ∧ ∀ w ∈ (g a).support, P w) : p.bind f = (p.bind g).map X.back ∧ ∀ w ∈ (p.bind g).support, P w :=
    ⟨by rw [PMF.map_bind]; exact congrArg _ (funext fun a => (h a).1), fun w m => let ⟨a, _, y⟩ := (PMF.mem_support_bind_iff ..).1 m; (h a).2 w y⟩
  induction U with
  | halt => exact fun _ _ _ _ => stop ..
  | query q k ih =>
    intro ss tr cs s; simp only [down, loop, answer, PMF.bind_map, Function.comp_def, List.append_assoc]
    exact both _ fun o => ih ..
  | sample m k ih => intro ss tr cs s; simp only [down, loop]; exact both _ fun o => ih ..
  | request k ih =>
    intro ss tr cs s; simp only [down, loop, Function.comp_apply, now]
    obtain _ | x := Z _; · exact stop ..
    simp only [prove, PMF.bind_map, Function.comp_def]
    exact both _ fun o => by have := ih x (X.proof o.1) (ss ++ [(x, o.1)]) tr cs o.2; rw [List.map_append] at this; exact this
theorem start_back (start s) : let run := loop W (Z ∘ X.back) (X.watcher V start) ⟨start, [], [], []⟩ s
    ((on W.answer (X.opening start) s).bind fun r => loop W' Z (V r.1) ⟨r.1, [], [], []⟩ (ψ r.2.2)) = run.map X.back ∧
      ∀ w ∈ run.support, w.ivk = start ∧ (∃ r ∈ (on W.answer (X.opening start) s).support, (X.back w).ivk = r.1) ∧ (X.back w).trace ⊆ w.trace := by
  have k r (m : r ∈ (on W.answer (X.opening start) s).support) := loop_back (Z := Z) ψ answer prove (reread_on _ _ r m) (V r.1) [] [] [] r.2.2
  simp only [watcher, loop_watch, List.nil_append, List.append_nil] at k ⊢
  exact ⟨by rw [PMF.map_bind]; exact bind_same fun r m => (k r m).1, fun w m => let ⟨r, x, y⟩ := (PMF.mem_support_bind_iff ..).1 m; have z := (k r x).2 w y; ⟨z.1, ⟨r, x, z.2.1⟩, z.2.2⟩⟩
end
theorem real_eq {f names keys} (runs : X.Runs f names keys) : let run := (realExp B model guard (X.watcher V) (Z ∘ X.back)).run f
    (realExp B' model guard V Z).run f = run.map (Option.map X.back) ∧ ∀ w, some w ∈ run.support → w.ivk.1 = names ∧ (X.back w).ivk = (X.opening w.ivk).evaluate f := by
  have k (o : B.Published × B.State) := start_back (V := V) (Z := Z) (W := honest B names f) (W' := honest B' keys f) X.state (fun s q => (PMF.pure_map (fun o : _ × B.State => (o.1, X.state o.2)) (f q, s)).symm)
    (fun s x => runs.proves ..) (names, o.1) o.2
  simp only [real_run runs.named, real_run runs.keyed, runs.commits, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, Option.map_some]
  refine ⟨congrArg _ (funext fun o => ?_), fun w m => ?_⟩
  · obtain ⟨_, z⟩ := on_fixed f (X.opening (names, o.1)) o.2; have := (k o).1; erw [z, PMF.pure_bind] at this
    rw [← runs.same o.1] at this ⊢; erw [this, PMF.map_comp]; rfl
  · obtain ⟨o, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨_, y, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨a, ⟨r, b, c⟩, -⟩ := (k o).2 w y; obtain ⟨_, z⟩ := on_fixed f (X.opening (names, o.1)) o.2; erw [z] at b; cases (PMF.mem_support_pure_iff ..).1 b
    rw [a]; exact ⟨rfl, c⟩
theorem ideal_eq {S S'} (T : X.Simulates S S') : let run := idealExp R B S model guard (X.watcher V) (Z ∘ X.back)
    idealExp R B' S' model guard V Z = run.map (Option.map X.back) ∧ ∀ w, some w ∈ run.support → (X.back w).trace ⊆ w.trace := by
  have k (a : (B.Keys × B.Published) × S.State) := start_back (V := V) (Z := Z) (W := ⟨S.State, S.answer, fun s x => S.prove s x (R.shown x.1 model guard x.2)⟩)
    (W' := ⟨S'.State, S'.answer, fun s x => S'.prove s x (R.shown x.1 model guard x.2)⟩) T.state T.answer (fun s x => T.prove ..) a.1 a.2
  simp only [idealExp, T.start, ideal_loop, PMF.bind_bind, PMF.map_bind]
  refine ⟨congrArg _ (funext fun o => ?_), fun w m => ?_⟩
  · obtain _ | a := o; · simp only [Option.elim, PMF.pure_bind, PMF.pure_map, Option.map_none]
    simp only [Option.elim, PMF.bind_map, Function.comp_def, ← PMF.map_bind]
    erw [(k a).1, PMF.map_comp, PMF.map_comp]; rfl
  · obtain ⟨_ | a, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; · cases (PMF.mem_support_pure_iff ..).1 m
    obtain ⟨_, y, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ((k a).2 w y).2.2
/-- **Zero knowledge**, for as many more queries as the opening asks, if the steps agree at all but rare oracles. -/
theorem zeroKnowledge {Good : Oracle 256 → Prop} {δ} (rare : ∀ (a b : OracleAlgorithm 256 (Option B'.View)), (∀ f, Good f → a.run f = b.run f) → ∀ E, Pr a (fun _ => E) ≤ Pr b (fun _ => E) + δ)
    (runs : ∀ f, Good f → ∃ names keys, X.Runs f names keys) {n} (few : ∀ start, Few (X.opening start) n) {S S' ζ} (T : X.Simulates S S') (h : ZeroKnowledge R B budget S ζ) :
    ZeroKnowledge R B' budget S' fun t => ζ (t + n) + δ := by
  intro model guard t V Z fair bound
  obtain ⟨near, once⟩ := h model guard _ (X.watcher V) _ (fair_back (X := X) fair) fun _ => watch_bound (fun _ => down_bound _ _ (bound _)) _ _ (few _)
  obtain ⟨e, sub⟩ := ideal_eq (R := R) (V := V) (Z := Z) (model := model) (guard := guard) T
  rw [e]; refine ⟨iSup_le fun E => ?_, le_antisymm (le_trans ?_ once.le) zero_le⟩
  · obtain ⟨a, b⟩ := max_le_iff.1 ((le_iSup _ (Option.map X.back ⁻¹' E)).trans near)
    have real f (good : Good f) : (realExp B' model guard V Z).run f = ((realExp B model guard (X.watcher V) (Z ∘ X.back)).bind fun o => .pure (o.map X.back)).run f := by
      obtain ⟨_, _, k⟩ := runs f good; rw [(real_eq k).1, run_bind]; rfl
    have u := rare _ _ real E; have v := rare _ _ (fun f good => (real f good).symm) E
    rw [Pr_map] at u v; simp only [prob_map]
    refine max_le (tsub_le_iff_right.2 (u.trans ?_)) (tsub_le_iff_right.2 ((tsub_le_iff_right.1 b).trans ?_))
    · rw [add_right_comm]; exact add_le_add (tsub_le_iff_right.1 a) le_rfl
    · rw [add_assoc, add_comm δ]; exact add_le_add le_rfl v
  · rw [prob_map]; refine prob_on ?_
    rintro (_ | w) m ⟨v, ⟨⟩, bad⟩
    exact ⟨w, rfl, fun k => bad fun q r r' a b => k q r r' (sub w m a) (sub w m b)⟩
/-- **All are served at one oracle**, if what passes under B passes under B'. -/
theorem serves {f names keys α} (runs : X.Runs f names keys) (h : Completeness R B budget α) (fair : Fair R B' budget model guard Z)
    (passes : ∀ p, let q := ((X.opening (names, p)).evaluate f).2
      Passes f (B.verifyModel names.1.1 p.1.1 p.1.2) → Passes f (B.verifySafeguards names.1.2 p.2.1 p.2.2) → (Passes f (B'.verifyModel keys.1.1 q.1.1 q.1.2) ∧ Passes f (B'.verifySafeguards keys.1.2 q.2.1 q.2.2)) ∧
      ∀ key request π, Passes f (B.verify (names.2 key).2 p.1.1 p.2.1 request π) → Passes f (B'.verify (keys.2 key).2 q.1.1 q.2.1 request (X.proof π))) :
    PrCoins f (realExp B' model guard V Z) {out | ∃ v ∈ out, ¬Served B' f v} ≤ α := by
  refine le_trans ?_ (h.serves model guard (X.watcher V) _ (fair_back (X := X) fair) f)
  obtain ⟨e, k⟩ := real_eq (V := V) (Z := Z) (model := model) (guard := guard) runs
  unfold PrCoins; rw [e, prob_map]; refine prob_on ?_
  rintro (_ | ⟨⟨_, p⟩, ss, tr, cs⟩) m ⟨v, ⟨⟩, bad⟩
  obtain ⟨rfl, b⟩ := k _ m
  refine ⟨_, rfl, fun g => bad ?_⟩
  obtain ⟨u, v⟩ := passes p g.1.1 g.1.2
  unfold Served; rw [b, show (X.opening _).evaluate f = (keys, _) from Prod.ext (runs.same p) rfl]
  exact ⟨u, List.forall_mem_map.2 fun s m => v _ _ _ (g.2 s m)⟩
end Lifts
end CommitAndProve.Preprocessing
