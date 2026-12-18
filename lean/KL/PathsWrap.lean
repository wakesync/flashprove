-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsWrap.lean: an argument whose indexer works, and whose proofs are those of another argument written anew from public things. Completeness, binding and zero knowledge carry over. -/
import KL.PathsLoop
noncomputable section
namespace CommitAndProve.Preprocessing
open Wrap Proof
open scoped ENNReal Classical
variable {K K' M G Rq Sh : Type} (B : Argument 256 K M G Rq) (B' : Argument 256 K' M G Rq)
def Argument.commits (keys : B.ModelKey × B.SafeguardsKey) (model : M) (guard : G) : OracleAlgorithm 256 (B.Published × B.State) :=
  (B.commitModel keys.1 model).bind fun a => (B.commitSafeguards keys.2 a.2.2 guard).bind fun b => .pure (((a.1, a.2.1), b.1, b.2.1), b.2.2)
def Argument.opens (keys : B.ModelKey × B.SafeguardsKey) (model : M) (guard : G) : OracleAlgorithm 256 Bool :=
  (B.commitModel keys.1 model).bind fun a => (B.commitSafeguards keys.2 a.2.2 guard).bind fun b =>
    (B.opensModel keys.1 a.1 model (B.modelCoins a.2.2)).bind fun x => (B.opensSafeguards keys.2 b.1 guard (B.safeguardsCoins b.2.2)).bind fun y => .pure (x && y)
/-- B's keys are names. B' indexes, names a key of B for each of its own, and rewrites B's proofs. -/
structure Wraps where
  Held : Type
  names : B.Keys
  index : Det Held
  keys : Held → B'.Keys
  published : B.Published → B'.Published
  up : B'.Keys → K' → K
  down : K → K'
  paste : B'.Keys × B'.Published → K' × Rq → B.Proof → Det B'.Proof
  state : Held → B.Published → B.State → B'.State
  (first each turns : ℕ)
  named : B.index = .pure (some names)
  indexed : B'.index = (alg index).bind fun held => .pure (some (keys held))
  same : ∀ all key, down (up all key) = key
  few : Few index first ∧ ∀ start x π, Few (paste start x π) each
  commits : ∀ f held model guard, (B'.commits (keys held).1 model guard).run f = ((B.commits names.1 model guard).run f).map fun o => (published o.1, state held o.1 o.2)
  proves : ∀ f held p s key request, (B'.prove ((keys held).2 key).1 (state held p s) request).run f =
    ((B.prove (names.2 (up (keys held) key)).1 s request).run f).map fun o => ((paste (keys held, published p) (key, request) o.1).evaluate f, state held p o.2)
namespace Wraps
variable {B B'} (X : Wraps B B') {R : Relation K M G Rq Sh} {R' : Relation K' M G Rq Sh} {budget : Budget K Rq} {budget' : Budget K' Rq}
/-- What is right and served under B' is so under B. -/
structure Carries (R : Relation K M G Rq Sh) (R' : Relation K' M G Rq Sh) (budget : Budget K Rq) (budget' : Budget K' Rq) : Prop where
  holds : ∀ all key m g r, R'.holds key m g r → R.holds (X.up all key) m g r
  takes : ∀ all key r, R'.takes key r → R.takes (X.up all key) r
  shown : ∀ all key m g r, R.shown (X.up all key) m g r = R'.shown key m g r
  serves : ∀ all served x, budget' (List.map (Prod.map X.down id) served) x → budget served (X.up all x.1, x.2) ∧ served.length < X.turns
/-- The simulator runs B's, and answers the queries of indexer and rewriting through it. -/
structure Simulates (S : Simulator B Sh) (S' : Simulator B' Sh) where
  state : X.Held → B.Published → S.State → S'.State
  start : S'.start = S.start.bind fun o => o.elim (.pure none) fun a => (on S.answer X.index a.2).map fun r => some ((X.keys r.1, X.published a.1.2), state r.1 a.1.2 r.2.2)
  answer : ∀ held p s q, S'.answer (state held p s) q = (S.answer s q).map fun o => (o.1, state held p o.2)
  prove : ∀ held p s x shown, S'.prove (state held p s) x shown = (S.prove s (X.up (X.keys held) x.1, x.2) shown).bind fun o =>
    (on S.answer (X.paste (X.keys held, X.published p) x o.1) o.2).map fun r => (r.1, state held p r.2.2)

variable (V : B'.Watcher) (Z : B'.Environment)
def watcher : B.Watcher := fun start => watch X.index fun held => let i := (X.keys held, X.published start.2); compile (Prod.map X.down id) (X.paste i) (V i) X.turns
def back (v : B.View) : B'.View := let r := (reread X.index v.trace).getD (X.index.evaluate default, []); let i := (X.keys r.1, X.published v.ivk.2)
  replay (Prod.map X.down id) (X.paste i) (V i) ⟨i, [], [], []⟩ v.sessions r.2 v.coins
def asker : B.Environment := fun v => let u := X.back V v
  if u.sessions.map (·.1) = v.sessions.map (Prod.map X.down id ·.1) then (Z u).map (Prod.map (X.up u.ivk.1) id) else none
variable {X V Z}
theorem watcher_bound {t} (h : ∀ start, (V start).QueryBound t) (start) : (X.watcher V start).QueryBound (t + X.turns * X.each + X.first) :=
  watch_bound (fun _ => compile_bound _ _ (X.few.2 _) _ _ _ (h _)) _ _ X.few.1
variable (C : X.Carries R R' budget budget') {model : M} {guard : G} (fair : Fair R' B' budget' model guard Z)
include C fair
theorem asker_fair : Fair R B budget model guard (X.asker V Z) := fun v x e => by
  simp only [asker, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at e
  obtain ⟨a, y, b, rfl⟩ := e; obtain ⟨c, t, d⟩ := fair _ _ b
  exact ⟨C.holds _ _ _ _ _ c, C.takes _ _ _ t, (C.serves _ _ y (by rw [List.map_map]; exact a ▸ d)).1⟩
theorem start_eq {W : World (K × Rq) B.Proof} {W' : X.Held → World (K' × Rq) B'.Proof} (start : B.Keys × B.Published) (ψ : ∀ held, W.State → (W' held).State) {Rel : X.Held → B.View → B'.View → Prop}
    (answer : ∀ held s q, (W' held).answer (ψ held s) q = (W.answer s q).map fun o => (o.1, ψ held o.2))
    (prove : ∀ held s x, (W' held).prove (ψ held s) x = (W.prove s (X.up (X.keys held) x.1, x.2)).bind fun o => (on W.answer (X.paste (X.keys held, X.published start.2) x o.1) o.2).map fun r => (r.1, ψ held r.2.2))
    (begun : ∀ held tr, Rel held ⟨start, [], tr, []⟩ ⟨(X.keys held, X.published start.2), [], [], []⟩)
    (asked : ∀ held v u e, Rel held v u → Rel held { v with trace := v.trace ++ [e] } { u with trace := u.trace ++ [e] }) (drawn : ∀ held v u c, Rel held v u → Rel held { v with coins := v.coins ++ [c] } { u with coins := u.coins ++ [c] })
    (served : ∀ held v u x π s, ∀ r ∈ (on W.answer (X.paste (X.keys held, X.published start.2) x π) s).support, Rel held v u →
      Rel held { v with sessions := v.sessions ++ [((X.up (X.keys held) x.1, x.2), π)], trace := v.trace ++ r.2.1 } { u with sessions := u.sessions ++ [(x, r.1)] }) (s) :
    let run := loop W (X.asker V Z) (X.watcher V start) ⟨start, [], [], []⟩ s
    ((on W.answer X.index s).bind fun r => let i := (X.keys r.1, X.published start.2); loop (W' r.1) Z (V i) ⟨i, [], [], []⟩ (ψ r.1 r.2.2)) = run.map (X.back V) ∧
      ∀ w ∈ run.support, ∃ r ∈ (on W.answer X.index s).support, Rel r.1 w (X.back V w) := by
  have k r (m : r ∈ (on W.answer X.index s).support) := loop_eq (ψ r.1) (up := Prod.map (X.up (X.keys r.1)) id) (down := Prod.map X.down id) (back := X.back V) (Z := X.asker V Z) (Z' := Z) (turns := X.turns)
    (start := (X.keys r.1, X.published start.2)) (Rel := Rel r.1) (fun x => Prod.ext (X.same ..) rfl) (answer _) (prove _)
    (fun u x e => by simpa using (C.serves (X.keys r.1) (u.sessions.map (Prod.map (X.up (X.keys r.1)) id ·.1)) x (by simpa [Function.comp_def, Prod.map, X.same] using (fair _ _ e).2.2)).2)
    (fun v a b => by rw [asker, if_pos b, a]) (asked _) (drawn _) (served _) (V (X.keys r.1, X.published start.2)) X.turns ⟨_, [], [], []⟩ ⟨start, [], r.2.1, []⟩ r.2.2 (Nat.le_add_right ..) rfl rfl (begun ..)
    fun ss tr cs => by simp only [back, reread_on _ _ r m, Option.getD_some, List.nil_append]
  simp only [watcher, loop_watch, List.nil_append]
  exact ⟨by rw [PMF.map_bind]; exact bind_same fun r m => (k r m).1, fun w m => let ⟨r, x, y⟩ := (PMF.mem_support_bind_iff ..).1 m; ⟨r, x, (k r x).2 w y⟩⟩
omit C fair
def honest (A : Argument 256 K M G Rq) (keys : A.Keys) (f : Oracle 256) : World (K × Rq) A.Proof := ⟨A.State, fun s q => .pure (f q, s), fun s x => (A.prove (keys.2 x.1).1 s x.2).run f⟩
theorem real_loop {A : Argument 256 K M G Rq} (Z : A.Environment) (f) (V : AdvVerifier 256 (K × Rq) A.Proof) : ∀ v s, (realLoop A Z V v s).run f = loop (honest A v.ivk.1 f) Z V v s := by
  induction V with
  | halt => exact fun _ _ => rfl
  | query q k ih => exact fun v s => (ih ..).trans (by rw [loop]; erw [PMF.pure_bind])
  | sample m k ih => exact fun v s => congrArg _ (funext fun _ => ih ..)
  | request k ih =>
    intro v s; rw [realLoop, loop]; cases Z v; rfl
    exact (run_bind ..).trans (congrArg _ (funext fun _ => ih ..))
theorem ideal_loop {A : Argument 256 K M G Rq} (S : Simulator A Sh) (shown) (Z : A.Environment) (V : AdvVerifier 256 (K × Rq) A.Proof) :
    ∀ v s, idealLoop A S shown Z V v s = loop ⟨S.State, S.answer, fun s x => S.prove s x (shown x)⟩ Z V v s := by
  induction V with
  | halt => exact fun _ _ => rfl
  | query q k ih | sample q k ih => exact fun v s => congrArg _ (funext fun _ => ih ..)
  | request k ih => intro v s; rw [idealLoop, loop]; cases Z v; exacts [rfl, congrArg (PMF.bind _) (funext fun _ => ih ..)]
theorem real_run {A : Argument 256 K M G Rq} {f keys} (h : A.index.run f = .pure (some keys)) (V : A.Watcher) (Z) : (realExp A model guard V Z).run f =
    ((A.commits keys.1 model guard).run f).bind fun o => (loop (honest A keys f) Z (V (keys, o.1)) ⟨(keys, o.1), [], [], []⟩ o.2).map some := by
  simp only [realExp, Argument.withKeys, Argument.commits, bind, run_bind, h, PMF.pure_bind, PMF.bind_bind, real_loop, OracleAlgorithm.run]; rfl
theorem index_run (f) : B'.index.run f = .pure (some (X.keys (X.index.evaluate f))) := by rw [X.indexed, run_bind, run_alg, PMF.pure_bind]; rfl
include C fair
theorem real_eq (f) {Rel : B.Published → B.View → B'.View → Prop} (begun : ∀ p tr, Rel p ⟨(X.names, p), [], tr, []⟩ ⟨(X.keys (X.index.evaluate f), X.published p), [], [], []⟩)
    (asked : ∀ p v u e, Rel p v u → Rel p { v with trace := v.trace ++ [e] } { u with trace := u.trace ++ [e] }) (drawn : ∀ p v u c, Rel p v u → Rel p { v with coins := v.coins ++ [c] } { u with coins := u.coins ++ [c] })
    (served : ∀ p v u x π tr, let all := X.keys (X.index.evaluate f); Rel p v u →
      Rel p { v with sessions := v.sessions ++ [((X.up all x.1, x.2), π)], trace := v.trace ++ tr } { u with sessions := u.sessions ++ [(x, (X.paste (all, X.published p) x π).evaluate f)] }) :
    let run := (realExp B model guard (X.watcher V) (X.asker V Z)).run f
    (realExp B' model guard V Z).run f = run.map (Option.map (X.back V)) ∧ ∀ w, some w ∈ run.support → ∃ p, Rel p w (X.back V w) := by
  have k (o : B.Published × B.State) := let p := o; start_eq (V := V) C fair (W := honest B X.names f) (W' := fun held => honest B' (X.keys held) f) (X.names, o.1) (fun held => X.state held o.1)
    (Rel := fun held v u => held = X.index.evaluate f → Rel o.1 v u) (fun held s q => (PMF.pure_map (fun o : _ × B.State => (o.1, X.state held p.1 o.2)) (f q, s)).symm)
    (fun held s x => (X.proves ..).trans (congrArg _ (funext fun a => by obtain ⟨_, e⟩ := on_fixed f (X.paste (X.keys held, X.published o.1) x a.1) a.2; erw [e, PMF.pure_map]; rfl)))
    (fun _ _ e => e ▸ begun ..) (fun _ _ _ _ r e => asked _ _ _ _ (r e)) (fun _ _ _ _ r e => drawn _ _ _ _ (r e))
    (fun held _ _ x π s r m a e => by obtain ⟨_, z⟩ := on_fixed f (X.paste (X.keys held, X.published o.1) x π) s; erw [z] at m; cases (PMF.mem_support_pure_iff ..).1 m; subst e; exact served _ _ _ _ _ _ (a rfl)) o.2
  simp only [real_run (index_run (X := X) f), real_run (congrArg (·.run f) X.named), X.commits, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, Option.map_some]
  refine ⟨congrArg _ (funext fun o => ?_), fun w m => ?_⟩
  · obtain ⟨_, z⟩ := on_fixed f X.index o.2; have := (k o).1; erw [z, PMF.pure_bind] at this
    erw [this, PMF.map_comp]; rfl
  · obtain ⟨o, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨_, y, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨r, a, b⟩ := (k o).2 w y; obtain ⟨_, z⟩ := on_fixed f X.index o.2; erw [z] at a; cases (PMF.mem_support_pure_iff ..).1 a
    exact ⟨_, b rfl⟩
theorem ideal_eq {S S'} (T : X.Simulates S S') : let run := idealExp R B S model guard (X.watcher V) (X.asker V Z)
    idealExp R' B' S' model guard V Z = run.map (Option.map (X.back V)) ∧ ∀ w, some w ∈ run.support → (X.back V w).trace ⊆ w.trace := by
  have k (a : (B.Keys × B.Published) × S.State) := start_eq (V := V) C fair (W := ⟨S.State, S.answer, fun s x => S.prove s x (R.shown x.1 model guard x.2)⟩)
    (W' := fun _ => ⟨S'.State, S'.answer, fun s x => S'.prove s x (R'.shown x.1 model guard x.2)⟩) a.1 (fun held => T.state held a.1.2) (Rel := fun _ v u => u.trace ⊆ v.trace) (fun _ => T.answer _ _)
    (fun held s x => (T.prove ..).trans (by simp only [C.shown])) (fun _ _ => List.nil_subset _) (fun _ _ _ _ r => List.append_subset.2 ⟨List.subset_append_of_subset_left _ r, List.subset_append_right ..⟩)
    (fun _ _ _ _ => id) (fun _ _ _ _ _ _ _ _ => List.subset_append_of_subset_left _) a.2
  simp only [idealExp, T.start, ideal_loop, PMF.bind_bind, PMF.map_bind]
  refine ⟨congrArg _ (funext fun o => ?_), fun w m => ?_⟩
  · obtain _ | a := o; · simp only [Option.elim, PMF.pure_bind, PMF.pure_map, Option.map_none]
    simp only [Option.elim, PMF.bind_map, Function.comp_def, ← PMF.map_bind]
    erw [(k a).1, PMF.map_comp, PMF.map_comp]; rfl
  · obtain ⟨_ | a, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; · cases (PMF.mem_support_pure_iff ..).1 m
    obtain ⟨_, y, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ((k a).2 w y).choose_spec.2
omit C fair
theorem prob_on {α} {p : PMF α} {E F : Set α} (h : ∀ a ∈ p.support, a ∈ E → a ∈ F) : prob p E ≤ prob p F := p.toOuterMeasure_mono fun a m => h a m.2 m.1
/-- **Zero knowledge**, for as many more queries as indexer and rewritings ask. -/
theorem zeroKnowledge (C : X.Carries R R' budget budget') {S S' ζ} (T : X.Simulates S S') (h : ZeroKnowledge R B budget S ζ) : ZeroKnowledge R' B' budget' S' fun t => ζ (t + X.turns * X.each + X.first) := by
  intro model guard t V Z fair bound
  obtain ⟨near, once⟩ := h model guard _ (X.watcher V) _ (asker_fair (V := V) C fair) (watcher_bound bound)
  obtain ⟨e, sub⟩ := ideal_eq (V := V) C fair T
  rw [e]; refine ⟨le_trans (iSup_le fun E => le_iSup_of_le (Option.map (X.back V) ⁻¹' E) (le_of_eq ?_)) near, le_antisymm (le_trans ?_ once.le) zero_le⟩
  · have : Pr (realExp B' model guard V Z) (fun _ => E) = Pr (realExp B model guard (X.watcher V) (X.asker V Z)) fun _ => Option.map (X.back V) ⁻¹' E := MeasureTheory.lintegral_congr fun f => by
      unfold PrCoins; rw [(real_eq (Rel := fun _ _ _ => True) C fair f (fun _ _ => trivial) (fun _ _ _ _ => id) (fun _ _ _ _ => id) fun _ _ _ _ _ _ => id).1, prob_map]
    simp only [this, prob_map]
  · rw [prob_map]; refine prob_on ?_
    rintro (_ | w) m ⟨v, ⟨⟩, bad⟩
    exact ⟨w, rfl, fun k => bad fun q r r' a b => k q r r' (sub w m a) (sub w m b)⟩
/-- **Completeness**, if what passes under B passes, rewritten, under the honest keys. -/
theorem completeness (C : X.Carries R R' budget budget') {α} (h : Completeness R B budget α) (opens : ∀ f held model guard, (B'.opens (X.keys held).1 model guard).run f = (B.opens X.names.1 model guard).run f)
    (passes : ∀ f p, let all := X.keys (X.index.evaluate f); let q := X.published p
      (Passes f (B.verifyModel X.names.1.1 p.1.1 p.1.2) → Passes f (B'.verifyModel all.1.1 q.1.1 q.1.2)) ∧ (Passes f (B.verifySafeguards X.names.1.2 p.2.1 p.2.2) → Passes f (B'.verifySafeguards all.1.2 q.2.1 q.2.2)) ∧
      ∀ key request π, Passes f (B.verify (X.names.2 (X.up all key)).2 p.1.1 p.2.1 request π) → Passes f (B'.verify (all.2 key).2 q.1.1 q.2.1 request ((X.paste (all, q) (key, request) π).evaluate f))) :
    Completeness R' B' budget' α := by
  refine ⟨fun model guard => le_trans (le_of_eq (MeasureTheory.lintegral_congr fun f => congrArg (prob · _) ?_)) (h.opens model guard), fun model guard V Z fair f => ?_⟩
  · simp only [openExp, Argument.withKeys, run_bind, index_run (X := X), X.named, OracleAlgorithm.run, PMF.pure_bind]
    exact congrArg (PMF.bind · fun a => .pure (some a)) (opens ..)
  refine le_trans ?_ (h.serves model guard (X.watcher V) _ (asker_fair (V := V) C fair) f)
  let all := X.keys (X.index.evaluate f)
  obtain ⟨e, k⟩ := real_eq (V := V) C fair f (Rel := fun p v u => (v.ivk = (X.names, p) ∧ u.ivk = (all, X.published p)) ∧ ((∀ s ∈ v.sessions, Passes f (B.verify (X.names.2 s.1.1).2 p.1.1 p.2.1 s.1.2 s.2)) →
      ∀ s ∈ u.sessions, Passes f (B'.verify (all.2 s.1.1).2 (X.published p).1.1 (X.published p).2.1 s.1.2 s.2))) (fun _ _ => ⟨⟨rfl, rfl⟩, fun _ => nofun⟩) (fun _ _ _ _ => id) (fun _ _ _ _ => id)
    fun p _ _ x π _ r => ⟨r.1, fun a => List.forall_mem_append.2 ⟨r.2 fun s m => a s (List.mem_append_left _ m), List.forall_mem_singleton.2 ((passes f p).2.2 _ _ _ (a _ (List.mem_append_right _ (.head _))))⟩⟩
  unfold PrCoins; rw [e, prob_map]; refine prob_on ?_
  rintro (_ | w) m ⟨v, ⟨⟩, bad⟩
  obtain ⟨p, ⟨a, b⟩, c⟩ := k w m
  refine ⟨w, rfl, fun g => bad ?_⟩
  unfold Served at g ⊢; rw [a] at g; rw [b]
  exact ⟨⟨(passes f p).1 g.1.1, (passes f p).2.1 g.1.2⟩, c g.2⟩
theorem trace_bind {α β} (c : OracleAlgorithm 256 α) (g : α → OracleAlgorithm 256 β) : (c.bind g).withTrace = c.withTrace.bind fun a => (g a.1).withTrace.bind fun b => .pure (b.1, a.2 ++ b.2) := by
  induction c with
  | pure a => exact (bind_pure_right _).symm
  | query q k ih => simp only [OracleAlgorithm.bind, OracleAlgorithm.withTrace, ih, Proof.bind_assoc, List.cons_append]
  | sample n k ih => simp only [OracleAlgorithm.bind, OracleAlgorithm.withTrace, ih]
theorem alg_bound {α β} {g : α → OracleAlgorithm 256 β} {t} (h : ∀ a n, (g a).QueryBound (t + n)) : ∀ (d : Det α) n, Few d n → ((alg d).bind g).QueryBound (t + n)
  | .done a, n, _ => h a n
  | .query _ _, 0, few => few.elim
  | .query _ k, n + 1, few => fun r => alg_bound h (k r) n (few r)
theorem more {α} : ∀ (c : OracleAlgorithm 256 α) {t}, c.QueryBound t → ∀ n, c.QueryBound (t + n)
  | .pure _, t, _, n => by cases t + n <;> trivial
  | .query _ _, 0, h, _ => h.elim
  | .query _ k, t + 1, h, n => by rw [Nat.add_right_comm]; exact fun r => more (k r) (h r) n
  | .sample _ k, t, h, n => by
    have := fun r => more (k r) (t := t) (by cases t <;> exact h r) n
    generalize t + n = m at this; cases m <;> exact this
/-- **A cheat under B' is one under B** that runs the indexer first, if the judges agree. So the four clauses of binding carry over. -/
theorem cheats {E : Extractor B} {E' : Extractor B'} (plain : B'.Commitment → B.Commitment) {A A' : Type} (tell : X.Held → A' → A) {judge judge' Wrong Wrong' ε} (h : CheatsAtMost B E (Answer := A) judge Wrong ε)
    (finds : ∀ held cm tr, E'.model (X.keys held).1.1 cm tr = E.model X.names.1.1 (plain cm) tr ∧ E'.safeguards (X.keys held).1.2 cm tr = E.safeguards X.names.1.2 (plain cm) tr)
    (judges : ∀ f held cm cm' a, (judge' (X.keys held) cm cm' a).run f = (judge X.names (plain cm) (plain cm') (tell held a)).run f) (wrong : ∀ held m g a, Wrong' m g a → Wrong m g (tell held a)) :
    CheatsAtMost B' E' (Answer := A') judge' Wrong' fun a b => ε (a + X.first) b := by
  intro a b St committer prover x y
  refine le_trans (MeasureTheory.lintegral_mono fun f => ?_) (h (a + X.first) b (X.Held × St) (fun _ => (alg X.index).bind fun held => (committer (X.keys held)).bind fun o => .pure (plain o.1, plain o.2.1, held, o.2.2))
    (fun s => (prover s.2).bind fun o => .pure (tell s.1 o)) (fun _ => alg_bound (fun _ => more _ (queryBound_map _ _ _ (x _))) _ _ X.few.1) fun _ => queryBound_map _ _ _ (y _))
  simp only [PrCoins, Argument.withKeysAndTrace, X.named, X.indexed, trace_bind, bind, pure, OracleAlgorithm.withTrace, run_bind, OracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind, prob_bind, finds, judges, List.append_nil, List.nil_append]
  refine expect_mono _ fun i => expect_mono _ fun o => expect_mono _ fun π => expect_mono _ fun yes => ?_
  simp only [prob_pure]; split_ifs with u v; exacts [le_rfl, absurd (by obtain ⟨_, ⟨⟩, p, q⟩ := u; exact ⟨_, rfl, p, wrong _ _ _ _ q⟩) v, zero_le, le_rfl]
end Wraps
end CommitAndProve.Preprocessing
