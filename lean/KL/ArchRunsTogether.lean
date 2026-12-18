-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRunsTogether.lean: a provider over runs from one argument that serves all their keys together. It commits at the start and shows a run's part when the run begins. Completeness and zero knowledge carry over at the same errors. After KL/KeyedGCountCore. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.ArchRunsHonest
import KL.ArchRunsCore
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Architecture.Runs
open Preprocessing.Proof (prob_map)
open Preprocessing.Proof.Counting (prob_on prefix_more)
variable {lam blocks : ℕ} {I D Key Request Shown : Type} {Data : Part blocks → Type} (X : Runs lam I D) (R : Relation Key Data Request Shown) (B : Argument lam Key Data Request)
/-- How the runs lie in the one argument. -/
structure Together where
  ask : X.Ask → Key × Request
  data : X.Secrets → ∀ part, Data part
  keys : ∀ i, B.Keys → (X.argument i).Keys
  published : ∀ i, B.Published → (X.argument i).Published
  proof : ∀ x : X.Ask, B.Proof → (X.argument x.1).Proof
  shown : ∀ x : X.Ask, X.Shown x.1 → Shown
  coins : ∀ i, (∀ part, B.Coins part) → ∀ part, (X.argument i).Coins part
namespace Together
variable {X R B} (T : Together (Shown := Shown) X B)
def provider : X.Provider where
  State := Option (((B.Keys × B.Published) × ∀ part, B.Coins part) × B.State)
  start data := B.index.bind fun keys => keys.elim (.pure none) fun keys => (B.commitAll keys.1 (T.data data)).bind fun made => .pure (some (((keys, fun part => ((made.1 part).1, (made.1 part).2.1)), fun part => (made.1 part).2.2), made.2))
  join i _ st := .pure (st.map (T.published i ·.1.1.2), st)
  prove st x := st.elim (.pure (none, none)) fun st => (B.prove (st.1.1.1.2 (T.ask x).1).1 st.2 (T.ask x).2).bind fun out => .pure (out.1.map (⟨x.1, T.proof x ·⟩), some (st.1, out.2))
  coins i st := st.map (T.coins i ·.1.2)
def simulator (S : Architecture.Simulator B Shown) : X.Simulator where
  State := (B.Keys × B.Published) × S.State
  start := S.start
  answer st q := (S.answer st.2 q).map fun out => (out.1, st.1, out.2)
  join i st := .pure (some (T.keys i st.1.1, T.published i st.1.2), st)
  prove st x shown := (S.prove st.2 (T.ask x) (T.shown x shown)).map fun out => (out.1.map (⟨x.1, T.proof x ·⟩), st.1, out.2)
variable (R) in
/-- What holds in a run holds in the one argument, and its keys and yeses are those of the runs. -/
structure Fits : Prop where
  carries : ∀ data (x : X.Ask), let own := X.relation x.1; let y := T.ask x; own.holds x.2.1 (data.1 x.1) x.2.2 → own.takes x.2.1 x.2.2 →
    R.holds y.1 (T.data data) y.2 ∧ R.takes y.1 y.2 ∧ R.shown y.1 (T.data data) y.2 = T.shown x (own.shown x.2.1 (data.1 x.1) x.2.2)
  passes : ∀ f, ∃ keys, B.index.run f = .pure (some keys) ∧ (∀ i, (X.argument i).index.run f = .pure (some (T.keys i keys))) ∧
    ∀ data, ∀ made ∈ ((B.commitAll keys.1 (T.data data)).run f).support, let p : B.Published := fun part => ((made.1 part).1, (made.1 part).2.1)
      (∀ i, PrCoins f (allParts fun part => (X.argument i).opens part ((T.keys i keys).1 part) (T.published i p part).1 (data.1 i part) (T.coins i (fun part => (made.1 part).2.2) part)) {false} ≤
        PrCoins f (allParts fun part => B.opens part (keys.1 part) (p part).1 (T.data data part) (made.1 part).2.2) {false}) ∧ ((∀ part, Passes f (B.verifyCommit part (B.name part (keys.1 part)) (p part).1 (p part).2)) →
      (∀ i, (∀ j, T.published i p none ≍ T.published j p none) ∧ ∀ part, let A := X.argument i; Passes f (A.verifyCommit part (A.name part ((T.keys i keys).1 part)) (T.published i p part).1 (T.published i p part).2)) ∧
      ∀ (x : X.Ask) π, Passes f (B.verify (keys.2 (T.ask x).1).2 (fun part => (p part).1) (T.ask x).2 π) →
        Passes f ((X.argument x.1).verify ((T.keys x.1 keys).2 x.2.1).2 (fun part => (T.published x.1 p part).1) x.2.2 (T.proof x π)))
end Together
namespace Proof
section
variable {V Q A St : Type} (answer : St → RandomOracleDomain → PMF (Digest lam × St)) (turn : St → Q → PMF (A × St)) (Z : CommitAndProve.View lam V Q A → Option Q)
/-- The loop of all four experiments. -/
def loop : AdvVerifier lam Q A → CommitAndProve.View lam V Q A → St → PMF (CommitAndProve.View lam V Q A)
  | .halt, v, _ => PMF.pure v
  | .query q k, v, st => (answer st q).bind fun out => loop (k out.1) { v with trace := v.trace ++ [(q, out.1)] } out.2
  | .sample m k, v, st => (PMF.uniformOfFintype (Fin (m + 1))).bind fun r => loop (k r) { v with coins := v.coins ++ [r.val] } st
  | .request k, v, st => (Z v).elim (PMF.pure v) fun x => (turn st x).bind fun out => loop (k x out.1) { v with sessions := v.sessions ++ [(x, out.1)] } out.2
end
variable {X B} (T : Together (Shown := Shown) X B) (start : B.Keys × B.Published) (Z : X.Environment)
def opening (i : I) : X.Reply := some (.inl ⟨i, T.keys i start.1, T.published i start.2⟩)
def reply (x : X.Ask) (π : Option B.Proof) : X.Reply := π.map fun π => .inr ⟨x.1, T.proof x π⟩
def more (u : X.View) (x : X.Turn) (r : X.Reply) : X.View := { u with sessions := u.sessions ++ [(x, r)] }
/-- The watcher carries its view, and begins the runs by itself. -/
def down : X.Watcher → X.View → AdvVerifier lam (Key × Request) (Option B.Proof)
  | .halt, _ => .halt
  | .query q k, u => .query q fun r => down (k r) { u with trace := u.trace ++ [(q, r)] }
  | .sample m k, u => .sample m fun r => down (k r) { u with coins := u.coins ++ [r.val] }
  | .request k, u => match Z u with
    | none => .halt
    | some (.inl i) => down (k (.inl i) (opening T start i)) (more u (.inl i) (opening T start i))
    | some (.inr x) => .request fun _ π => down (k (.inr x) (reply T x π)) (more u (.inr x) (reply T x π))
/-- Its view, rebuilt by running it again. -/
def replay : X.Watcher → X.View → List ((Key × Request) × Option B.Proof) → Trace lam → List ℕ → X.View
  | .halt, u, _, _, _ => u
  | .query _ _, u, _, [], _ => u
  | .query q k, u, ss, e :: tr, cs => replay (k e.2) { u with trace := u.trace ++ [(q, e.2)] } ss tr cs
  | .sample _ _, u, _, _, [] => u
  | .sample _ k, u, ss, tr, c :: cs => replay (k (Fin.ofNat _ c)) { u with coins := u.coins ++ [c] } ss tr cs
  | .request k, u, ss, tr, cs => match Z u with
    | none => u
    | some (.inl i) => replay (k (.inl i) (opening T start i)) (more u (.inl i) (opening T start i)) ss tr cs
    | some (.inr x) => match ss with
      | [] => u
      | s :: ss => replay (k (.inr x) (reply T x s.2)) (more u (.inr x) (reply T x s.2)) ss tr cs
theorem down_bound (V : X.Watcher) : ∀ t u, V.QueryBound t → (down T start Z V u).QueryBound t := by
  induction V with
  | halt => exact fun _ _ _ => trivial
  | query q k ih => exact fun | 0, _, h => h | t + 1, _, h => fun r => ih r t _ (h r)
  | sample n k ih => intro t u h; cases t <;> exact fun r => ih r _ _ (h r)
  | request k ih =>
    intro t u h
    have h : ∀ x π, (k x π).QueryBound t := by cases t <;> exact h
    rw [down]; split
    · cases t <;> trivial
    · exact ih _ _ _ _ (h ..)
    · cases t <;> exact fun _ _ => ih _ _ _ _ (h ..)
def asker (back : B.View → X.View) : B.Environment := fun v => ((Z (back v)).bind Sum.getRight?).map T.ask
inductive Along : List (X.Turn × X.Reply) → List ((Key × Request) × Option B.Proof) → Prop
  | nil : Along [] []
  | begin {u v} (i) : Along u v → Along (u ++ [(.inl i, opening T start i)]) v
  | ask {u v} (x π) : Along u v → Along (u ++ [(.inr x, reply T x π)]) (v ++ [(T.ask x, π)])
def Beside (v : B.View) (u : X.View) : Prop := v.ivk = start ∧ u.trace = v.trace ∧ Along T start u.sessions v.sessions
theorem loop_eq {St St' : Type} (ψ : St → St') {answer answer'} {prove : St → Key × Request → PMF (Option B.Proof × St)} {turn : St' → X.Turn → PMF (X.Reply × St')}
    (answers : ∀ s q, answer' (ψ s) q = (answer s q).map fun o => (o.1, ψ o.2)) (begins : ∀ s i, turn (ψ s) (.inl i) = .pure (opening T start i, ψ s))
    (proves : ∀ s u x, Z u = some (.inr x) → turn (ψ s) (.inr x) = (prove s (T.ask x)).map fun o => (reply T x o.1, ψ o.2)) (back : B.View → X.View) (V : X.Watcher) : ∀ u v s, Beside T start v u →
    (∀ ss tr cs, back ⟨v.ivk, v.sessions ++ ss, v.trace ++ tr, v.coins ++ cs⟩ = replay T start Z V u ss tr cs) → let run := loop answer prove (asker T Z back) (down T start Z V u) v s
    loop answer' turn Z V u (ψ s) = run.map back ∧ ∀ w ∈ run.support, Beside T start w (back w) := by
  have stop {u : X.View} {v : B.View} (fits : Beside T start v u) (e : back v = u) : PMF.pure u = (PMF.pure v).map back ∧ ∀ w ∈ (PMF.pure v).support, Beside T start w (back w) :=
    ⟨by rw [PMF.pure_map, e], fun w m => by cases (PMF.mem_support_pure_iff ..).1 m; rwa [e]⟩
  have both {γ} (p : PMF γ) {f : γ → PMF X.View} {g : γ → PMF B.View} (h : ∀ a, f a = (g a).map back ∧ ∀ w ∈ (g a).support, Beside T start w (back w)) : p.bind f = (p.bind g).map back ∧ ∀ w ∈ (p.bind g).support, Beside T start w (back w) :=
    ⟨by rw [PMF.map_bind]; exact congrArg _ (funext fun a => (h a).1), fun w m => let ⟨a, _, y⟩ := (PMF.mem_support_bind_iff ..).1 m; (h a).2 w y⟩
  induction V with
  | halt => exact fun u v s fits e => stop fits (by simpa [replay] using e [] [] [])
  | query q k ih =>
    intro u v s fits e
    have k := both (answer s q) fun o => ih o.1 { u with trace := u.trace ++ [(q, o.1)] } { v with trace := v.trace ++ [(q, o.1)] } o.2 ⟨fits.1, congrArg (· ++ _) fits.2.1, fits.2.2⟩
      fun ss tr cs => by simpa [replay] using e ss ((q, o.1) :: tr) cs
    exact ⟨(congrArg (PMF.bind · _) (answers ..)).trans ((PMF.bind_map ..).trans k.1), k.2⟩
  | sample m k ih =>
    intro u v s fits e
    exact both _ fun r => ih r { u with coins := u.coins ++ [r.val] } { v with coins := v.coins ++ [r.val] } s fits fun ss tr cs => by simpa [replay] using e ss tr (r.val :: cs)
  | request k ih =>
    intro u v s fits e
    have now := e [] [] []
    simp only [List.append_nil, replay] at now
    rw [loop, down]
    rcases chosen : Z u with _ | i | x <;> rw [chosen] at now
    · exact stop fits now
    · have k := ih (.inl i) (opening T start i) (more u _ _) v s ⟨fits.1, fits.2.1, fits.2.2.begin i⟩ fun ss tr cs => by simpa [replay, chosen] using e ss tr cs
      rw [Option.elim_some, begins, PMF.pure_bind]; exact k
    · have asked : asker T Z back v = some (T.ask x) := by rw [asker, show back v = u from now, chosen]; rfl
      dsimp only; rw [loop, asked]
      have k := both (prove s (T.ask x)) fun o => ih (.inr x) (reply T x o.1) (more u _ _) { v with sessions := v.sessions ++ [(T.ask x, o.1)] } o.2 ⟨fits.1, fits.2.1, fits.2.2.ask x o.1⟩
        fun ss tr cs => by simpa [replay, chosen] using e ((T.ask x, o.1) :: ss) tr cs
      rw [Option.elim_some, Option.elim_some, proves _ _ _ chosen, PMF.bind_map]; exact k
omit start
variable (V : X.Watcher)
def watcher : B.Watcher := fun start => down T start Z V ⟨(), [], [], []⟩
def back (v : B.View) : X.View := replay T v.ivk Z V ⟨(), [], [], []⟩ v.sessions v.trace v.coins
variable {T Z V}
theorem real_above (P : X.Provider) (f) : ∀ (U : X.Watcher) v st, (realLoop P Z U v st).run f = loop (fun s q => .pure (f q, s)) (fun s x => (P.turn s x).run f) Z U v st
  | .halt, _, _ => rfl
  | .query _ k, _, _ => (real_above P f (k _) ..).trans (by rw [loop, PMF.pure_bind])
  | .sample _ k, _, _ => congrArg (PMF.bind _) (funext fun r => real_above P f (k r) ..)
  | .request k, v, _ => by
    rw [realLoop, loop]; cases Z v; · rfl
    exact (run_bind ..).trans (congrArg (PMF.bind _) (funext fun _ => real_above P f (k ..) ..))
theorem ideal_above (S : X.Simulator) (data) : ∀ (U : X.Watcher) v st, idealLoop S data Z U v st = loop S.answer (S.turn data) Z U v st
  | .halt, _, _ => rfl
  | .query _ k, _, _ => congrArg (PMF.bind _) (funext fun _ => ideal_above S data (k _) ..)
  | .sample _ k, _, _ => congrArg (PMF.bind _) (funext fun r => ideal_above S data (k r) ..)
  | .request k, v, _ => by
    rw [idealLoop, loop]; cases Z v; · rfl
    exact congrArg (PMF.bind _) (funext fun _ => ideal_above S data (k ..) ..)
theorem real_below {Y : B.Environment} (f) (keys : B.Keys) : ∀ (U : AdvVerifier lam (Key × Request) (Option B.Proof)) (v : B.View) st, v.ivk.1 = keys →
    (Architecture.realLoop B Y U v st).run f = loop (fun s q => .pure (f q, s)) (fun s x => (B.prove (keys.2 x.1).1 s x.2).run f) Y U v st
  | .halt, _, _, _ => rfl
  | .query _ k, _, _, e => (real_below f keys (k _) _ _ (by exact e)).trans (by rw [loop, PMF.pure_bind])
  | .sample _ k, _, _, e => congrArg (PMF.bind _) (funext fun r => real_below f keys (k r) _ _ e)
  | .request k, v, _, e => by
    rw [Architecture.realLoop, loop]; cases Y v; · rfl
    subst e; exact (run_bind ..).trans (congrArg (PMF.bind _) (funext fun _ => real_below f _ (k ..) _ _ rfl))
theorem ideal_below {Y : B.Environment} (S : Architecture.Simulator B Shown) (shown) : ∀ (U : AdvVerifier lam (Key × Request) (Option B.Proof)) (v : B.View) st,
    Architecture.idealLoop B S shown Y U v st = loop S.answer (fun s x => S.prove s x (shown x)) Y U v st
  | .halt, _, _ => rfl
  | .query _ k, _, _ => congrArg (PMF.bind _) (funext fun _ => ideal_below S shown (k _) ..)
  | .sample _ k, _, _ => congrArg (PMF.bind _) (funext fun r => ideal_below S shown (k r) ..)
  | .request k, v, _ => by
    rw [Architecture.idealLoop, loop]; cases Y v; · rfl
    exact congrArg (PMF.bind _) (funext fun _ => ideal_below S shown (k ..) ..)
variable {R} {data : X.Secrets}
theorem forget {f keys} (index : B.index.run f = .pure (some keys)) {β} (g : Option B.Keys → OracleAlgorithm lam β) : (B.index.withTrace.bind fun o => g o.1).run f = (g (some keys)).run f := by
  have all {α β : Type} (c : OracleAlgorithm lam α) (g : α → OracleAlgorithm lam β) : (c.withTrace.bind fun o => g o.1) = c.bind g := by
    induction c with
    | pure => rfl
    | query q k ih => exact congrArg (OracleAlgorithm.query q) (funext fun r => (Preprocessing.Proof.bind_assoc ..).trans (ih r))
    | sample n k ih => exact congrArg (OracleAlgorithm.sample n) (funext ih)
  rw [all, run_bind, index, PMF.pure_bind]
theorem real_eq {f keys} (index : B.index.run f = .pure (some keys)) (each : ∀ i, (X.argument i).index.run f = .pure (some (T.keys i keys))) : let run := (Architecture.realExp B (T.data data) (watcher T Z V) (asker T Z (back T Z V))).run f
    ((realExp T.provider data V Z).run f).map some = run.map (Option.map (back T Z V)) ∧ ∀ w, some w ∈ run.support → ∃ made ∈ ((B.commitAll keys.1 (T.data data)).run f).support,
      Beside T (keys, fun part => ((made.1 part).1, (made.1 part).2.1)) w (back T Z V w) := by
  have k (p : B.Published) c s := loop_eq T (keys, p) Z (St' := T.provider.State) (fun s => some (((keys, p), c), s)) (answer := fun s q => .pure (f q, s)) (answer' := fun s q => .pure (f q, s)) (prove := fun s x => (B.prove (keys.2 x.1).1 s x.2).run f)
    (turn := fun s x => (T.provider.turn s x).run f) (fun _ _ => by rw [PMF.pure_map]) (fun s i => by simp only [Provider.turn, run_bind, each, PMF.pure_bind]; exact PMF.pure_bind ..)
    (fun s _ x _ => by simp only [Provider.turn, Together.provider, Option.elim_some, run_bind, PMF.bind_bind, OracleAlgorithm.run, PMF.pure_bind, Option.map_map]; rfl) (back T Z V) V ⟨(), [], [], []⟩ ⟨(keys, p), [], [], []⟩ s ⟨rfl, rfl, .nil⟩ fun _ _ _ => rfl
  have e : (Architecture.realExp B (T.data data) (watcher T Z V) (asker T Z (back T Z V))).run f = ((B.commitAll keys.1 (T.data data)).run f).bind fun made => let p : B.Published := fun part => ((made.1 part).1, (made.1 part).2.1)
      (loop (fun s q => .pure (f q, s)) (fun s x => (B.prove (keys.2 x.1).1 s x.2).run f) (asker T Z (back T Z V)) (down T (keys, p) Z V ⟨(), [], [], []⟩) ⟨(keys, p), [], [], []⟩ made.2).map some := by
    refine .trans (congrArg _ (congrArg B.index.withTrace.bind (funext fun o => ?_))) ((forget index fun o => o.elim (.pure none) fun keys => ((B.commitAll keys.1 (T.data data)).bind fun made =>
      let start := (keys, fun part => ((made.1 part).1, (made.1 part).2.1)); Architecture.realLoop B (asker T Z (back T Z V)) (watcher T Z V start) ⟨start, [], [], []⟩ made.2).bind fun out => .pure (some out)).trans ?_)
    · obtain ⟨_ | _, _⟩ := o <;> rfl
    simp only [Option.elim_some, run_bind, PMF.bind_bind]
    exact congrArg _ (funext fun made => congrArg (PMF.bind · _) (real_below f keys _ _ _ rfl))
  intro run; rw [show run = _ from e]
  refine ⟨?_, fun w m => ?_⟩
  · simp only [realExp, Together.provider, run_bind, index, PMF.pure_bind, Option.elim_some, PMF.bind_bind, OracleAlgorithm.run, PMF.map_bind]
    refine congrArg _ (funext fun made => ?_)
    exact (congrArg (PMF.map some) ((real_above ..).trans (k _ _ _).1)).trans ((PMF.map_comp ..).trans (PMF.map_comp some _ (Option.map (back T Z V))).symm)
  · obtain ⟨made, a, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨_, y, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ⟨made, a, (k _ (fun part => (made.1 part).2.2) _).2 _ y⟩
theorem ideal_eq (S : Architecture.Simulator B Shown) (fits : T.Fits R) (fair : Fair data Z) : let run := Architecture.idealExp R B S (T.data data) (watcher T Z V) (asker T Z (back T Z V))
    idealExp (T.simulator S) data V Z = run.map (Option.map (back T Z V)) ∧ ∀ w, some w ∈ run.support → (back T Z V w).trace = w.trace := by
  have k start s := loop_eq T start Z (St' := (T.simulator S).State) (start, ·) (answer := S.answer) (answer' := (T.simulator S).answer) (prove := fun s x => S.prove s x (R.shown x.1 (T.data data) x.2)) (turn := (T.simulator S).turn data)
    (fun _ _ => rfl) (fun _ _ => PMF.pure_map ..) (fun s u x e => by
      rw [(fits.carries data x (fair u x e).2.1 (fair u x e).2.2).2.2]; simp only [Simulator.turn, Together.simulator, PMF.map_comp, Function.comp_def, Option.map_map]; rfl) (back T Z V) V ⟨(), [], [], []⟩ ⟨start, [], [], []⟩ s ⟨rfl, rfl, .nil⟩ fun _ _ _ => rfl
  refine ⟨Eq.trans ?_ (PMF.map_bind ..).symm, fun w m => ?_⟩
  · refine congrArg S.start.bind (funext fun | none => (PMF.pure_map (Option.map (back T Z V)) none).symm | some (start, st) => ?_)
    dsimp only; rw [ideal_below]
    exact (congrArg (PMF.map some) ((ideal_above ..).trans (k _ _).1)).trans ((PMF.map_comp ..).trans (PMF.map_comp some _ (Option.map (back T Z V))).symm)
  · obtain ⟨_ | ⟨start, st⟩, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; · cases (PMF.mem_support_pure_iff ..).1 m
    obtain ⟨_, y, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 m
    rw [ideal_below] at y; exact ((k start st).2 _ y).2.1
variable {start : B.Keys × B.Published} {u v}
theorem Along.counted (k : Along T start u v) : served v = (proved u).map T.ask := by
  induction k with
  | nil => rfl
  | begin i _ ih => simpa [proved, opening] using ih
  | ask x π _ ih => cases π <;> simpa [proved, served, reply] using ih
theorem Along.shows (k : Along T start u v) : (∀ run ∈ opened u, run = ⟨run.1, T.keys _ start.1, T.published _ start.2⟩) ∧ ∀ i r, (.inl i, r) ∈ u → r = opening T start i := by
  have more (l : List (X.Turn × X.Reply)) (s : X.Turn × X.Reply) (run) (m : run ∈ opened (l ++ [s])) : run ∈ opened l ∨ s.2 = some (.inl run) := by
    rw [opened, List.filterMap_append, List.mem_append] at m
    refine m.imp_right fun m => ?_
    obtain ⟨_, a, b⟩ := List.mem_filterMap.1 m; cases List.mem_singleton.1 a
    obtain ⟨_, c, d⟩ := Option.bind_eq_some_iff.1 b; cases Sum.getLeft?_eq_some_iff.1 d; exact c
  induction k with
  | nil => exact ⟨nofun, nofun⟩
  | begin i _ ih => exact ⟨fun run m => (more _ _ _ m).elim (ih.1 run) (fun e => by cases e; rfl), fun j r m => (List.mem_append.1 m).elim (ih.2 j r) fun m => by cases List.mem_singleton.1 m; rfl⟩
  | ask x π _ ih => exact ⟨fun run m => (more _ _ _ m).elim (ih.1 run) (fun e => by cases π <;> cases e), fun j r m => (List.mem_append.1 m).elim (ih.2 j r) fun m => by cases List.mem_singleton.1 m⟩
theorem Along.asked (k : Along T start u v) : ∀ earlier x r, earlier ++ [(.inr x, r)] <+: u → ∃ before π, Along T start earlier before ∧ r = reply T x π ∧ before ++ [(T.ask x, π)] <+: v := by
  induction k with
  | nil => intro _ _ _ h; simp at h
  | begin i _ ih => intro _ _ _ h; obtain h | ⟨-, ⟨⟩⟩ := prefix_more h; exact ih _ _ _ h
  | ask y π k ih =>
    intro _ _ _ h; obtain h | ⟨rfl, ⟨⟩⟩ := prefix_more h
    · obtain ⟨b, p, a, e, c⟩ := ih _ _ _ h; exact ⟨b, p, a, e, c.trans (List.prefix_append ..)⟩
    · exact ⟨_, _, k, rfl, List.prefix_rfl⟩
end Proof
open Proof
variable {X R B}
/-- **Runs that begin later are served and hidden as if all had begun together.** The count is that of the one argument, over all keys. -/
theorem Together.serves (T : Together (Shown := Shown) X B) (fits : T.Fits R) {budget S α ζ} (complete : Completeness R B budget α) (hidden : ZeroKnowledge R B S ζ) :
    Serves (fun served x => budget (served.map T.ask) (T.ask x)) T.provider (T.simulator S) α ζ := by
  have fairly {data Z} (fair : Fair data Z) (back) : Architecture.Fair R B (T.data data) (asker T Z back) := fun v y e => by
    obtain ⟨x, a, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨z, a, b⟩ := Option.bind_eq_some_iff.1 a; cases Sum.getRight?_eq_some_iff.1 b
    have k := fits.carries data x (fair _ x a).2.1 (fair _ x a).2.2; exact ⟨k.1, k.2.1⟩
  refine ⟨fun data i => le_trans (MeasureTheory.lintegral_mono fun f => ?_) (complete.opens (T.data data)), fun data V Z fair f => ?_, fun data t V Z fair bound => ?_⟩
  · obtain ⟨keys, index, each, passes⟩ := fits.passes f
    have e : (Architecture.openExp B (T.data data)).run f = ((B.commitAll keys.1 (T.data data)).run f).bind fun made => ((allParts fun part => B.opens part (keys.1 part) (made.1 part).1 (T.data data part) (made.1 part).2.2).run f).map some := by
      refine .trans (congrArg _ (congrArg B.index.withTrace.bind (funext fun o => ?_))) ((forget index fun o => o.elim (.pure none) fun keys => ((B.commitAll keys.1 (T.data data)).bind fun made =>
        allParts fun part => B.opens part (keys.1 part) (made.1 part).1 (T.data data part) (made.1 part).2.2).bind fun out => .pure (some out)).trans ?_)
      · obtain ⟨_ | _, _⟩ := o <;> rfl
      simp only [Option.elim_some, run_bind, PMF.bind_bind]; rfl
    simp only [PrCoins, e, openExp, Together.provider, run_bind, index, each, PMF.pure_bind, Option.elim_some, PMF.bind_bind, OracleAlgorithm.run, Option.map_some, prob_bind, prob_map]
    exact expect_on _ fun made m => ((passes data made m).1 i).trans_eq (congrArg _ (Set.ext fun _ => by simp))
  · refine le_trans ?_ (complete.serves _ (watcher T Z V) _ (fairly fair (back T Z V)) f)
    obtain ⟨keys, index, each, passes⟩ := fits.passes f
    obtain ⟨e, k⟩ := real_eq (data := data) (Z := Z) (V := V) index each
    refine le_trans (le_of_eq ((congrArg _ (Set.ext fun _ => by simp)).trans (prob_map _ some {out | ∃ v ∈ out, ¬Served (fun served x => budget (served.map T.ask) (T.ask x)) f v}).symm)) ?_
    rw [e]; refine (prob_map ..).trans_le (prob_on ?_)
    rintro (_ | w) m ⟨v, ⟨⟩, bad⟩
    refine ⟨w, rfl, fun ok => bad ?_⟩
    obtain ⟨made, a, ivk, -, along⟩ := k w m
    unfold ServedOrDeclined at ok; rw [ivk] at ok
    obtain ⟨one, two⟩ := (passes data made a).2 ok.1
    refine ⟨fun i r m => ⟨_, _, along.shows.2 i r m⟩, fun run m => ?_, fun earlier x r h => ?_⟩
    · rw [along.shows.1 run m]; exact ⟨fun other m' => by rw [along.shows.1 other m']; exact (one _).1 _, (one _).2⟩
    obtain ⟨before, π, c, rfl, d⟩ := along.asked _ _ _ h
    have now := ok.2 _ _ d; rw [c.counted] at now
    split_ifs at now ⊢
    · obtain ⟨_, ⟨⟩, yes⟩ := now
      refine ⟨_, rfl, fun a b m => ?_⟩
      have e : (a, b) = (T.keys x.1 keys, T.published x.1 fun part => ((made.1 part).1, (made.1 part).2.1)) := eq_of_heq (Sigma.mk.inj (c.shows.1 _ m)).2
      cases e; exact two x _ yes
    · cases now; rfl
  · obtain ⟨near, once⟩ := hidden _ t (watcher T Z V) _ (fairly fair (back T Z V)) fun _ => down_bound _ _ _ _ _ _ bound
    obtain ⟨e, k⟩ := ideal_eq (V := V) S fits fair
    rw [e]; refine ⟨le_trans (iSup_le fun E => le_iSup_of_le (Option.map (back T Z V) ⁻¹' E) (le_of_eq ?_)) near, le_antisymm (le_trans ?_ once.le) zero_le⟩
    · have : Pr (realExp T.provider data V Z) (fun _ => some ⁻¹' E) = Pr (Architecture.realExp B (T.data data) (watcher T Z V) (asker T Z (back T Z V))) fun _ => Option.map (back T Z V) ⁻¹' E :=
        MeasureTheory.lintegral_congr fun f => let ⟨_, index, each, _⟩ := fits.passes f; (prob_map ..).symm.trans ((congrArg (prob · _) (real_eq index each).1).trans (prob_map ..))
      exact congrArg₂ (fun a b => max (a - b) (b - a)) this (prob_map ..)
    · refine (prob_map ..).trans_le (prob_on ?_)
      rintro (_ | w) m ⟨v, ⟨⟩, bad⟩
      exact ⟨w, rfl, fun ok => bad ((k w m).symm ▸ ok)⟩
end CommitAndProve.Architecture.Runs
