-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRequestCore.lean: an argument read through maps of keys, requests and proofs, with one public draw for each request. All four properties carry at the same errors. Then the step of KL/ArchRequest. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.ArchRequest
import KL.KeyedGByKeyCore
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
open Proof
variable {lam : ℕ} {K K' M G Rq Rq' Sh Sh' T : Type}

/-! ## A watcher that draws for the prover -/

namespace Drawing
variable {I I' X X' P P' : Type} (draws : X' → ℕ) (pick : X' → ℕ → X) (pack : X' → ℕ → P → P') (Z : View lam I' X' P' → Option X')
def more (u : View lam I' X' P') (x : X') (π : P') : View lam I' X' P' := { u with sessions := u.sessions ++ [(x, π)] }
/-- It carries its view, and draws before each request. -/
def down : AdvVerifier lam X' P' → View lam I' X' P' → AdvVerifier lam X P
  | .halt, _ => .halt
  | .query q k, u => .query q fun r => down (k r) { u with trace := u.trace ++ [(q, r)] }
  | .sample m k, u => .sample m fun r => down (k r) { u with coins := u.coins ++ [r.val] }
  | .request k, u => match Z u with
    | none => .halt
    | some x => .sample (draws x) fun r => .request fun _ π => down (k x (pack x r π)) (more u x (pack x r π))
/-- Its view, rebuilt by running it again. -/
def replay : AdvVerifier lam X' P' → View lam I' X' P' → List (X × P) → Trace lam → List ℕ → View lam I' X' P'
  | .halt, u, _, _, _ => u
  | .query _ _, u, _, [], _ => u
  | .query q k, u, ss, e :: tr, cs => replay (k e.2) { u with trace := u.trace ++ [(q, e.2)] } ss tr cs
  | .sample _ _, u, _, _, [] => u
  | .sample _ k, u, ss, tr, c :: cs => replay (k (Fin.ofNat _ c)) { u with coins := u.coins ++ [c] } ss tr cs
  | .request k, u, ss, tr, cs => match Z u, ss with
    | some x, s :: ss => replay (k x (pack x (cs.headD 0) s.2)) (more u x (pack x (cs.headD 0) s.2)) ss tr cs.tail
    | _, _ => u
theorem down_bound (V : AdvVerifier lam X' P') : ∀ t u, V.QueryBound t → (down (X := X) draws pack Z V u).QueryBound t := by
  induction V with
  | halt => exact fun _ _ _ => trivial
  | query q k ih => exact fun | 0, _, h => h | t + 1, _, h => fun r => ih r t _ (h r)
  | sample n k ih => intro t u h; cases t <;> exact fun r => ih r _ _ (h r)
  | request k ih =>
    intro t u h
    have h : ∀ x π, (k x π).QueryBound t := by cases t <;> exact h
    rw [down]; split
    · cases t <;> trivial
    · cases t <;> exact fun _ _ _ => ih _ _ _ _ (h ..)
variable (tag : X → T) (tag' : X' → T)
/-- It asks what the last draw picks. -/
def asker (back : View lam I X P → View lam I' X' P') (v : View lam I X P) : Option X := let u := back v
  if v.sessions.map (tag ·.1) = u.sessions.map (tag' ·.1) then (Z u).map fun x => pick x (min (v.coins.getLastD 0) (draws x)) else none
/-- Who answers the oracle and proves. -/
structure World (lam : ℕ) (X P : Type) where
  State : Type
  answer : State → RandomOracleDomain → PMF (Digest lam × State)
  prove : State → X → PMF (P × State)
def loop (W : World lam X P) (Z : View lam I X P → Option X) : AdvVerifier lam X P → View lam I X P → W.State → PMF (View lam I X P)
  | .halt, v, _ => .pure v
  | .query q k, v, s => (W.answer s q).bind fun o => loop W Z (k o.1) { v with trace := v.trace ++ [(q, o.1)] } o.2
  | .sample m k, v, s => (PMF.uniformOfFintype (Fin (m + 1))).bind fun r => loop W Z (k r) { v with coins := v.coins ++ [r.val] } s
  | .request k, v, s => match Z v with
    | none => .pure v
    | some x => (W.prove s x).bind fun o => loop W Z (k x o.1) { v with sessions := v.sessions ++ [(x, o.1)] } o.2
def honest (A : Argument lam K M G Rq) (keys : A.Keys) (f : Oracle lam) : World lam (K × Rq) A.Proof := ⟨A.State, fun s q => .pure (f q, s), fun s x => (A.prove (keys.2 x.1).1 s x.2).run f⟩
theorem real_loop {A : Argument lam K M G Rq} (Z : A.Environment) (f) (V : AdvVerifier lam (K × Rq) A.Proof) : ∀ v s, (realLoop A Z V v s).run f = loop (honest A v.ivk.1 f) Z V v s := by
  induction V with
  | halt => exact fun _ _ => rfl
  | query q k ih => exact fun v s => (ih ..).trans (by rw [loop]; erw [PMF.pure_bind])
  | sample m k ih => exact fun v s => congrArg _ (funext fun _ => ih ..)
  | request k ih =>
    intro v s; rw [realLoop, loop]; cases Z v; rfl
    exact (run_bind ..).trans (congrArg _ (funext fun _ => ih ..))
theorem ideal_loop {A : Argument lam K M G Rq} (S : Simulator A Sh) (shown) (Z : A.Environment) (V : AdvVerifier lam (K × Rq) A.Proof) :
    ∀ v s, idealLoop A S shown Z V v s = loop ⟨S.State, S.answer, fun s x => S.prove s x (shown x)⟩ Z V v s := by
  induction V with
  | halt => exact fun _ _ => rfl
  | query q k ih | sample q k ih => exact fun v s => congrArg _ (funext fun _ => ih ..)
  | request k ih => intro v s; rw [idealLoop, loop]; cases Z v; exacts [rfl, congrArg (PMF.bind _) (funext fun _ => ih ..)]
variable (start : I → I') (Ok : X' × P' → X × P → Prop)
/-- The view above has the start, trace and tags of the view below, and each of its sessions is a packed one. -/
structure Fits (v : View lam I X P) (u : View lam I' X' P') : Prop where
  ivk : u.ivk = start v.ivk
  trace : u.trace = v.trace
  tags : v.sessions.map (tag ·.1) = u.sessions.map (tag' ·.1)
  packed : ∀ s ∈ u.sessions, ∃ y ∈ v.sessions, Ok s y
variable {draws pick pack Z tag tag' start Ok}
/-- **The step.** A world that draws for each request is seen as the world below by the watcher that draws. -/
theorem loop_eq {W : World lam X P} {W' : World lam X' P'} (ψ : W.State → W'.State) (answer : ∀ s q, W'.answer (ψ s) q = (W.answer s q).map fun o => (o.1, ψ o.2))
    (asked : ∀ u x, Z u = some x → (∀ r ≤ draws x, tag (pick x r) = tag' x ∧ ∀ π, Ok (x, pack x r π) (pick x r, π)) ∧ ∀ s, W'.prove (ψ s) x =
      (PMF.uniformOfFintype (Fin (draws x + 1))).bind fun r => (W.prove s (pick x r)).map fun o => (pack x r o.1, ψ o.2))
    (back : View lam I X P → View lam I' X' P') (V : AdvVerifier lam X' P') : ∀ u v s, Fits tag tag' start Ok v u →
    (∀ ss tr cs, back ⟨v.ivk, v.sessions ++ ss, v.trace ++ tr, v.coins ++ cs⟩ = replay pack Z V u ss tr cs) → let run := loop W (asker draws pick Z tag tag' back) (down draws pack Z V u) v s
    loop W' Z V u (ψ s) = run.map back ∧ ∀ w ∈ run.support, w.ivk = v.ivk ∧ Fits tag tag' start Ok w (back w) := by
  have stop {u v} (fits : Fits tag tag' start Ok v u) (e : back v = u) : PMF.pure u = (PMF.pure v).map back ∧ ∀ w ∈ (PMF.pure v).support, w.ivk = v.ivk ∧ Fits tag tag' start Ok w (back w) :=
    ⟨by rw [PMF.pure_map, e], fun w m => by cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨rfl, by rwa [e]⟩⟩
  have both {γ} (p : PMF γ) {f : γ → PMF _} {g : γ → PMF (View lam I X P)} {i} (h : ∀ a, f a = (g a).map back ∧ ∀ w ∈ (g a).support, w.ivk = i ∧ Fits tag tag' start Ok w (back w)) :
      p.bind f = (p.bind g).map back ∧ ∀ w ∈ (p.bind g).support, w.ivk = i ∧ Fits tag tag' start Ok w (back w) :=
    ⟨by rw [PMF.map_bind]; exact congrArg _ (funext fun a => (h a).1), fun w m => let ⟨a, _, y⟩ := (PMF.mem_support_bind_iff ..).1 m; (h a).2 w y⟩
  induction V with
  | halt => exact fun u v s fits e => stop fits (by simpa [replay] using e [] [] [])
  | query q k ih =>
    intro u v s fits e; simp only [down, loop, answer, PMF.bind_map, Function.comp_def]
    exact both _ fun o => ih o.1 { u with trace := u.trace ++ [(q, o.1)] } { v with trace := v.trace ++ [(q, o.1)] } o.2 ⟨fits.1, congrArg (· ++ _) fits.2, fits.3, fits.4⟩
      fun ss tr cs => by simpa [replay] using e ss ((q, o.1) :: tr) cs
  | sample m k ih =>
    intro u v s fits e
    exact both _ fun r => ih r { u with coins := u.coins ++ [r.val] } { v with coins := v.coins ++ [r.val] } s ⟨fits.1, fits.2, fits.3, fits.4⟩
      fun ss tr cs => by simpa [replay] using e ss tr (r.val :: cs)
  | request k ih =>
    intro u v s fits e
    have now cs : back ⟨v.ivk, v.sessions, v.trace, v.coins ++ cs⟩ = u := by
      have := e [] [] cs; simp only [List.append_nil] at this; rw [this]; unfold replay; cases Z u <;> rfl
    simp only [down, loop]
    cases chosen : Z u with
    | none => exact stop fits (by simpa using now [])
    | some x =>
      obtain ⟨a, b⟩ := asked u x chosen
      simp only [b, PMF.bind_bind, PMF.bind_map, loop, Function.comp_def]
      refine both _ fun r => ?_
      have le : r.1 ≤ draws x := Nat.le_of_lt_succ r.2
      have asks : asker draws pick Z tag tag' back { v with coins := v.coins ++ [r.1] } = some (pick x r) := by
        simp only [asker, now, chosen, fits.3, if_true, Option.map_some, List.getLastD_concat, min_eq_left le]
      rw [asks]
      exact both _ fun o => ih x _ (more u x (pack x r o.1)) ⟨v.ivk, v.sessions ++ [(pick x r, o.1)], v.trace, v.coins ++ [r.1]⟩ o.2
        ⟨fits.1, fits.2, by simp only [more, List.map_append, fits.3, List.map_singleton, (a _ le).1], fun y m => (List.mem_append.1 m).elim
          (fun m => let ⟨z, i, j⟩ := fits.4 y m; ⟨z, List.mem_append_left _ i, j⟩) fun m => by cases List.mem_singleton.1 m; exact ⟨_, List.mem_append_right _ (.head _), (a _ le).2 _⟩⟩
        fun ss tr cs => by simpa [replay, chosen] using e ((pick x r, o.1) :: ss) tr (r.1 :: cs)
end Drawing
open Drawing

/-! ## One argument read through another -/

/-- New keys, proofs and checks over the same commitments and state. -/
structure Overlay (B : Argument lam K M G Rq) (K' Rq' : Type) where
  (ProverKey VerifierKey Proof : Type)
  index : OracleAlgorithm lam (Option ((B.ModelKey × B.SafeguardsKey) × (K' → ProverKey × VerifierKey)))
  prove : ProverKey → B.State → Rq' → OracleAlgorithm lam (Proof × B.State)
  verify : VerifierKey → B.Commitment → B.Commitment → Rq' → Proof → OracleAlgorithm lam Bool
namespace Overlay
variable {B : Argument lam K M G Rq} (O : Overlay B K' Rq')
abbrev argument : Argument lam K' M G Rq' := { B with ProverKey := O.ProverKey, VerifierKey := O.VerifierKey, Proof := O.Proof, index := O.index, prove := O.prove, verify := O.verify }
/-- **The maps**, and what the steps are on the indexer's keys. -/
structure Through where
  keys : B.Keys → K' → O.ProverKey × O.VerifierKey
  draws : K' × Rq' → ℕ
  pick : K' × Rq' → ℕ → K × Rq
  pack : K' × Rq' → ℕ → B.Proof → O.Proof
  unpack : K' × Rq' → O.Proof → Option ((K × Rq) × B.Proof)
  Made : B.Keys → Prop
  made : ∀ f k, some k ∈ (B.index.run f).support → Made k
  index : O.index = B.index.bind fun o => .pure (o.map fun k => (k.1, keys k))
  proves : ∀ f k, Made k → ∀ st x, (O.prove (keys k x.1).1 st x.2).run f =
    (PMF.uniformOfFintype (Fin (draws x + 1))).bind fun r => ((B.prove (k.2 (pick x r).1).1 st (pick x r).2).run f).map fun o => (pack x r o.1, o.2)
  verifies : ∀ f k, Made k → ∀ c c' x π, (O.verify (keys k x.1).2 c c' x.2 π).run f = (unpack x π).elim (.pure false) fun y => (B.verify (k.2 y.1.1).2 c c' y.1.2 y.2).run f
namespace Through
variable {O} (X : O.Through) {R : Relation K M G Rq Sh} {R' : Relation K' M G Rq' Sh'} {budget : Budget K Rq} {budget' : Budget K' Rq'}
def up (k : B.Keys) : O.argument.Keys := (k.1, X.keys k)
def start (i : B.Keys × B.Published) : O.argument.Keys × O.argument.Published := (X.up i.1, i.2)
/-- The session is read below as this one, or this one is refused. -/
def Ok (s : (K' × Rq') × O.Proof) (y : (K × Rq) × B.Proof) : Prop := X.unpack s.1 s.2 = some y ∨ ∀ key c c', B.verify key c c' y.1.2 y.2 = .pure false
/-- Relations and budgets. Budgets read a tag of each turn. -/
structure Carries (R : Relation K M G Rq Sh) (R' : Relation K' M G Rq' Sh') (budget : Budget K Rq) (budget' : Budget K' Rq') (tag : K × Rq → T) (tag' : K' × Rq' → T) : Prop where
  sound : ∀ x π m g, ∀ y ∈ X.unpack x π, R.holds y.1.1 m g y.1.2 → R'.holds x.1 m g x.2
  served : ∀ x m g, R'.holds x.1 m g x.2 → R'.takes x.1 x.2 → ∀ r ≤ X.draws x, let y := X.pick x r
    (R.holds y.1 m g y.2 ∧ R.takes y.1 y.2) ∧ tag y = tag' x ∧ ∀ π, X.Ok (x, X.pack x r π) (y, π)
  within : ∀ served served' x y, List.map tag served = List.map tag' served' → tag y = tag' x → budget' served' x → budget served y
/-- The simulator draws, and runs the one below. -/
structure Simulates (R : Relation K M G Rq Sh) (R' : Relation K' M G Rq' Sh') (S : Simulator B Sh) (S' : Simulator O.argument Sh') where
  state : S.State → S'.State
  start : S'.start = S.start.map (Option.map fun a => (X.start a.1, state a.2))
  answer : ∀ s q, S'.answer (state s) q = (S.answer s q).map fun o => (o.1, state o.2)
  prove : ∀ m g x, R'.holds x.1 m g x.2 → R'.takes x.1 x.2 → ∀ s, S'.prove (state s) x (R'.shown x.1 m g x.2) =
    (PMF.uniformOfFintype (Fin (X.draws x + 1))).bind fun r => let y := X.pick x r; (S.prove s y (R.shown y.1 m g y.2)).map fun o => (X.pack x r o.1, state o.2)
variable {tag : K × Rq → T} {tag' : K' × Rq' → T}
abbrev Fits (tag : K × Rq → T) (tag' : K' × Rq' → T) : B.View → O.argument.View → Prop := Drawing.Fits tag tag' X.start X.Ok
variable (V : O.argument.Watcher) (Z : O.argument.Environment)
def watcher : B.Watcher := fun i => down X.draws X.pack Z (V (X.start i)) ⟨X.start i, [], [], []⟩
def back (v : B.View) : O.argument.View := replay X.pack Z (V (X.start v.ivk)) ⟨X.start v.ivk, [], [], []⟩ v.sessions v.trace v.coins
variable (tag tag') in
def asker : B.Environment := Drawing.asker X.draws X.pick Z tag tag' (X.back V Z)
variable {X V Z} {m : M} {g : G}
theorem fair_asker (C : X.Carries R R' budget budget' tag tag') (fair : Fair R' O.argument budget' m g Z) : Fair R B budget m g (X.asker tag tag' V Z) := fun v y e => by
  simp only [asker, Drawing.asker, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at e
  obtain ⟨same, x, e, rfl⟩ := e; obtain ⟨a, b, c⟩ := fair _ _ e
  obtain ⟨⟨d, d'⟩, t, -⟩ := C.served x m g a b _ (min_le_right (v.coins.getLastD 0) _)
  exact ⟨d, d', C.within _ _ x _ (by simpa only [List.map_map, Function.comp_def] using same) t c⟩
theorem withKeys_eq {α} (rest : O.argument.Keys → OracleAlgorithm lam α) : O.argument.withKeys rest = B.withKeys fun k => rest (X.up k) :=
  (congrArg (OracleAlgorithm.bind · _) X.index).trans ((Proof.bind_assoc B.index _ _).trans (congrArg B.index.bind (funext fun o => by cases o <;> rfl)))
theorem bind_on {α β} {p : PMF α} {f h : α → PMF β} (same : ∀ a ∈ p.support, f a = h a) : p.bind f = p.bind h := by
  ext b; simp only [PMF.bind_apply]; refine tsum_congr fun a => ?_
  by_cases z : p a = 0; · simp only [z, zero_mul]
  rw [same a z]
theorem real_eq (C : X.Carries R R' budget budget' tag tag') (fair : Fair R' O.argument budget' m g Z) (f) : let run := (realExp B m g (X.watcher V Z) (X.asker tag tag' V Z)).run f
    (realExp O.argument m g V Z).run f = run.map (Option.map (X.back V Z)) ∧ ∀ w, some w ∈ run.support → X.Made w.ivk.1 ∧ X.Fits tag tag' w (X.back V Z w) := by
  have k (keys : B.Keys) (made : X.Made keys) (p s) := loop_eq (tag := tag) (tag' := tag') (Z := Z) (start := X.start) (W := honest B keys f) (W' := honest O.argument (X.up keys) f) id
    (fun s q => (PMF.pure_map (fun o : _ × B.State => (o.1, o.2)) (f q, s)).symm) (fun u x e => let y := fair u x e; ⟨fun r le => (C.served x m g y.1 y.2.1 r le).2, (X.proves f keys made · x)⟩)
    (X.back V Z) (V (X.start (keys, p))) ⟨X.start (keys, p), [], [], []⟩ ⟨(keys, p), [], [], []⟩ s ⟨rfl, rfl, rfl, nofun⟩ fun _ _ _ => rfl
  simp only [realExp]; rw [X.withKeys_eq]
  simp only [Argument.withKeys, run_bind, PMF.map_bind]
  refine ⟨bind_on fun o made => ?_, fun w mem => ?_⟩
  · obtain _ | keys := o; · exact (PMF.pure_map (Option.map _) none).symm
    simp only [bind, run_bind, real_loop, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map, PMF.bind_bind]
    refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
    exact (congrArg (PMF.bind · _) (k keys (X.made f _ made) ((a.1, a.2.1), b.1, b.2.1) b.2.2).1).trans (PMF.bind_map ..)
  · obtain ⟨_ | keys, made, mem⟩ := (PMF.mem_support_bind_iff ..).1 mem; · cases (PMF.mem_support_pure_iff ..).1 mem
    simp only [bind, run_bind, real_loop, OracleAlgorithm.run, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at mem
    obtain ⟨_, ⟨a, -, b, -, mem⟩, ⟨⟩⟩ := mem
    obtain ⟨i, j⟩ := (k keys (X.made f _ made) ((a.1, a.2.1), b.1, b.2.1) b.2.2).2 w mem
    exact ⟨i ▸ X.made f _ made, j⟩
theorem ideal_eq (C : X.Carries R R' budget budget' tag tag') (fair : Fair R' O.argument budget' m g Z) {S S'} (Y : X.Simulates R R' S S') : let run := idealExp R B S m g (X.watcher V Z) (X.asker tag tag' V Z)
    idealExp R' O.argument S' m g V Z = run.map (Option.map (X.back V Z)) ∧ ∀ w, some w ∈ run.support → (X.back V Z w).trace = w.trace := by
  have k (i s) := loop_eq (tag := tag) (tag' := tag') (Z := Z) (start := X.start) (W := ⟨S.State, S.answer, fun s x => S.prove s x (R.shown x.1 m g x.2)⟩) (W' := ⟨S'.State, S'.answer, fun s x => S'.prove s x (R'.shown x.1 m g x.2)⟩) Y.state Y.answer
    (fun u x e => let y := fair u x e; ⟨fun r le => (C.served x m g y.1 y.2.1 r le).2, Y.prove m g x y.1 y.2.1⟩) (X.back V Z) (V (X.start i)) ⟨X.start i, [], [], []⟩ ⟨i, [], [], []⟩ s ⟨rfl, rfl, rfl, nofun⟩ fun _ _ _ => rfl
  simp only [idealExp, ideal_loop, Y.start, PMF.bind_map, PMF.map_bind]
  refine ⟨congrArg _ (funext fun o => ?_), fun w mem => ?_⟩
  · obtain _ | a := o; · exact (PMF.pure_map (Option.map _) none).symm
    exact (congrArg (PMF.map some) (k a.1 a.2).1).trans ((PMF.map_comp ..).trans (Eq.symm ((PMF.map_comp ..).trans rfl)))
  · obtain ⟨_ | a, -, mem⟩ := (PMF.mem_support_bind_iff ..).1 mem; · cases (PMF.mem_support_pure_iff ..).1 mem
    obtain ⟨_, y, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 mem
    exact ((k a.1 a.2).2 w y).2.2
theorem run_withTrace {α} (f) (c : OracleAlgorithm lam α) : (c.withTrace.run f).map Prod.fst = c.run f := by
  induction c with
  | pure a => exact PMF.pure_map ..
  | query q k ih => simp only [OracleAlgorithm.withTrace, OracleAlgorithm.run, run_bind, PMF.map_bind, PMF.pure_map, ← ih]; rfl
  | sample n k ih => simp only [OracleAlgorithm.withTrace, OracleAlgorithm.run, PMF.map_bind, ih]
variable (X) in
/-- **A cheat is one below**, if the judges agree on the indexer's keys. -/
theorem cheats {E : Extractor B} {A : Type} {judge judge'} {Wrong : _ → _ → A → Prop} {ε} (same : ∀ f k, X.Made k → ∀ c c' a, OracleAlgorithm.run f (judge' (X.up k) c c' a) = OracleAlgorithm.run f (judge k c c' a)) (h : CheatsAtMost B E judge Wrong ε) : CheatsAtMost O.argument ⟨E.model, E.safeguards⟩ judge' Wrong ε := by
  intro a b St committer prover x y
  refine le_of_eq_of_le (MeasureTheory.lintegral_congr fun f => congrArg (prob · _) ?_) (h a b St (fun k => committer (X.up k)) prover (fun _ => x _) y)
  have e : O.argument.index.withTrace = _ := (congrArg OracleAlgorithm.withTrace X.index).trans (withTrace_map B.index _)
  unfold Argument.withKeysAndTrace; rw [e, Proof.bind_assoc, run_bind, run_bind]
  refine bind_on fun o mem => ?_
  obtain ⟨_ | k, first⟩ := o; · rfl
  have := same f k (X.made f k (run_withTrace f B.index ▸ (PMF.mem_support_map_iff ..).2 ⟨_, mem, rfl⟩))
  simp only [Proof.pure_bind, Option.map_some, bind, run_bind]
  exact congrArg (PMF.bind · _) (congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg (PMF.bind · _) (this ..))))
/-- What steps 5 and 7 get, read below. -/
def below (X : O.Through) {C : Type} (x : K' × C × Rq' × O.Proof) : Option (K × C × Rq × B.Proof) := (X.unpack (x.1, x.2.2.1) x.2.2.2).map fun y => (y.1.1, x.2.1, y.1.2, y.2)
theorem accepts (f) {k} (made : X.Made k) (c c' x) : (O.argument.acceptsAll (X.up k) c c' x).run f = ((X.below x).elim (.pure false) (B.acceptsAll k c c')).run f := by
  have e : (O.argument.verify ((X.up k).2 x.1).2 c c' x.2.2.1 x.2.2.2).run f = _ := X.verifies f k made c c' (x.1, x.2.2.1) x.2.2.2
  unfold below Argument.acceptsAll; revert e
  cases X.unpack (x.1, x.2.2.1) x.2.2.2 <;> intro e <;> simp only [bind, pure, run_bind, e, OracleAlgorithm.run, Option.elim, Option.map, PMF.pure_bind, Bool.and_false, PMF.bind_const]
  rfl
theorem unserved (C : X.Carries R R' budget budget' tag tag') (fair : Fair R' O.argument budget' m g Z) (f) :
    PrCoins f (realExp O.argument m g V Z) {out | ∃ v ∈ out, ¬Served O.argument f v} ≤ PrCoins f (realExp B m g (X.watcher V Z) (X.asker tag tag' V Z)) {out | ∃ v ∈ out, ¬Served B f v} := by
  obtain ⟨e, u⟩ := real_eq (V := V) C fair f
  unfold PrCoins; rw [e, prob_map]; refine Counting.prob_on ?_
  rintro (_ | w) y ⟨v, ⟨⟩, bad⟩
  obtain ⟨made, fits⟩ := u w y
  refine ⟨_, rfl, fun good => bad ?_⟩
  generalize X.back V Z w = v at fits; obtain ⟨_, ss, _, _⟩ := v; obtain ⟨⟨keys, p⟩, _, _, _⟩ := w; cases fits.1
  refine ⟨good.1, fun s mem => ?_⟩
  obtain ⟨z, i, j | j⟩ := fits.4 s mem
  · have := X.verifies f keys made p.1.1 p.2.1 s.1 s.2
    rw [j] at this; exact (congrArg (prob · {false}) this).trans (good.2 z i)
  · have no := good.2 z i
    rw [j] at no; exact absurd ((prob_pure ..).symm.trans no) (by simp)
/-- **All four carry over**, at the same errors. -/
theorem isArgument (C : X.Carries R R' budget budget' tag tag') {E S S' α β ε ζ} (Y : X.Simulates R R' S S') (h : IsArgument R B budget E S α β ε ζ) : IsArgument R' O.argument budget' ⟨E.model, E.safeguards⟩ S' α β ε ζ := by
  refine ⟨⟨fun m g => ?_, fun m g V Z fair f => ?_⟩, ⟨X.cheats (fun _ _ _ _ _ _ => rfl) h.binding.1, X.cheats (fun _ _ _ _ _ _ => rfl) h.binding.2, X.cheats (fun _ _ _ _ _ _ => rfl) h.binding.3, X.cheats (fun _ _ _ _ _ _ => rfl) h.binding.4⟩, ?_, fun m g t V Z fair bound => ?_⟩
  · exact (congrArg (Pr · _) (X.withKeys_eq _)).trans_le (h.completeness.opens m g)
  · exact (unserved C fair f).trans (h.completeness.serves m g (X.watcher V Z) _ (fair_asker (V := V) C fair) f)
  · refine X.cheats (fun f _ => accepts f) (Counting.cheats_some X.below (fun k c c' x y e => by rw [Option.mem_def.1 e]; rfl) (fun k c c' x f e => ?_) ?_ h.soundness)
    · rw [e]; exact fun z => nomatch (PMF.mem_support_pure_iff ..).1 z
    · rintro m g x y e bad ⟨w, a, s, b, right⟩
      obtain ⟨z, i, rfl⟩ := Option.map_eq_some_iff.1 e
      exact bad ⟨w, a, s, b, C.sound _ _ _ _ z i right⟩
  · obtain ⟨near, once⟩ := h.zeroKnowledge m g t (X.watcher V Z) _ (fair_asker (V := V) C fair) fun _ => down_bound _ _ _ _ _ _ (bound _)
    obtain ⟨e, same⟩ := ideal_eq (V := V) C fair Y
    rw [e]; refine ⟨le_trans (iSup_le fun E => le_iSup_of_le (Option.map (X.back V Z) ⁻¹' E) (le_of_eq ?_)) near, le_antisymm (le_trans ?_ once.le) zero_le⟩
    · have : Pr (realExp O.argument m g V Z) (fun _ => E) = Pr (realExp B m g (X.watcher V Z) (X.asker tag tag' V Z)) fun _ => Option.map (X.back V Z) ⁻¹' E := MeasureTheory.lintegral_congr fun f => by
        unfold PrCoins; rw [(real_eq C fair f).1, prob_map]
      simp only [this, prob_map]
    · rw [prob_map]; refine Counting.prob_on ?_
      rintro (_ | w) y ⟨v, ⟨⟩, bad⟩
      exact ⟨w, rfl, same w y ▸ bad⟩
end Through
end Overlay

/-! ## The step of KL/ArchRequest -/

namespace Moves
variable {Key Room Asked Group : Type} {X : Moves Key Rq Room Asked} {A : Argument lam Key M G Rq} {P : RoomKeys A X.room} {R : Relation Key M G Rq Sh} {R' : Relation Room M G Asked Sh}
theorem cast_made {F : Room → Type} (f : ∀ ρ, F ρ) {a b : Room} (e : a = b) : (e ▸ f a : F b) = f b := by cases e; rfl
variable (X) in
/-- The key below that a place names, if the verifier's test passes. -/
def passing (ρ : Room) (x : Asked) (place : X.Place) : Option Key := if X.room (X.key place x) = ρ ∧ X.allows ρ x then some (X.key place x) else none
variable (P) in
def Made (keys : A.Keys) : Prop := ∀ name, (P.prover name (P.made keys (X.room name)).1, P.verifier name (P.made keys (X.room name)).2) = keys.2 name
theorem check_eq {keys} (made : Made P keys) (ρ x place below) : X.check P ((X.keys P keys).2 ρ).2 x place below = (X.passing ρ x place).elim (.pure false) fun name => below (keys.2 name).2 := by
  unfold check passing
  by_cases fits : X.room (X.key place x) = ρ ∧ X.allows ρ x
  · erw [dif_pos fits, if_pos fits, cast_made (fun ρ => (P.made keys ρ).2)]; exact congrArg (below ·.2) (made _)
  · erw [dif_neg fits, if_neg fits]; rfl
theorem prover_eq {keys} (made : Made P keys) (ρ x r) : P.prover (X.key (X.place ρ x r) x) ((X.stays ..).symm ▸ ((X.keys P keys).2 ρ).1.2) = (keys.2 (X.key (X.place ρ x r) x)).1 := by
  erw [cast_made (fun ρ => (P.made keys ρ).1)]; exact congrArg (·.1) (made _)
variable (X P) in
def overlay : Overlay A Room Asked := let A' := X.argument P; ⟨_, _, _, A'.index, A'.prove, A'.verify⟩
def through (faithful : P.Faithful) : (X.overlay P).Through where
  keys k := (X.keys P k).2
  draws x := X.draws x.1 x.2
  pick x r := (X.key (X.place x.1 x.2 r) x.2, X.request x.2)
  pack x r π := (X.place x.1 x.2 r, π)
  unpack x π := (X.passing x.1 x.2 π.1).map fun name => ((name, X.request x.2), π.2)
  Made := Made P
  made := faithful
  index := rfl
  proves f k made st x := congrArg (PMF.bind _) (funext fun r => (run_bind ..).trans (congrArg (fun key => ((A.prove key st (X.request x.2)).run f).map fun o : _ × _ => ((X.place x.1 x.2 r, o.1), o.2)) (prover_eq made x.1 x.2 r)))
  verifies f k made c c' x π := (congrArg (·.run f) (check_eq made x.1 x.2 π.1 fun key => A.verify key c c' (X.request x.2) π.2)).trans (by cases X.passing x.1 x.2 π.1 <;> rfl)
theorem passing_iff {ρ x place name} : X.passing ρ x place = some name ↔ (X.room (X.key place x) = ρ ∧ X.allows ρ x) ∧ X.key place x = name := by simp only [passing, Option.ite_none_right_eq_some, Option.some.injEq]
/-- Budgets that read a tag of each turn alone. -/
def Tagged {X Y : Type} (tag : Y → T) (tag' : X → T) (budget : List Y → Y → Prop) (budget' : List X → X → Prop) : Prop := ∀ served served' x y, List.map tag served = List.map tag' served' → tag y = tag' x → budget' served' x → budget served y
theorem carries (faithful : P.Faithful) (C : X.Carries R R') (group : Room → Group) {budget budget'} (within : Tagged (fun y => group (X.room y.1)) (group ·.1) budget budget') :
    (through faithful).Carries R R' budget budget' (fun y => group (X.room y.1)) (group ·.1) := by
  refine ⟨fun x π m g y e right => ?_, fun x m g a b r le => ?_, within⟩
  · obtain ⟨_, z, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨⟨i, j⟩, rfl⟩ := passing_iff.1 z
    exact i ▸ C.sound _ _ _ _ (i ▸ j) right
  · obtain ⟨allowed, k⟩ := C.served _ _ _ _ a b
    exact ⟨⟨(k r le).1, (k r le).2.1⟩, congrArg group (X.stays ..), fun π => .inl (congrArg (Option.map _) (passing_iff.2 ⟨⟨X.stays .., allowed⟩, rfl⟩))⟩
def simulates (faithful : P.Faithful) (C : X.Carries R R') (S : Simulator A Sh) : (through faithful).Simulates R R' S (X.simulator P S) := ⟨id, rfl, fun _ _ => (PMF.map_id _).symm, fun _ _ _ a b s =>
  congrArg (PMF.bind _) (funext fun r => congrArg (fun shown => PMF.map _ (S.prove s _ shown)) ((C.served _ _ _ _ a b).2 r (Nat.le_of_lt_succ r.2)).2.2.symm)⟩
/-- **Without links**, at any budgets that read the room's group alone. -/
theorem isArgument (faithful : P.Faithful) (C : X.Carries R R') (group : Room → Group) {budget budget'} (within : Tagged (fun y => group (X.room y.1)) (group ·.1) budget budget') {E S α β ε ζ}
    (h : IsArgument R A budget E S α β ε ζ) : IsArgument R' (X.argument P) budget' (X.extractor P E) (X.simulator P S) α β ε ζ :=
  Overlay.Through.isArgument (carries faithful C group within) (simulates faithful C S) h
section
variable {L : LinkingByKey A Group} {group : Room → Group} (any : Asked)
variable (X P L group) in
def linkedOverlay : Overlay (L.argument (group <| X.room ·)) Room (Option Asked) := let A' := (X.byKey P L).argument group; ⟨_, _, _, A'.index, A'.prove, A'.verify⟩
theorem once {α} (p : Fin 1 → PMF α) : (PMF.uniformOfFintype (Fin 1)).bind p = p 0 := (congrArg (PMF.bind _) (funext fun r => congrArg p (Subsingleton.elim r 0))).trans (PMF.bind_const ..)
variable (X) in
def home (ρ : Room) : Key := X.key (X.place ρ any 0) any
def linkedThrough (faithful : P.Faithful) : (X.linkedOverlay P L group).Through where
  keys k := (Argument.Keys.withGroups (A := X.argument P) group (X.keys P (ByKey.downKeys _ L k))).2
  draws x := x.2.elim 0 (X.draws x.1)
  pick x r := (x.2.elim (X.home any x.1) fun a => X.key (X.place x.1 a r) a, x.2.map X.request)
  pack x r := Sum.map id fun π => (π.1, X.place x.1 (x.2.getD any) r, π.2)
  unpack
    | (ρ, none), .inl link => some ((X.home any ρ, none), .inl link)
    | (ρ, some a), .inr (link, π) => (X.passing ρ a π.1).map fun name => ((name, some (X.request a)), .inr (link, π.2))
    | _, _ => none
  Made k := ∃ below : A.Keys, Made P below ∧ k = below.withGroups (group <| X.room ·)
  made f k mem := by
    erw [run_bind] at mem; obtain ⟨_ | below, a, b⟩ := (PMF.mem_support_bind_iff ..).1 mem <;> cases (PMF.mem_support_pure_iff ..).1 b
    exact ⟨below, faithful f _ a, rfl⟩
  index := (Proof.bind_assoc A.index ..).trans (Eq.trans (congrArg A.index.bind (funext fun o => by cases o <;> rfl)) (Proof.bind_assoc A.index ..).symm)
  proves := by
    rintro f _ ⟨k, made, rfl⟩ st ⟨ρ, _ | a⟩
    · refine Eq.trans ?_ (once _).symm
      simp only [linkedOverlay, LinkingByKey.argument, byKey, Argument.Keys.withGroups, home, Option.elim, Option.map, X.stays, run_bind, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map]; exact run_bind ..
    · refine (run_bind ..).trans ((PMF.bind_bind ..).trans (congrArg (PMF.bind _) (funext fun r => ?_)))
      simp only [LinkingByKey.argument, Argument.Keys.withGroups, Option.elim, Option.map, X.stays, run_bind, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map]
      erw [prover_eq made, run_bind, PMF.bind_bind]; exact congrArg _ (funext fun _ => PMF.pure_bind ..)
  verifies := by
    rintro f _ ⟨k, made, rfl⟩ c c' ⟨ρ, _ | a⟩ (l | ⟨_ | l, place, π⟩) <;> try rfl
    · simp only [linkedOverlay, LinkingByKey.argument, Argument.Keys.withGroups, home, Option.elim, X.stays]; rfl
    · refine (congrArg (·.run f) (check_eq made ρ a place fun key => A.verify key c c' (X.request a) π)).trans ?_
      dsimp only; cases X.passing ρ a place <;> rfl
    · refine (congrArg (fun t : OracleAlgorithm lam Bool => ((L.verifyLink k.1 (group ρ) c c' l.1 l.2).bind fun x => t.bind fun y => .pure (x && y)).run f) (check_eq made ρ a place fun key => L.verifyOn key c c' l.1 (X.request a) π)).trans ?_
      dsimp only; obtain e | ⟨_, e⟩ := Option.eq_none_or_eq_some (X.passing ρ a place) <;> rw [e]
      · simp only [Option.elim, Option.map, run_bind, OracleAlgorithm.run, PMF.pure_bind, Bool.and_false, PMF.bind_const]
      · obtain ⟨⟨rfl, -⟩, rfl⟩ := passing_iff.1 e; rfl
theorem linkedCarries (faithful : P.Faithful) (C : X.Carries R R') {budget budget'} (within : Tagged (fun y => (group (X.room y.1), y.2.isSome)) (fun x => (group x.1, x.2.isSome)) budget budget') :
    (linkedThrough (L := L) (group := group) any faithful).Carries R.withLinks R'.withLinks budget budget' (fun y => (group (X.room y.1), y.2.isSome)) fun x => (group x.1, x.2.isSome) := by
  refine ⟨?_, ?_, within⟩
  · rintro ⟨ρ, _ | a⟩ (l | ⟨l, place, π⟩) m g y e right _ ⟨⟩; · cases e
    obtain ⟨_, z, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨⟨rfl, j⟩, rfl⟩ := passing_iff.1 z
    exact C.sound _ _ _ _ j (right _ rfl)
  · rintro ⟨ρ, _ | a⟩ m g x y r le
    · exact ⟨⟨nofun, nofun⟩, congrArg (group ·, false) (X.stays ..), fun | .inl _ => .inl rfl | .inr _ => .inr fun _ _ _ => rfl⟩
    obtain ⟨allowed, k⟩ := C.served _ _ _ _ (x a rfl) (y a rfl)
    exact ⟨⟨by rintro _ ⟨⟩; exact (k r le).1, by rintro _ ⟨⟩; exact (k r le).2.1⟩, congrArg (group ·, true) (X.stays ..),
      fun | .inl _ => .inr fun _ _ _ => rfl | .inr _ => .inl (congrArg (Option.map _) (passing_iff.2 ⟨⟨X.stays .., allowed⟩, rfl⟩))⟩
def linkedSimulates (faithful : P.Faithful) (C : X.Carries R R') (S : L.Simulator Sh) :
    (linkedThrough (group := group) any faithful).Simulates R.withLinks R'.withLinks (S.linked _) (LinkingByKey.Simulator.linked (L := X.byKey P L) group ⟨X.simulator P S.toSimulator, S.renew⟩) := by
  refine ⟨id, ?_, fun _ _ => (PMF.map_id _).symm, ?_⟩
  · exact (PMF.map_comp ..).trans (Eq.trans (congrArg (PMF.map · _) (funext fun o => by cases o <;> rfl)) (PMF.map_comp ..).symm)
  · rintro m g ⟨ρ, _ | a⟩ x y s
    · refine Eq.trans ?_ (once _).symm
      simp only [linkedThrough, LinkingByKey.Simulator.linked, Relation.withLinks, home, Option.elim, Option.map, X.stays, PMF.map_comp]; rfl
    · refine (PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun r => ?_))
      have e := ((C.served _ _ _ _ (x a rfl) (y a rfl)).2 r (Nat.le_of_lt_succ r.2)).2.2
      simp only [linkedThrough, LinkingByKey.Simulator.linked, Relation.withLinks, Option.elim, Option.map, X.stays, PMF.map_comp, e]; exact PMF.map_comp ..
/-- **With links by key**, at any budgets that read the room's group and the kind of turn alone. -/
theorem isLinked [Nonempty Asked] (faithful : P.Faithful) (C : X.Carries R R') {budget budget'} (within : Tagged (fun y => (group (X.room y.1), y.2.isSome)) (fun x => (group x.1, x.2.isSome)) budget budget') {E} {S : L.Simulator Sh} {α β ε ζ}
    (h : IsArgument R.withLinks (L.argument (group <| X.room ·)) budget (L.extractor _ E) (S.linked _) α β ε ζ) :
    IsArgument R'.withLinks ((X.byKey P L).argument group) budget' ((X.byKey P L).extractor group (X.extractor P E)) (LinkingByKey.Simulator.linked group ⟨X.simulator P S.toSimulator, S.renew⟩) α β ε ζ :=
  let ⟨any⟩ := ‹Nonempty Asked›; Overlay.Through.isArgument (linkedCarries any faithful C within) (linkedSimulates any faithful C S) h
end
section
variable {L : Linking A} (any : Asked)
variable (X P L) in
def linkingOverlay : Overlay L.argument Room (Option Asked) := let A' := (X.linking P L).argument; ⟨_, _, _, A'.index, A'.prove, A'.verify⟩
def linkingThrough (faithful : P.Faithful) : (X.linkingOverlay P L).Through where
  keys k := (Argument.Keys.withCommitKeys (A := X.argument P) (X.keys P (downKeys L k))).2
  draws x := x.2.elim 0 (X.draws x.1)
  pick x r := (x.2.elim (X.home any x.1) fun a => X.key (X.place x.1 a r) a, x.2.map X.request)
  pack x r := Sum.map id fun π => (π.1, X.place x.1 (x.2.getD any) r, π.2)
  unpack
    | (ρ, none), .inl link => some ((X.home any ρ, none), .inl link)
    | (ρ, some a), .inr (link, π) => (X.passing ρ a π.1).map fun name => ((name, some (X.request a)), .inr (link, π.2))
    | _, _ => none
  Made k := ∃ below : A.Keys, Made P below ∧ k = below.withCommitKeys
  made f k mem := by
    erw [run_bind] at mem; obtain ⟨_ | below, a, b⟩ := (PMF.mem_support_bind_iff ..).1 mem <;> cases (PMF.mem_support_pure_iff ..).1 b
    exact ⟨below, faithful f _ a, rfl⟩
  index := (Proof.bind_assoc A.index ..).trans (Eq.trans (congrArg A.index.bind (funext fun o => by cases o <;> rfl)) (Proof.bind_assoc A.index ..).symm)
  proves := by
    rintro f _ ⟨k, made, rfl⟩ st ⟨ρ, _ | a⟩
    · refine Eq.trans ?_ (once _).symm
      simp only [linkingOverlay, Linking.argument, linking, Argument.Keys.withCommitKeys, Option.elim, Option.map, run_bind, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map]; exact run_bind ..
    · refine (run_bind ..).trans ((PMF.bind_bind ..).trans (congrArg (PMF.bind _) (funext fun r => ?_)))
      simp only [Linking.argument, Argument.Keys.withCommitKeys, Option.elim, Option.map, run_bind, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map]
      erw [prover_eq made, run_bind, PMF.bind_bind]; exact congrArg _ (funext fun _ => PMF.pure_bind ..)
  verifies := by
    rintro f _ ⟨k, made, rfl⟩ c c' ⟨ρ, _ | a⟩ (l | ⟨_ | l, place, π⟩) <;> try rfl
    · refine (congrArg (·.run f) (check_eq made ρ a place fun key => A.verify key c c' (X.request a) π)).trans ?_
      dsimp only; cases X.passing ρ a place <;> rfl
    · refine (congrArg (fun t : OracleAlgorithm lam Bool => ((L.verifyLink k.1 c c' l.1 l.2).bind fun x => t.bind fun y => .pure (x && y)).run f) (check_eq made ρ a place fun key => L.verifyOn key c c' l.1 (X.request a) π)).trans ?_
      dsimp only; cases X.passing ρ a place; swap; · rfl
      simp only [Option.elim, Option.map, run_bind, OracleAlgorithm.run, PMF.pure_bind, Bool.and_false, PMF.bind_const]
theorem linkingCarries (faithful : P.Faithful) (C : X.Carries R R') {budget budget'} (within : Tagged (·.2.isSome) (·.2.isSome) budget budget') :
    (linkingThrough (L := L) any faithful).Carries R.withLinks R'.withLinks budget budget' (·.2.isSome) (·.2.isSome) := by
  refine ⟨?_, ?_, within⟩
  · rintro ⟨ρ, _ | a⟩ (l | ⟨l, place, π⟩) m g y e right _ ⟨⟩; · cases e
    obtain ⟨_, z, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨⟨rfl, j⟩, rfl⟩ := passing_iff.1 z
    exact C.sound _ _ _ _ j (right _ rfl)
  · rintro ⟨ρ, _ | a⟩ m g x y r le
    · exact ⟨⟨nofun, nofun⟩, rfl, fun | .inl _ => .inl rfl | .inr _ => .inr fun _ _ _ => rfl⟩
    obtain ⟨allowed, k⟩ := C.served _ _ _ _ (x a rfl) (y a rfl)
    exact ⟨⟨by rintro _ ⟨⟩; exact (k r le).1, by rintro _ ⟨⟩; exact (k r le).2.1⟩, rfl,
      fun | .inl _ => .inr fun _ _ _ => rfl | .inr _ => .inl (congrArg (Option.map _) (passing_iff.2 ⟨⟨X.stays .., allowed⟩, rfl⟩))⟩
def linkingSimulates (faithful : P.Faithful) (C : X.Carries R R') (S : L.Simulator Sh) :
    (linkingThrough any faithful).Simulates R.withLinks R'.withLinks S.linked (Linking.Simulator.linked (L := X.linking P L) ⟨X.simulator P S.toSimulator, S.renew⟩) := by
  refine ⟨id, ?_, fun _ _ => (PMF.map_id _).symm, ?_⟩
  · exact (PMF.map_comp ..).trans (Eq.trans (congrArg (PMF.map · _) (funext fun o => by cases o <;> rfl)) (PMF.map_comp ..).symm)
  · rintro m g ⟨ρ, _ | a⟩ x y s
    · refine Eq.trans ?_ (once _).symm
      exact Eq.symm ((PMF.map_comp ..).trans rfl)
    · refine (PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun r => ?_))
      have e := ((C.served _ _ _ _ (x a rfl) (y a rfl)).2 r (Nat.le_of_lt_succ r.2)).2.2
      simp only [linkingThrough, Linking.Simulator.linked, Relation.withLinks, Option.elim, Option.map, PMF.map_comp, e]; exact PMF.map_comp ..
end
theorem renewing_iff {links N turns} {served : List (Key × Option Rq)} {x} : renewing links N turns served x ↔ let kinds := served.map (·.2.isSome)
    kinds.length < turns ∧ if x.2.isSome then (kinds.reverse.takeWhile id).length < N else kinds.countP (!·) < links := by
  obtain ⟨_, _ | _⟩ := x <;> simp [renewing, ← List.map_reverse, List.takeWhile_map, List.countP_map, Function.comp_def]
theorem byGroup_iff {group : Key → Group} {turns} {budget : Group → Budget Key Rq} (kind : Rq → T) {Q : Group → List T → T → Prop} (reads : ∀ g served x, budget g served x ↔ Q g (served.map (kind ·.2)) (kind x.2)) {served x} :
    byGroup group turns budget served x ↔ let tags := served.map fun y => (group y.1, kind y.2)
      tags.length < turns ∧ Q (group x.1) ((tags.filter (·.1 = group x.1)).map (·.2)) (kind x.2) := by
  simp only [byGroup, reads, List.length_map, List.filter_map, List.map_map, Function.comp_def]
theorem tagged_upTo {N} : Tagged (fun _ => ()) (fun _ => ()) (upTo (Key := Key) (Request := Rq) N) (upTo (Key := Room) (Request := Asked) N) := fun _ _ _ _ same _ k => lt_of_eq_of_lt (by simpa using congrArg List.length same) k
theorem tagged_renewing {links N turns} : Tagged (·.2.isSome) (·.2.isSome) (renewing (Key := Key) (Request := Rq) links N turns) (renewing (Key := Room) (Request := Asked) links N turns) := fun _ _ _ _ same now k => by
  dsimp only at now; rw [renewing_iff] at k ⊢; rwa [same, now]
theorem tagged_upToByGroup {group : Room → Group} {N : Group → ℕ} {turns} : Tagged (fun y => group (X.room y.1)) (group ·.1) (byGroup (Request := Rq) (group <| X.room ·) turns fun g => upTo (N g)) (byGroup (Request := Asked) group turns fun g => upTo (N g)) := fun served served' x y same now k => by
  rw [byGroup_iff (fun _ => ()) (Q := fun g kinds _ => kinds.length < N g) fun _ _ _ => by simp [upTo]] at k ⊢
  have e : served.map (fun y => (group (X.room y.1), ())) = served'.map fun x => (group x.1, ()) := by simpa only [List.map_map, Function.comp_def] using congrArg (List.map (·, ())) same
  dsimp only at now; rwa [e, now]
theorem tagged_byGroup {group : Room → Group} {links N : Group → ℕ} {turns} : Tagged (fun y => (group (X.room y.1), y.2.isSome)) (fun x => (group x.1, x.2.isSome))
    (byGroup (Request := Option Rq) (group <| X.room ·) turns fun g => renewing (links g) (N g) turns) (byGroup (Request := Option Asked) group turns fun g => renewing (links g) (N g) turns) := fun _ _ _ _ same now k => by
  rw [byGroup_iff Option.isSome (Q := fun g kinds now => kinds.length < turns ∧ if now then (kinds.reverse.takeWhile id).length < N g else kinds.countP (!·) < links g) fun _ _ _ => renewing_iff] at k ⊢
  rwa [same, (Prod.mk.inj now).1, (Prod.mk.inj now).2]
end Moves
open Moves
variable {Key Room Asked Group : Type} [Nonempty Asked] {X : Moves Key Rq Room Asked} {R : Relation Key M G Rq Sh} {R' : Relation Room M G Asked Sh}
/-- **All four carry over with links by key**, at the same errors. -/
theorem NamedByKey.moved_secure {N : NamedByKey lam Key M G Rq Sh Group} {P : RoomKeys N.argument X.room} (faithful : P.Faithful) (C : X.Carries R R') {group : Room → Group} {requests links turns α β ε ζ}
    (secure : N.Secure R (group <| X.room ·) requests links turns α β ε ζ) : (N.moved X P).Secure R' group requests links turns α β ε ζ :=
  ⟨isArgument faithful C group tagged_upToByGroup secure.core, isLinked faithful C tagged_byGroup secure.linked⟩
/-- **All four carry over with links**, at the same errors. -/
theorem Named.moved_secure {N : Named lam Key M G Rq Sh} {P : RoomKeys N.argument X.room} (faithful : P.Faithful) (C : X.Carries R R') {requests links turns α β ε ζ}
    (secure : N.Secure R requests links turns α β ε ζ) : (N.moved X P).Secure R' requests links turns α β ε ζ :=
  let ⟨any⟩ := ‹Nonempty Asked›
  ⟨isArgument faithful C (fun _ => ()) tagged_upTo secure.core, Overlay.Through.isArgument (linkingCarries any faithful C tagged_renewing) (linkingSimulates any faithful C N.simulator) secure.linked⟩
omit [Nonempty Asked]
theorem Moves.givesKeys {A : Argument lam Key M G Rq} (P : RoomKeys A X.room) : (X.argument P).GivesKeys ↔ A.GivesKeys := forall_congr' fun _ =>
  Eq.congr_left ((PrCoins_map ..).trans (congrArg _ (Set.ext fun | none => ⟨fun _ => rfl, fun _ => rfl⟩ | some _ => ⟨nofun, nofun⟩)))
/-- **Keys and verifier** are those below: steps 5 and 7 test place and request, and run at the key that these name. -/
theorem NamedByKey.moved_reads {N : NamedByKey lam Key M G Rq Sh Group} {P : RoomKeys N.argument X.room} (faithful : P.Faithful) (group : Room → Group) {f keys}
    (made : (N.linking.argument (group <| X.room ·)).index.run f = .pure (some keys)) : let A := (N.moved X P).linking.argument group
    ∃ own : A.Keys, A.index.run f = .pure (some own) ∧ ∀ ρ cm cm' proofs x link place proof, (A.acceptsAll own cm cm' (ρ, proofs, some x, .inr (link, place, proof))).run f =
      if X.room (X.key place x) = ρ ∧ X.allows ρ x then ((N.linking.argument (group <| X.room ·)).acceptsAll keys cm cm' (X.key place x, proofs, some (X.request x), .inr (link, proof))).run f else .pure false := by
  let Y any := linkedThrough (L := N.linking) (group := group) any faithful
  refine ⟨Argument.Keys.withGroups (A := X.argument P) group (X.keys P (ByKey.downKeys _ N.linking keys)), ?_, fun ρ cm cm' proofs x link place proof => ?_⟩
  · have e : ((N.moved X P).linking.argument group).index = (N.linking.argument (group <| X.room ·)).index.bind fun o => .pure (o.map fun k => Argument.Keys.withGroups (A := X.argument P) group (X.keys P (ByKey.downKeys _ N.linking k))) :=
      (Proof.bind_assoc N.argument.index ..).trans (Eq.trans (congrArg N.argument.index.bind (funext fun o => by cases o <;> rfl)) (Proof.bind_assoc N.argument.index ..).symm)
    rw [e]; exact (run_bind ..).trans ((congrArg (PMF.bind · _) made).trans (PMF.pure_bind ..))
  · refine (Overlay.Through.accepts (X := Y x) f ((Y x).made f keys (made ▸ (PMF.mem_support_pure_iff ..).2 rfl)) cm cm' (ρ, proofs, some x, .inr (link, place, proof))).trans ?_
    simp only [Y, Overlay.Through.below, linkedThrough, passing]; split <;> rfl
theorem Named.moved_reads {N : Named lam Key M G Rq Sh} {P : RoomKeys N.argument X.room} (faithful : P.Faithful) {f keys} (made : N.linking.argument.index.run f = .pure (some keys)) : let A := (N.moved X P).linking.argument
    ∃ own : A.Keys, A.index.run f = .pure (some own) ∧ ∀ ρ cm cm' proofs x link place proof, (A.acceptsAll own cm cm' (ρ, proofs, some x, .inr (link, place, proof))).run f =
      if X.room (X.key place x) = ρ ∧ X.allows ρ x then (N.linking.argument.acceptsAll keys cm cm' (X.key place x, proofs, some (X.request x), .inr (link, proof))).run f else .pure false := by
  have e : (N.argument.index.run f).map (Option.map Argument.Keys.withCommitKeys) = .pure (some keys) := (run_bind ..).symm.trans made
  obtain ⟨_ | below, mem, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ (PMF.mem_support_pure_iff ..).2 rfl : some keys ∈ PMF.support _)
  have fits : Made P below := faithful f _ mem
  refine ⟨Argument.Keys.withCommitKeys (A := X.argument P) (X.keys P below), ?_, fun ρ cm cm' proofs x link place proof => ?_⟩
  · have := congrArg (PMF.map (Option.map fun k => Argument.Keys.withCommitKeys (A := X.argument P) (X.keys P (downKeys N.linking k)))) e
    erw [PMF.map_comp, PMF.pure_map] at this
    refine ((run_bind ..).trans ((congrArg (PMF.bind · _) (run_bind ..)).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun o => ?_))))).trans this
    cases o <;> exact PMF.pure_bind ..
  · have k := check_eq fits ρ x place; unfold passing at k
    obtain _ | l := link <;> simp only [Argument.acceptsAll, Named.moved, Linking.argument, Moves.argument, Moves.linking, Argument.Keys.withCommitKeys] <;> erw [k] <;> split <;>
      first | rfl | simp only [bind, pure, run_bind, OracleAlgorithm.run, Option.elim, PMF.pure_bind, Bool.and_false, PMF.bind_const]
/-- A game whose judge reads no key of the indexer's carries over, with the test in front. -/
theorem Moves.underSeals {A : Argument lam Key M G Rq} (P : RoomKeys A X.room) {E : Extractor A} {Answer Answer' : Type} {judge : _ → _ → Answer → _} {Wrong Wrong' ε} (read : Answer' → Option Answer)
    (wrong : ∀ m g x, ∀ y ∈ read x, Wrong' m g x → Wrong m g y) (k : CheatsAtMost A E (fun _ => judge) Wrong ε) :
    CheatsAtMost (X.argument P) (X.extractor P E) (fun _ cm cm' x => (read x).elim (.pure false) (judge cm cm')) Wrong' ε := by
  have step : CheatsAtMost A E (fun _ cm cm' x => (read x).elim (.pure false) (judge cm cm')) Wrong' ε :=
    Counting.cheats_some read (fun _ _ _ x y e => by rw [Option.mem_def.1 e]; rfl) (fun _ _ _ x f e => by rw [e]; exact fun z => nomatch (PMF.mem_support_pure_iff ..).1 z) wrong k
  intro a b St committer prover x y
  have e : (X.argument P).index.withTrace = _ := withTrace_map A.index _
  unfold Argument.withKeysAndTrace; rw [e, Proof.bind_assoc]
  refine le_of_eq_of_le (congrArg (Pr · _) (congrArg A.index.withTrace.bind (funext fun o => ?_))) (step a b St (fun keys => committer (X.keys P keys)) prover (fun _ => x _) y)
  rcases o with ⟨_ | keys, first⟩ <;> rfl
end CommitAndProve.Preprocessing
