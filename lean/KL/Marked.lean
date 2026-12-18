-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Marked.lean: a service with links that is put back to an earlier state while its marks stand: the count of its turns isn't put back, and no batch runs on a copy that was left. -/
import KL.FinalRestored
import KL.Kits
import KL.Recast
import KL.Sealed
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference
open scoped Classical
local notation "RA" => RandomizedOracleAlgorithm
variable {I : Interface}
/-- The state in which the service goes on if an old state is put back now, before its next move, if it moves. None: the return is refused. -/
structure Marks (S : Service I) where
  mend : (next : Option (I.Mode × List ClientRequest)) → (old now : S.State) → Option S.State
/-- **The service that may be put back**, before each turn, to a state in which an earlier turn began. It answers no bit check. -/
def putBack (S : Service I) (marks : Marks S) (back : ℕ → I.Mode → List ClientRequest → Option ℕ) : Service I where
  State := S.State × List S.State
  start := S.start.bind fun started => .done (started.1, started.2.1, started.2.2, [])
  batch state mode requests := let now := (((back state.2.length mode requests).bind (state.2[·]?)).bind (marks.mend (some (mode, requests)) · state.1)).getD state.1
    (S.batch now mode requests).bind fun made => .done (made.1, made.2.1, made.2.2, state.2 ++ [now])
  part state _ _ := .done (none, state)
namespace Marks
/-- **The marks of a service with links** are its turns. A state of the same copy may be put back, and any state before a link. -/
def within {F : Type} (S : LinkingService I F) (budget : LinkBudget) : Marks (S.within budget) :=
  ⟨fun next old now => if old.1.count .link = now.1.count .link ∨ (∃ r, next = some (none, r)) ∧ budget.Allows now.1 (none : Option I.Mode) then some (now.1, old.2) else none⟩
def after {X : Type} (first : RA X) {s : X → Service I} (M : ∀ x, Marks (s x)) : Marks (Service.after first s) :=
  ⟨fun next old now => if h : old.1 = now.1 then ((M now.1).mend next (h ▸ old.2) now.2).map (⟨now.1, ·⟩) else none⟩
variable {S : Service I} (M : Marks S)
def recast {N P F : Type} (R : Recast I N P F) : Marks (S.recast R) := ⟨fun next old now => (M.mend (next.map fun n => (R.mode now.1 n.1, n.2)) old.2.2 now.2.2).map fun u => (old.1, old.2.1, u)⟩
def grading {Label : Type} (labels : Labels I.Mode Label) : Marks (S.grading labels) := ⟨fun next => M.mend (next.map fun n => (n.1, n.2.map (labels.tag n.1)))⟩
def routed (route : I.Mode → List ClientRequest → I.Mode) : Marks (KL.routed route S) := ⟨fun next => M.mend (next.map fun n => (route n.1 n.2, n.2))⟩
/-- Services side by side are put back all at once, if each one's marks let it. -/
def together {n : ℕ} {N : Fin n → Type} {D : Type} (draw : RA D) {s : ∀ i, Service (I.moded (N i))} (a) (M : ∀ i, Marks (s i)) : Marks (Kits.together draw s a) :=
  ⟨fun next old now => let each i := (M i).mend (next.bind fun n => if h : n.1.1 = i then some (h ▸ n.1.2, n.2) else none) (old.1 i) (now.1 i)
    if h : ∀ i, (each i).isSome then some (fun i => (each i).get (h i), old.2) else none⟩

/-! ## Proofs -/
/-- Two programs that ask and draw the same, with related results. -/
inductive Lock {α β : Type} (R : α → β → Prop) : RA α → RA β → Prop
  | done {a b} : R a b → Lock R (.done a) (.done b)
  | query {i k k'} : (∀ d, Lock R (k d) (k' d)) → Lock R (.query i k) (.query i k')
  | sample {n k k'} : (∀ d, Lock R (k d) (k' d)) → Lock R (.sample n k) (.sample n k')
namespace Lock
variable {α β γ δ : Type} {R : α → β → Prop} {Q : γ → δ → Prop} {x : RA α} {y : RA β}
theorem bind (k : Lock R x y) {f g} (e : ∀ a b, R a b → Lock Q (f a) (g b)) : Lock Q (x.bind f) (y.bind g) := by
  induction k with
  | done r => exact e _ _ r
  | query _ ih => exact .query ih
  | sample _ ih => exact .sample ih
theorem same (x : RA α) {f g} (e : ∀ a, Lock Q (f a) (g a)) : Lock Q (x.bind f) (x.bind g) := by
  induction x with
  | done a => exact e a
  | query _ _ ih => exact .query ih
  | sample _ _ ih => exact .sample ih
theorem run (k : Lock R x y) (h) {f : α → PMF γ} {g} (e : ∀ a b, R a b → f a = g b) : (x.run h).bind f = (y.run h).bind g := by
  induction k with
  | done r => exact (PMF.pure_bind ..).trans ((e _ _ r).trans (PMF.pure_bind ..).symm)
  | query _ ih => exact ih _
  | sample _ ih => exact (PMF.bind_bind ..).trans ((congrArg _ (funext ih)).trans (PMF.bind_bind ..).symm)
theorem few (k : Lock R x y) : ∀ {n}, y.QueryBound n → x.QueryBound n := by
  induction k with
  | done => exact fun _ => trivial
  | query _ ih => rintro (_ | n) b; exacts [b, fun d => ih d (b d)]
  | sample _ ih => exact fun b d => ih d (b d)
theorem always (k : Lock R x y) {P : β → Prop} : y.Always P → x.Always fun a => ∃ b, R a b ∧ P b := by
  induction k with
  | done r => exact fun p => ⟨_, r, p⟩
  | query _ ih => exact fun p d => ih d (p d)
  | sample _ ih => exact fun p d => ih d (p d)
end Lock
/-- After a return the service answers as before. -/
structure Safe where
  (Alike Later : S.State → S.State → Prop)
  alike : ∀ s, Alike s s
  later : ∀ s, Later s s
  step : ∀ {now s u m r}, Alike now s → (u = now ∨ ∃ old, Later old now ∧ M.mend (some (m, r)) old now = some u) →
    Lock (fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ Alike x.2.2 y.2.2 ∧ Later u x.2.2 ∧ ∀ t, Later t now → Later t x.2.2) (S.batch u m r) (S.batch s m r)
  idle : ∀ {now s old u}, Alike now s → Later old now → M.mend none old now = some u → Alike u s ∧ ∀ t, Later t now → Later t u
namespace Safe
variable {M} (k : M.Safe) (back : ℕ → I.Mode → List ClientRequest → Option ℕ)
def Holds (σ : (putBack S M back).State) (s : S.State) : Prop := k.Alike σ.1 s ∧ ∀ t ∈ σ.2, k.Later t σ.1
theorem turn {σ s} (e : k.Holds back σ s) (m r) : Lock (fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ k.Holds back x.2.2 y.2.2) ((putBack S M back).batch σ m r) ((S.batch s m r).bind .done) := by
  refine (k.step e.1 ?_).bind fun a b ⟨x, y, z, u, v⟩ => .done ⟨x, y, z, List.forall_mem_append.2 ⟨fun t n => v t (e.2 t n), List.forall_mem_singleton.2 u⟩⟩
  cases z : ((back σ.2.length m r).bind (σ.2[·]?)).bind (M.mend (some (m, r)) · σ.1); · exact .inl rfl
  obtain ⟨old, y, z⟩ := Option.bind_eq_some_iff.1 z; obtain ⟨_, -, y⟩ := Option.bind_eq_some_iff.1 y
  exact .inr ⟨old, e.2 _ (List.mem_of_getElem? y), z⟩
include k
theorem same (h) {limits : Limits I.Mode} (run : Run I { limits with parts := 0 }) :
    ((putBack S M back).world.experiment run.scheduler run.adversary run.batchCount).run h = (S.world.experiment run.scheduler run.adversary run.batchCount).run h := by
  have steps (A : Adversary I) : ∀ q seen n view σ s, A.Bounded q 0 seen → k.Holds back σ s → ((putBack S M back).world.steps run.scheduler A n view σ).run h = (S.world.steps run.scheduler A n view s).run h := by
    induction A with
    | «stop» => exact fun _ _ _ _ _ _ _ _ => rfl
    | query i k ih => exact fun _ _ _ _ _ _ b e => ih _ _ _ _ _ _ _ (b.2 _) e
    | sample b k ih => exact fun _ _ _ _ _ _ b e => congrArg (PMF.bind _) (funext fun d => ih d _ _ _ _ _ _ (b d) e)
    | askPart _ _ _ => exact fun _ _ _ _ _ _ b => absurd b.1 (lt_irrefl _)
    | nextBatch next ih =>
      rintro q seen (_ | n) view σ s b e; · rfl
      simp only [World.steps]; cases run.scheduler view; · rfl
      rename_i x
      refine ((through_run_bind ..).trans ((congrArg (PMF.bind · _) (through_run_bind ..)).trans (PMF.bind_bind ..))).trans (.trans ((k.turn back e _ _).run h fun a c ⟨u, v, w⟩ => ?_)
        ((through_run_bind ..).trans ((congrArg (PMF.bind · _) (through_run_bind ..)).trans ((PMF.bind_bind ..).trans (congrArg (PMF.bind · _) ((through_run_bind ..).trans (PMF.bind_pure _)).symm)))).symm)
      obtain ⟨_, _, _⟩ := a; obtain ⟨_, _, _⟩ := c; cases u; cases v
      simp only [pure, RandomizedOracleAlgorithm.run, PMF.pure_bind]
      exact ih _ _ _ _ _ _ _ (b _) w
  refine ((through_run_bind ..).trans ((congrArg (PMF.bind · _) (through_run_bind ..)).trans (PMF.bind_bind ..))).trans (.trans (congrArg _ (funext fun x => (PMF.pure_bind ..).trans ?_)) (through_run_bind ..).symm)
  exact steps _ _ _ _ _ _ _ (run.bounded ..) ⟨k.alike _, nofun⟩
theorem asks {a b c} (y : S.AsksAtMost a b c) : (putBack S M back).AsksAtMost a b 0 := by
  obtain ⟨R, x, y, z⟩ := y
  refine ⟨fun σ => ∃ s, k.Holds back σ s ∧ R s, Rolled.few x, Rolled.all _ y fun _ r => ⟨_, ⟨k.alike _, nofun⟩, r⟩, fun σ ⟨s, e, r⟩ => ⟨fun m q => ?_, fun _ _ => ⟨trivial, s, e, r⟩⟩⟩
  have t := k.turn back e m q; have w := (z s r).1 m q
  refine ⟨t.few (Rolled.few w.1), ?_⟩
  have := t.always (P := fun b => R b.2.2) (Rolled.all _ w.2 fun _ => id)
  generalize (putBack S M back).batch σ m q = p at this
  induction p with
  | done => exact let ⟨_, a, b⟩ := this; ⟨_, a.2.2, b⟩
  | query _ _ ih => exact fun d => ih d (this d)
  | sample _ _ ih => exact fun d => ih d (this d)
/-- **What holds without bit checks holds after returns.** -/
theorem holds {limits : Limits I.Mode} {P} (y : HoldsInEveryRun S limits P) : HoldsInEveryRun (putBack S M back) { limits with parts := 0 } P :=
  fun run h view seen => y ⟨_, _, _, run.fits, fun c p => Final.Proof.noParts (run.bounded c p), run.few⟩ h view (k.same back h run ▸ seen)
theorem hides {limits : Limits I.Mode} {A B} {X : ServiceSimulator I A B} {leak e} (y : ZeroKnowledgeBy X S leak limits e) : ZeroKnowledgeBy X (putBack S M back) leak { limits with parts := 0 } e := fun run => by
  have := y ⟨run.scheduler, run.adversary, run.batchCount, run.fits, fun c p => Final.Proof.noParts (run.bounded c p), run.few⟩
  rwa [show Prob (S.world.experiment _ _ _) = _ from funext fun _ => MeasureTheory.lintegral_congr fun h => congrArg (eventProbability · _) (k.same back h run).symm] at this
omit k back
def after {X : Type} (first : RA X) {s : X → Service I} {M : ∀ x, Marks (s x)} (k : ∀ x, (M x).Safe) : (after first M).Safe where
  Alike a b := ∃ x u v, a = ⟨x, u⟩ ∧ b = ⟨x, v⟩ ∧ (k x).Alike u v
  Later a b := ∃ x u v, a = ⟨x, u⟩ ∧ b = ⟨x, v⟩ ∧ (k x).Later u v
  alike s := ⟨_, _, _, rfl, rfl, (k _).alike _⟩
  later s := ⟨_, _, _, rfl, rfl, (k _).later _⟩
  step := by
    rintro _ _ u m r ⟨x, a, b, rfl, rfl, e⟩ y
    obtain ⟨w, rfl, y'⟩ : ∃ w, u = ⟨x, w⟩ ∧ (w = a ∨ ∃ old, (k x).Later old a ∧ (M x).mend (some (m, r)) old a = some w) := by
      obtain rfl | ⟨_, ⟨_, o, _, rfl, ⟨⟩, l⟩, y⟩ := y; · exact ⟨_, rfl, .inl rfl⟩
      obtain ⟨w, g, rfl⟩ := Option.map_eq_some_iff.1 ((dif_pos rfl).symm.trans y); exact ⟨w, rfl, .inr ⟨o, l, g⟩⟩
    exact ((k x).step e y').bind fun _ _ ⟨p, q, c, d, f⟩ => .done ⟨p, q, ⟨_, _, _, rfl, rfl, c⟩, ⟨_, _, _, rfl, rfl, d⟩, by rintro _ ⟨_, _, _, rfl, ⟨⟩, l⟩; exact ⟨_, _, _, rfl, rfl, f _ l⟩⟩
  idle := by
    rintro _ _ _ u ⟨x, a, b, rfl, rfl, e⟩ ⟨_, o, _, rfl, ⟨⟩, l⟩ y
    obtain ⟨w, g, rfl⟩ := Option.map_eq_some_iff.1 ((dif_pos rfl).symm.trans y); have z := (k x).idle e l g
    exact ⟨⟨_, _, _, rfl, rfl, z.1⟩, by rintro _ ⟨_, _, _, rfl, ⟨⟩, l⟩; exact ⟨_, _, _, rfl, rfl, z.2 _ l⟩⟩
def grading (k : M.Safe) {Label : Type} (labels : Labels I.Mode Label) : (M.grading labels).Safe := ⟨k.Alike, k.Later, k.alike, k.later, k.step, k.idle⟩
def routed (k : M.Safe) (route) : (M.routed route).Safe := ⟨k.Alike, k.Later, k.alike, k.later, fun e y => (k.step e y).bind fun _ _ ⟨p, q, c⟩ => .done ⟨congrArg (Prod.mk _) p, q, c⟩, k.idle⟩
def together {n : ℕ} {N : Fin n → Type} {D : Type} (draw : RA D) {s : ∀ i, Service (I.moded (N i))} (a) {M : ∀ i, Marks (s i)} (k : ∀ i, (M i).Safe) : (together draw a M).Safe where
  Alike σ τ := ∀ i, (k i).Alike (σ.1 i) (τ.1 i)
  Later σ τ := ∀ i, (k i).Later (σ.1 i) (τ.1 i)
  alike _ _ := (k _).alike _
  later _ _ := (k _).later _
  step := by
    rintro now τ u ⟨i, m⟩ r e y
    have all : (u.1 i = now.1 i ∨ ∃ old, (k i).Later old (now.1 i) ∧ (M i).mend (some (m, r)) old (now.1 i) = some (u.1 i)) ∧ ∀ j ≠ i, (k j).Alike (u.1 j) (τ.1 j) ∧ ∀ t, (k j).Later t (now.1 j) → (k j).Later t (u.1 j) := by
      obtain rfl | ⟨o, l, y⟩ := y; · exact ⟨.inl rfl, fun j _ => ⟨e j, fun _ => id⟩⟩
      obtain ⟨h, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 y
      exact ⟨.inr ⟨_, l i, Eq.trans (by simp) (Option.some_get (h i)).symm⟩,
        fun j ne => (k j).idle (e j) (l j) (Eq.trans (by simp [ne.symm]) (Option.some_get (h j)).symm)⟩
    refine ((k i).step (e i) all.1).bind fun _ _ ⟨p, q, c, d, f⟩ => .done ⟨p, q, fun j => ?_, fun j => ?_, fun t l j => ?_⟩ <;> obtain rfl | ne := eq_or_ne j i <;> dsimp only <;> first | rw [Function.update_self, Function.update_self] | rw [Function.update_of_ne ne, Function.update_of_ne ne] | rw [Function.update_self] | rw [Function.update_of_ne ne]
    exacts [c, (all.2 j ne).1, d, (k j).later _, f _ (l _), (all.2 j ne).2 _ (l j)]
  idle e l y := by
    obtain ⟨h, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 y
    have z j := (k j).idle (e j) (l j) (Option.some_get (h j)).symm
    exact ⟨fun j => (z j).1, fun t n j => (z j).2 _ (n j)⟩
variable {T : ServiceTypes} {G X V Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G V}
omit S M in
theorem batch (h : Honest protocol X Tape Report) (x z a b m r) : Lock (fun p q => p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2.1 = z ∧ q.2.2.1 = z) ((h.service x).batch (z, a) m r) ((h.service x).batch (z, b) m r) :=
  .same _ fun _ => .same _ fun _ => .done ⟨rfl, rfl, rfl, rfl⟩
omit S M in
theorem linking (h : Honest protocol X Tape Report) (later : LinkStrategies protocol X Tape) (x c z a b m r) :
    Lock (fun p q => p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ (p.2.2.1 = c ∧ q.2.2.1 = c) ∧ p.2.2.2.1 = z ∧ q.2.2.2.1 = z) ((h.linkingService later x).batch (c, z, a) m r) ((h.linkingService later x).batch (c, z, b) m r) := by
  obtain _ | ⟨n, f⟩ := c
  exacts [(batch h x z a b m r).bind fun _ _ ⟨p, q, u⟩ => .done ⟨p, q, ⟨rfl, rfl⟩, u⟩, (batch (h.afterLink later n f) x z a b m r).bind fun _ _ ⟨p, q, u⟩ => .done ⟨p, q, ⟨rfl, rfl⟩, u⟩]
omit S M in
theorem link (h : Honest protocol X Tape Report) (later : LinkStrategies protocol X Tape) (x c c' z a b n) :
    Lock (fun p q => p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2.1 = z ∧ q.2.2.1 = z) ((h.linkingService later x).link (c, z, a) n) ((h.linkingService later x).link (c', z, b) n) :=
  Lock.bind (R := fun p q => p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2.1 = z ∧ q.2.2.1 = z) (.same _ fun _ => .same _ fun _ => .done ⟨rfl, rfl, rfl, rfl⟩) fun _ _ ⟨p, q, u⟩ => .done ⟨p, congrArg some q, u⟩
def within (honest : Honest protocol X Tape Report) (later : LinkStrategies protocol X Tape) (x : X) (budget : LinkBudget) : (within (honest.linkingService later x) budget).Safe where
  Alike a b := a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1
  Later a b := a.2.2.1 = b.2.2.1 ∧ a.1.count .link ≤ b.1.count .link ∧ (a.1.count .link = b.1.count .link → a.2.1 = b.2.1)
  alike _ := ⟨rfl, rfl, rfl⟩
  later _ := ⟨rfl, le_rfl, fun _ => rfl⟩
  step := by
    rintro ⟨t, c, z, a⟩ ⟨_, _, _, b⟩ ⟨t', c', z', a'⟩ m r ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ y
    obtain ⟨rfl, rfl, y'⟩ : t' = t ∧ z' = z ∧ (c' = c ∨ m = none ∧ budget.Allows t (none : Option T.Mode)) := by
      obtain ⟨⟨⟩⟩ | ⟨⟨_, _, _, _⟩, l, y⟩ := y; · exact ⟨rfl, rfl, .inl rfl⟩
      obtain ⟨g, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 y
      exact ⟨rfl, l.1, g.imp l.2.2 fun ⟨⟨_, y⟩, ok⟩ => ⟨(Prod.mk.inj (Option.some.inj y)).1, ok⟩⟩
    simp only [LinkingService.within]
    split
    · cases m
      · refine (link honest later x c' c z' a' b _).bind fun _ _ ⟨p, q, u, v⟩ => .done ⟨congrArg (fun y => some (Sum.inr y)) p, rfl, ⟨rfl, q, u.trans v.symm⟩, ⟨u.symm, by simp, by simp⟩, fun w l => ⟨l.1.trans u.symm, ?_, ?_⟩⟩
        all_goals have := l.2.1; simp only [List.count_append, List.count_singleton_self] at *; omega
      obtain rfl := y'.resolve_right fun k => nomatch k.1
      exact (linking honest later x c' z' a' b _ r).bind fun _ _ ⟨p, q, ⟨e, f⟩, u, v⟩ => .done ⟨congrArg (fun y => some (Sum.inl y)) p, congrArg (fun g i => some (g i)) q, ⟨rfl, e.trans f.symm, u.trans v.symm⟩, ⟨u.symm, by simp, fun _ => e.symm⟩,
        fun w l => ⟨l.1.trans u.symm, by simpa using l.2.1, fun n => (l.2.2 (by simpa using n)).trans e.symm⟩⟩
    obtain rfl := y'.resolve_right fun ⟨e, ok⟩ => ‹¬_› (e ▸ ok)
    exact .done ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, by simp, fun _ => rfl⟩, fun w l => ⟨l.1, by simpa using l.2.1, fun n => l.2.2 (by simpa using n)⟩⟩
  idle := by
    rintro now s old u e l y
    obtain ⟨g, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 y
    have c := l.2.2 (g.resolve_right fun k => nomatch k.1)
    exact ⟨⟨e.1, c.trans e.2.1, l.1.trans e.2.2⟩, fun t n => ⟨n.1.trans l.1.symm, n.2.1, fun k => (n.2.2 k).trans c.symm⟩⟩
end Safe
end Marks
end KL
