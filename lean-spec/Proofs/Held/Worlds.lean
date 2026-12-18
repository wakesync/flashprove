-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.HeldProofs
import Proofs.Held.Trees
import Proofs.Keys.Worlds
import Proofs.Wrapper.Congruence

/-! A world that acts at releases alone is a function of the plain one. After KL/AgainHeld. -/

noncomputable section
namespace Proofs.Held
open Statements
open scoped ENNReal Classical
variable {I : Interface} {A B α β : Type}
/-- The number of a turn among those that left. -/
def leftAt (turns : List Bool) (turn : ℕ) : Option ℕ := if turns[turn]? = some true then some ((turns.take turn).count true) else none
/-- **The simulator** acts at releases alone. -/
def waiting (most : ℕ) (simulator : ServiceSimulator I A B) : ServiceSimulator I.withOrders (Option A) (Option B) where
  State := List Bool × simulator.State
  start _ := (simulator.start most).map fun x => (x.1, x.2.1, [], x.2.2)
  query s input := (simulator.query s.2 input).map fun x => (x.1, s.1, x.2)
  batch s order requests told := match order, told with
    | .release mode _, some told => if s.1.count true < most then (simulator.batch s.2 mode requests told).map fun x => (.inl x.1, fun j => some (x.2.1 j), s.1 ++ [true], x.2.2) else PMF.pure (.inr false, fun _ => none, s.1 ++ [false], s.2)
    | _, _ => PMF.pure (.inr true, fun _ => none, s.1 ++ [false], s.2)
  ask s turn a told := match leftAt s.1 turn, told with
    | some i, some told => (simulator.ask s.2 i a told).map fun x => (x.1, s.1, x.2)
    | _, _ => PMF.pure (none, s)
/-- A batch's leak is told when it leaves. -/
def leakAtRelease {Mode} (leak : Batch Mode → PMF (A × B)) : Batch (Order Mode) → PMF (Option A × Option B)
  | ⟨.release mode _, members⟩ => (leak ⟨mode, members⟩).map (Prod.map some some)
  | _ => PMF.pure (none, none)
/-- Any number of turns; what leaves has to be admitted. -/
def heldLimits {Mode} (limits : Limits Mode) (turns : ℕ) : Limits (Order Mode) :=
  { limits with admits order requests := match order with | .release mode _ => limits.admits mode requests | _ => True, batches := turns }
/-- What left, and the bit checks of it. -/
def released (view : ServiceView I.withOrders) : ServiceView I := let turns := view.batches.map (·.2.1.isLeft)
  { view with
    batches := view.batches.filterMap fun | (.release mode _, .inl file, packages) => some (mode, file, packages.filterMap fun own => own.2.map (own.1, ·)) | _ => none
    asks := view.asks.filterMap fun x => (leftAt turns x.1).map (·, x.2) }
/-- Every trial gives the held files again, and every release up to the last leaves. -/
def AllAgree (most : ℕ) (view : ServiceView I.withOrders) : Prop := ∀ (turn : ℕ) (shown : Shown I.withOrders), view.batches[turn]? = some shown → match shown.1 with
  | .release _ _ => shown.2.1.isLeft = decide (((view.batches.take turn).map (·.2.1.isLeft)).count true < most)
  | _ => shown.2.1 = .inr true

theorem on {x : PMF α} {f g : α → PMF β} (e : ∀ a ∈ x.support, f a = g a) : x.bind f = x.bind g := PMF.ext fun b => by
  simp only [PMF.bind_apply]; refine tsum_congr fun a => ?_
  by_cases m : a ∈ x.support; exacts [by rw [e a m], by simp [(PMF.apply_eq_zero_iff ..).2 m]]
/-! ## A world that acts at releases alone -/

def lifted (order : Order I.Mode) (y : Shown I) : Shown I.withOrders := (order, .inl y.2.1, y.2.2.map (Prod.map id some))
def silent (bit : Bool) (b : Batch (Order I.Mode)) : Shown I.withOrders := (b.mode, .inr bit, b.corrupted.map (·, none))
def passed (most : ℕ) (turns : List Bool) : Order I.Mode → I.Mode ⊕ Bool
  | .release mode _ => if turns.count true < most then .inl mode else .inr false
  | _ => .inr true
def upon (most : ℕ) (U : World PMF I) : World PMF I.withOrders where
  State := List Bool × U.State
  start := U.start.map fun x => (x.1, x.2.1, [], x.2.2)
  draw := U.draw
  query s x := (U.query s.2 x).map fun y => (y.1, s.1, y.2)
  batch s b := (passed most s.1 b.mode).elim (fun m => (U.batch s.2 ⟨m, b.members⟩).map fun y => (lifted b.mode y.1, s.1 ++ [true], y.2)) fun bit => PMF.pure (silent bit b, s.1 ++ [false], s.2)
  ask s t a := (leftAt s.1 t).elim (PMF.pure (none, s)) fun i => (U.ask s.2 i a).map fun y => (y.1, s.1, y.2)
section
variable (most : ℕ) (sched : ServiceView I.withOrders → Option (Batch (Order I.Mode)))
def build : Adversary I.withOrders → ℕ → ServiceView I.withOrders → List Bool → Tree I (ServiceView I.withOrders)
  | .stop, _, v, _ | .nextBatch _, 0, v, _ => .stop v
  | .query x next, n, v, b => .query x fun d => build (next d) n { v with trace := v.trace ++ [(x, d)] } b
  | .sample c next, n, v, b => .sample c fun d => build (next d) n { v with randomSamples := v.randomSamples ++ [d.val] } b
  | .nextBatch next, n + 1, v, b => (sched v).elim (.stop v) fun x => let rest shown left := build (next shown) n { v with batches := v.batches ++ [shown] } (b ++ [left])
    (passed most b x.mode).elim (fun m => .nextBatch v ⟨m, x.members⟩ fun y => rest (lifted x.mode y) true) fun bit => rest (silent bit x) false
  | .ask t a next, n, v, b => let rest p := build (next p) n { v with asks := v.asks ++ [(t, a, p)] } b
    (leftAt b t).elim (rest none) fun i => .bitCheck i a rest
end
theorem leftAt_lt {b t i} (e : leftAt b t = some i) : i < b.count true := by
  obtain ⟨m, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 m
  conv_rhs => rw [← List.take_append_drop t b, List.drop_eq_getElem_cons lt, e]
  simp
theorem leftAt_more {b : List Bool} {t} (lt : t < b.length) (x) : leftAt (b ++ [x]) t = leftAt b t := by rw [leftAt, leftAt, List.getElem?_append_left lt, List.take_append_of_le_length lt.le]
theorem passed_left {most b} {o : Order I.Mode} {m} (e : passed most b o = .inl m) : b.count true < most ∧ ∃ i, o = .release m i := by
  cases o <;> simp only [passed] at e <;> [split at e; skip; skip; skip; skip] <;> cases e; exact ⟨‹_›, _, rfl⟩
variable {limits : Limits I.Mode} {turns : ℕ} (run : Run I.withOrders (heldLimits limits turns))
theorem built (adv : Adversary I.withOrders) : ∀ n v b q p s, adv.Bounded q p s → let t := build limits.batches run.scheduler adv n v b; t.erase.Bounded q p (b.count true) ∧ t.Batches fun x => limits.admits x.mode (x.members.map (·.1)) := by
  induction adv with
  | «stop» => exact fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩
  | query x k ih => exact fun n v b q p s h => ⟨⟨h.1, fun d => (ih d _ _ _ _ _ _ (h.2 d)).1⟩, fun d => (ih d _ _ _ _ _ _ (h.2 d)).2⟩
  | sample x k ih => exact fun n v b q p s h => ⟨fun d => (ih d _ _ _ _ _ _ (h d)).1, fun d => (ih d _ _ _ _ _ _ (h d)).2⟩
  | nextBatch k ih =>
    rintro (_ | n) v b q p s h; · exact ⟨trivial, trivial⟩
    rw [build]; cases e : run.scheduler v; · exact ⟨trivial, trivial⟩
    rename_i x; have fit := run.fits v x e
    dsimp only [Option.elim]; cases u : passed limits.batches b x.mode
    · obtain ⟨-, i, w⟩ := passed_left u
      exact ⟨fun d => by simpa using (ih _ n _ (b ++ [true]) _ _ _ (h _)).1, by rw [w] at fit; exact fit, fun d => (ih _ _ _ _ _ _ _ (h _)).2⟩
    · simpa using ih _ n _ (b ++ [false]) _ _ _ (h _)
  | ask i a k ih =>
    intro n v b q p s h
    rw [build]; cases e : leftAt b i
    exacts [(ih none n _ b _ _ _ (h.2.2 _)).imp_left (Wrapper.bounded_mono _ le_rfl (Nat.sub_le p 1)), ⟨⟨h.1, leftAt_lt e, fun d => (ih _ _ _ _ _ _ _ (h.2.2 _)).1⟩, fun d => (ih _ _ _ _ _ _ _ (h.2.2 _)).2⟩]
def root (c : Commitment) (p : I.Published) := build limits.batches run.scheduler (run.adversary c p) run.batchCount { commitment := c, published := p } []
def below : Run I limits := ⟨scheduler (root run), fun c p => (root run c p).erase, limits.batches,
  fun _ x m => Tree.replay_batch (P := fun x => limits.admits x.mode (x.members.map (·.1))) _ (built run _ _ _ _ _ _ _ (run.bounded ..)).2 _ _ _ _ x m, fun c p => (built run _ _ _ _ _ _ _ (run.bounded c p)).1, le_rfl⟩
theorem experiment {U : World PMF I} (named : ∀ s b, ∀ y ∈ (U.batch s b).support, y.1.1 = b.mode) : ((upon limits.batches U).experiment run.scheduler run.adversary run.batchCount).map (fun z => (z, released z, AllAgree limits.batches z)) =
    (U.experiment (below run).scheduler (below run).adversary limits.batches).map fun u => (back (root run) u, u, True) := by
  let T := limits.batches
  have steps (adv : Adversary I.withOrders) : ∀ n z b w q p, adv.Bounded q p b.length → b = z.batches.map (·.2.1.isLeft) → (∀ x ∈ z.asks, x.1 < b.length) → AllAgree T z → InStep (root run) (released z) (build T run.scheduler adv n z b) →
      ((upon T U).steps run.scheduler adv n z (b, w)).map (fun z => (z, released z, AllAgree T z)) = (U.steps (scheduler (root run)) (build T run.scheduler adv n z b).erase (T - b.count true) (released z) w).map fun u => (back (root run) u, u, True) := by
    have ends {z} (k : AllAgree T z) (s : InStep (root run) (released z) (.stop z)) : (PMF.pure z).map (fun z => (z, released z, AllAgree T z)) = (PMF.pure (released z)).map fun u => (back (root run) u, u, True) := by
      rw [PMF.pure_map, PMF.pure_map, back, s, eq_true k]; rfl
    induction adv with
    | «stop» => exact fun _ _ _ _ _ _ _ _ _ => ends
    | query x k ih => exact fun n z b w q p h e l t s => (PMF.map_bind ..).trans ((PMF.bind_map ..).trans (.trans (congrArg _ (funext fun y => ih y.1 _ _ _ _ _ _ (h.2 _) e l t (s.query _))) (PMF.map_bind ..).symm))
    | sample c k ih => exact fun n z b w q p h e l t s => (PMF.map_bind ..).trans (.trans (congrArg _ (funext fun d => ih d _ _ _ _ _ _ (h d) e l t (s.sample d))) (PMF.map_bind ..).symm)
    | nextBatch k ih =>
      rintro (_ | n) z b w q p h e l t s; · exact ends t s
      rw [build] at s ⊢; rw [World.steps]; revert s; rcases run.scheduler z with _ | x; · exact ends t
      have next (y : Shown I.withOrders) (w) (ok : match y.1 with | .release _ _ => y.2.1.isLeft = decide (b.count true < T) | _ => y.2.1 = .inr true) := ih y n { z with batches := z.batches ++ [y] } (b ++ [y.2.1.isLeft]) w q p (by simpa using h y) (by simp [e])
        (fun x m => (l x m).trans (by simp)) fun i y' m => by
          have long : b.length = z.batches.length := by simp [e]
          rcases lt_or_ge i z.batches.length with lt | le
          · dsimp only at m ⊢; rw [List.getElem?_append_left lt] at m; rw [List.take_append_of_le_length lt.le]; exact t i y' m
          obtain ⟨u, rfl⟩ := List.getElem?_eq_some_iff.1 m
          obtain rfl : i = z.batches.length := by simp at u; omega
          simpa only [List.getElem_concat_length, List.take_left', ← e] using ok
      have parts (y : Shown I.withOrders) : (released { z with batches := z.batches ++ [y] }).asks = (released z).asks := List.filterMap_congr fun x m => by
        rw [List.map_append, ← e]; exact congrArg _ (leftAt_more (l x m) _)
      dsimp only [Option.elim, upon]; cases u : passed T b x.mode <;> intro s
      · obtain ⟨lt, i, o⟩ := passed_left u
        rw [show T - b.count true = T - (b ++ [true]).count true + 1 by simp; omega]
        simp only [Sum.elim_inl, Tree.erase, World.steps, show scheduler (root run) (released z) = some _ from congrArg Prod.snd (s [] [] [] [])]
        refine (PMF.map_bind ..).trans ((PMF.bind_map ..).trans (.trans (on fun y m => ?_) (PMF.map_bind ..).symm))
        have r : released { z with batches := z.batches ++ [lifted x.mode y.1] } = { released z with batches := (released z).batches ++ [y.1] } := by
          have := parts (lifted x.mode y.1); obtain ⟨⟨_, f, g⟩, _⟩ := y; cases named _ _ _ m
          simp only [released] at this ⊢; rw [this]; simp [lifted, o, List.filterMap_map]
        exact r ▸ next (lifted x.mode y.1) y.2 (by simp [lifted, o, lt]) (r.symm ▸ s.batch _)
      rename_i bit
      have r : released { z with batches := z.batches ++ [silent bit x] } = released z := by
        have := parts (silent bit x); simp only [released] at this ⊢; rw [this]; simp [silent]
      have := next (silent bit x) w (by revert u; cases o : x.mode <;> simp only [silent, o, passed] <;> [split; skip; skip; skip; skip] <;> rintro ⟨⟩ <;> simp [*, -e]) (r.symm ▸ s)
      rw [r, show (b ++ [(silent bit x).2.1.isLeft]).count true = b.count true by simp [silent]] at this
      exact (congrArg (PMF.map _) (PMF.pure_bind ..)).trans this
    | ask i a k ih =>
      intro n z b w q p h e l t s
      have next d w := ih d n { z with asks := z.asks ++ [(i, a, d)] } b w _ _ (h.2.2 d) e (List.forall_mem_append.2 ⟨l, List.forall_mem_singleton.2 h.2.1⟩) t
      rw [World.steps]; rw [build] at s ⊢; dsimp only [upon] at s ⊢; revert s; rcases u : leftAt b i with _ | j <;> intro s
      · have r : released { z with asks := z.asks ++ [(i, a, none)] } = released z := by simp [released, ← e, u]
        exact (congrArg (PMF.map _) (PMF.pure_bind ..)).trans (r ▸ next none w (r.symm ▸ s))
      refine (PMF.map_bind ..).trans ((PMF.bind_map ..).trans (.trans (congrArg _ (funext fun y => ?_)) (PMF.map_bind ..).symm))
      have r : released { z with asks := z.asks ++ [(i, a, y.1)] } = { released z with asks := (released z).asks ++ [(j, a, y.1)] } := by simp [released, ← e, u]
      exact r ▸ next y.1 y.2 (r.symm ▸ s.part _)
  exact (PMF.map_bind ..).trans ((PMF.bind_map ..).trans (.trans (congrArg _ (funext fun x => steps _ _ _ [] _ _ _ (run.bounded ..) rfl nofun nofun fun _ _ _ _ => rfl)) (PMF.map_bind ..).symm))

/-! ## Draws that are made ahead -/

/-- From a law of states on one side and a state on the other, a step gives the same and leads to such a pair. -/
def Step {σ τ γ : Type} (R : PMF σ → τ → Prop) (f : PMF (γ × σ)) (g : PMF (γ × τ)) : Prop := ∀ (δ : Type) (F : γ × σ → PMF δ) G, (∀ d μ s, R μ s → μ.bind (fun x => F (d, x)) = G (d, s)) → f.bind F = g.bind G
theorem mixed {J : Interface} {V V' : World PMF J} {R : PMF V.State → V'.State → Prop} (draw : V.draw = V'.draw) (k : ∀ μ s, R μ s → (∀ x, Step R (μ.bind (V.query · x)) (V'.query s x)) ∧ (∀ b, Step R (μ.bind (V.batch · b)) (V'.batch s b)) ∧
    ∀ t a, Step R (μ.bind (V.ask · t a)) (V'.ask s t a)) (sched) : ∀ (D : Adversary J) n v μ s, R μ s → μ.bind (V.steps sched D n v) = V'.steps sched D n v s
  | .stop, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _ => PMF.bind_const ..
  | .sample _ next, _, _, _, _, r => (PMF.bind_comm ..).trans (by rw [draw]; exact congrArg _ (funext fun d => mixed draw k sched (next d) _ _ _ _ r))
  | .query x next, _, _, _, _, r => (PMF.bind_bind ..).symm.trans ((k _ _ r).1 x _ _ _ fun d μ s r => by dsimp only; exact mixed draw k sched (next d) _ _ μ s r)
  | .ask t a next, _, _, _, _, r => (PMF.bind_bind ..).symm.trans ((k _ _ r).2.2 t a _ _ _ fun d μ s r => by dsimp only; exact mixed draw k sched (next d) _ _ μ s r)
  | .nextBatch next, n + 1, v, μ, s, r => by
    show μ.bind (fun x => V.steps sched (.nextBatch next) (n + 1) v x) = _
    simp only [World.steps]; cases sched v; · exact PMF.bind_const ..
    exact (PMF.bind_bind ..).symm.trans ((k _ _ r).2.1 _ _ _ _ fun d μ s r => by dsimp only; exact mixed draw k sched (next d) _ _ μ s r)
theorem quietly {M γ : Type} (b : Batch M) : ((b.members.zipIdx.filter (·.1.2)).map fun m => (m.1.1, (none : Option γ))) = b.corrupted.map (·, none) := by
  rw [Batch.corrupted]; conv_rhs => rw [← List.zipIdx_map_fst 0 b.members, List.filter_map, List.map_map, List.map_map]
  rfl
theorem ideal (X : ServiceSimulator I A B) (leak most count sched D n) : ((waiting most X).world (leakAtRelease leak) count).experiment sched D n = (upon most (X.world leak most)).experiment sched D n := by
  refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (.trans (congrArg _ (funext fun x => .trans (by erw [PMF.pure_bind]; rfl) (mixed (V := (waiting most X).world (leakAtRelease leak) count) (V' := upon most (X.world leak most))
    (R := fun μ s => ∃ l, μ = PMF.pure ((s.1, s.2.1), l) ∧ l.length = s.1.length ∧ s.2.2.length = s.1.count true ∧ ∀ t, ∀ i ∈ leftAt s.1 t, l[t]? = s.2.2[i]?.map some) rfl ?_ sched (D x.1 x.2.1) n { commitment := x.1, published := x.2.1 } _ ([], x.2.2, []) ⟨[], rfl, rfl, rfl, nofun⟩)))
    (Eq.symm (by exact (PMF.bind_map ..).trans (PMF.bind_map ..)))))
  rintro _ ⟨b, s, k⟩ ⟨l, rfl, u, v, w⟩
  dsimp only at u v w
  simp only [PMF.pure_bind, upon, ServiceSimulator.world, waiting, PMF.map_comp]
  have more (p : Bool) (a) (c) (e : p = true → c = some a) t : ∀ i ∈ leftAt (b ++ [p]) t, (l ++ [c])[t]? = (if p then k ++ [a] else k)[i]?.map some := fun i m => by
    rcases lt_or_ge t b.length with lt | le
    · rw [leftAt_more lt] at m; rw [List.getElem?_append_left (u ▸ lt), w t i m]; split; exacts [by rw [List.getElem?_append_left (v ▸ leftAt_lt m)], rfl]
    obtain ⟨z, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 m; obtain ⟨y, z⟩ := List.getElem?_eq_some_iff.1 z
    obtain rfl : t = b.length := by simp at y; omega
    obtain rfl : p = true := by simpa using z
    rw [List.take_left' rfl, ← v, ← u, e rfl]; simp
  refine ⟨fun x _ F G e => ?_, fun ⟨o, m⟩ _ F G e => ?_, fun t a _ F G e => ?_⟩ <;> replace e d s l r := (PMF.pure_bind ..).symm.trans (e d _ s ⟨l, rfl, r⟩)
  · exact (PMF.bind_map ..).trans (.trans (congrArg _ (funext fun y => e y.1 (b, y.2, k) l ⟨u, v, w⟩)) (PMF.bind_map ..).symm)
  · have idx : ((Batch.corrupted ⟨o, m⟩).zipIdx.map fun x => (x.1, (none : Option I.Package))) = (Batch.corrupted ⟨o, m⟩).map (·, none) := by
      conv_rhs => rw [← List.zipIdx_map_fst 0 (Batch.corrupted ⟨o, m⟩), List.map_map]
      rfl
    have still d c := e d (b ++ [false], s, k) (l ++ [c]) ⟨by simp [u], by simp [v], fun t i n => by obtain _ | ⟨a, _⟩ := k; exacts [absurd (leftAt_lt n) (by simp [← v]), more false a c nofun t i n]⟩
    cases o <;> simp only [passed, leakAtRelease, bind, pure, PMF.pure_bind, PMF.bind_map, PMF.bind_bind, Function.comp_def, Prod.map, Sum.elim_inr, idx]; rotate_left
    iterate 4 exact still ..
    split
    · simp only [Sum.elim_inl, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, lifted, List.map_map]
      exact congrArg _ (funext fun y => congrArg _ (funext fun z => e _ (b ++ [true], z.2.2, k ++ [y.2]) _ ⟨by simp [u], by simp [v], more true y.2 _ fun _ => rfl⟩))
    simp only [Sum.elim_inr, PMF.pure_bind, idx]
    exact (congrArg _ (funext fun _ => still ..)).trans (PMF.bind_const ..)
  cases n : leftAt b t
  · cases l[t]? <;> simp only [Option.elim, pure, PMF.pure_map, PMF.pure_bind] <;> exact e _ (b, s, k) l ⟨u, v, w⟩
  rw [w t _ n]
  simp only [Option.elim, Option.map, PMF.bind_map, List.getElem?_eq_getElem (v ▸ leftAt_lt n)]
  exact congrArg _ (funext fun y => e y.1 (b, y.2, k) l ⟨u, v, w⟩)
end Proofs.Held
