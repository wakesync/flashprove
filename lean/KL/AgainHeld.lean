-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainHeld.lean: work that doesn't leave. A service proves ahead, runs trials, loses proofs, and lets held ones out. After KL/RolledBack. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.RolledBack
noncomputable section
namespace KL.Withheld
open FlashProve.Posting VerifiableInference
open scoped ENNReal Classical
local notation "RA" => RandomizedOracleAlgorithm
variable {I : Interface} {A B W α β : Type}
/-- Draws, each with its bound. -/
abbrev Draws : Type := List (Σ bound : ℕ, Fin (bound + 1))
/-- The run, with all its draws. It takes the given ones as long as their bounds fit, and fresh ones after. -/
def replay : RA α → Draws → RA (α × Draws)
  | .done a, _ => .done (a, [])
  | .query x next, draws => .query x fun d => replay (next d) draws
  | .sample bound next, draws => let on d rest := (replay (next d) rest).bind fun y => .done (y.1, ⟨bound, d⟩ :: y.2)
    match draws with
    | ⟨bound', d⟩ :: rest => if e : bound' = bound then on (e ▸ d) rest else .sample bound (on · [])
    | [] => .sample bound (on · [])
/-- What a turn orders: a batch or a link leaves, as held under this number if it is; one is proved and held; a held one is run again on its draws; it is erased; or other work is done. -/
inductive Order (Mode W : Type) | release (mode : Mode) (held : ℕ) | prove (mode : Mode) | trial (held : ℕ) | lose (held : ℕ) | work (what : W)
/-- A turn at which nothing leaves shows one bit: no after a trial that gave other files, and for a release past the last. -/
abbrev holding (I : Interface) (W : Type) : Interface := { I with Mode := Order I.Mode W, BatchFile := I.BatchFile ⊕ Bool, Package := Option I.Package }
/-- The number of a turn among those that left. -/
def leftAt (turns : List Bool) (turn : ℕ) : Option ℕ := if turns[turn]? = some true then some ((turns.take turn).count true) else none
section
variable (service : Service I)
def filesOf (state : service.State) (mode : I.Mode) (requests : List ClientRequest) : RA (I.BatchFile × (ℕ → I.Package)) := (service.batch state mode requests).bind fun made => .done (made.1, made.2.1)
/-- A held proof: the state in which it was made, its batch, and its files with their draws. -/
structure Job where
  state : service.State
  mode : I.Mode
  requests : List ClientRequest
abbrev Proved : Type := Job service × (I.BatchFile × (ℕ → I.Package)) × Draws
/-- The service's state, the draws of its start, the held proofs, and which turns left. -/
abbrev Desk : Type := service.State × Draws × List (Proved service) × List Bool
/-- It was made for this batch, and the service would now run the same program for its files: no link came between, and the budget allows it. -/
def Job.Stands {service : Service I} (job : Job service) (state : service.State) (mode : I.Mode) (requests : List ClientRequest) : Prop := job.mode = mode ∧ job.requests = requests ∧ filesOf service job.state mode requests = filesOf service state mode requests
/-- **The service.** Only what leaves is booked. Work reads all that is kept, and its result is dropped. -/
def withheld (most : ℕ) (work : W → Desk service → List ClientRequest → RA Unit) : Service (holding I W) where
  State := Desk service
  start := (replay service.start []).bind fun y => .done (y.1.1, y.1.2.1, y.1.2.2, y.2, [], [])
  batch := fun (state, first, held, turns) order requests => let quiet (bit : Bool) held : RA ((I.BatchFile ⊕ Bool) × (ℕ → Option I.Package) × Desk service) := .done (.inr bit, fun _ => none, state, first, held, turns ++ [false])
    match order with
    | .release mode i => if turns.count true < most then
        match held[i]?.filter (·.1.Stands state mode requests) with
        | some y => (replay (service.batch state mode requests) y.2.2).bind fun made => .done (.inl y.2.1.1, fun j => some (y.2.1.2 j), made.1.2.2, first, held.eraseIdx i, turns ++ [true])
        | none => (service.batch state mode requests).bind fun made => .done (.inl made.1, fun j => some (made.2.1 j), made.2.2, first, held, turns ++ [true])
      else quiet false held
    | .prove mode => (replay (filesOf service state mode requests) []).bind fun y => quiet true (held ++ [(⟨state, mode, requests⟩, y)])
    | .trial i => held[i]?.elim (quiet true held) fun y => (replay (filesOf service y.1.state y.1.mode y.1.requests) y.2.2).bind fun z => quiet (z.1 = y.2.1) held
    | .lose i => quiet true (held.eraseIdx i)
    | .work what => (work what (state, first, held, turns) requests).bind fun _ => quiet true held
  part := fun (state, first, held, turns) turn ask => (leftAt turns turn).elim (.done (none, state, first, held, turns)) fun i => (service.part state i ask).bind fun made => .done (made.1, made.2, first, held, turns)
end
/-- **The simulator** acts at releases alone. -/
def waiting (W : Type) (most : ℕ) (simulator : ServiceSimulator I A B) : ServiceSimulator (holding I W) (Option A) (Option B) where
  State := List Bool × simulator.State
  start _ := (simulator.start most).map fun x => (x.1, x.2.1, [], x.2.2)
  query s input := (simulator.query s.2 input).map fun x => (x.1, s.1, x.2)
  batch s order requests told := match order, told with
    | .release mode _, some told => if s.1.count true < most then (simulator.batch s.2 mode requests told).map fun x => (.inl x.1, fun j => some (x.2.1 j), s.1 ++ [true], x.2.2) else PMF.pure (.inr false, fun _ => none, s.1 ++ [false], s.2)
    | _, _ => PMF.pure (.inr true, fun _ => none, s.1 ++ [false], s.2)
  part s turn ask told := match leftAt s.1 turn, told with
    | some i, some told => (simulator.part s.2 i ask told).map fun x => (x.1, s.1, x.2)
    | _, _ => PMF.pure (none, s)
/-- A batch's leak is told when it leaves. -/
def leakAtRelease {Mode} (leak : Batch Mode → PMF (A × B)) : Batch (Order Mode W) → PMF (Option A × Option B)
  | ⟨.release mode _, members⟩ => (leak ⟨mode, members⟩).map (Prod.map some some)
  | _ => PMF.pure (none, none)
/-- Any number of turns; what leaves has to be admitted. -/
def heldLimits {Mode} (W : Type) (limits : Limits Mode) (turns : ℕ) : Limits (Order Mode W) :=
  { limits with admits order requests := match order with | .release mode _ => limits.admits mode requests | _ => True, batches := turns }
/-- What left, and the bit checks of it. -/
def released (view : ServiceView (holding I W)) : ServiceView I := let turns := view.batches.map (·.2.1.isLeft)
  { view with
    batches := view.batches.filterMap fun | (.release mode _, .inl file, packages) => some (mode, file, packages.filterMap fun own => own.2.map (own.1, ·)) | _ => none
    parts := view.parts.filterMap fun x => (leftAt turns x.1).map (·, x.2) }
/-- Every trial gives the held files again, and every release up to the last leaves. -/
def AllAgree (most : ℕ) (view : ServiceView (holding I W)) : Prop := ∀ (turn : ℕ) (shown : Shown (holding I W)), view.batches[turn]? = some shown → match shown.1 with
  | .release _ _ => shown.2.1.isLeft = decide (((view.batches.take turn).map (·.2.1.isLeft)).count true < most)
  | _ => shown.2.1 = .inr true

/-! ## Proofs -/

theorem on {x : PMF α} {f g : α → PMF β} (e : ∀ a ∈ x.support, f a = g a) : x.bind f = x.bind g := PMF.ext fun b => by
  simp only [PMF.bind_apply]; refine tsum_congr fun a => ?_
  by_cases m : a ∈ x.support; exacts [by rw [e a m], by simp [(PMF.apply_eq_zero_iff ..).2 m]]
theorem run_map (h) (a : RA α) (f : α → β) : (a.bind fun x => .done (f x)).run h = (a.run h).map f := through_run_bind ..
theorem assoc {γ} (f : α → RA β) (g : β → RA γ) : ∀ a : RA α, (a.bind f).bind g = a.bind fun x => (f x).bind g
  | .done _ => rfl
  | .query _ k | .sample _ k => congrArg _ (funext fun d => assoc f g (k d))
theorem replay_map (f : α → β) : ∀ (a : RA α) d, replay (a.bind fun x => .done (f x)) d = (replay a d).bind fun y => .done (f y.1, y.2)
  | .done _, _ => rfl
  | .query _ k, d => congrArg _ (funext fun x => replay_map f (k x) d)
  | .sample b k, d => by
    have e x r : ((replay ((k x).bind fun x => .done (f x)) r).bind fun y => RandomizedOracleAlgorithm.done (y.1, ⟨b, x⟩ :: y.2)) = ((replay (k x) r).bind fun y => .done (y.1, ⟨b, x⟩ :: y.2)).bind fun y : α × Draws => .done (f y.1, y.2) := by
      rw [replay_map, assoc, assoc]; rfl
    obtain _ | ⟨⟨c, x⟩, r⟩ := d <;> simp only [RandomizedOracleAlgorithm.bind, replay, e]
    split <;> rfl
variable {h : Hash}
theorem replay_law : ∀ a : RA α, ((replay a []).run h).map (·.1) = a.run h
  | .done _ => PMF.pure_map ..
  | .query _ k => replay_law (k _)
  | .sample _ k => (PMF.map_bind ..).trans (congrArg _ (funext fun d => by rw [run_map, PMF.map_comp]; exact replay_law (k d)))
/-- The same draws give the same run. -/
theorem replay_again : ∀ (a : RA α), ∀ y ∈ ((replay a []).run h).support, (replay a y.2).run h = PMF.pure y
  | .done _, _, m => by cases (PMF.mem_support_pure_iff ..).1 m; rfl
  | .query _ k, y, m => replay_again (k _) y m
  | .sample _ k, y, m => by
    obtain ⟨d, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    rw [run_map] at m; obtain ⟨z, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    simp only [replay, dite_true]; rw [run_map, replay_again (k d) z u, PMF.pure_map]
theorem always_more {P Q : α → Prop} {u : RA α} (h : u.Always P) (k : ∀ a, P a → Q a) : u.Always Q := by
  induction u with
  | done => exact k _ h
  | query _ _ ih | sample _ _ ih => exact fun d => ih d (h d)
theorem replay_asks {Q} : ∀ (a : RA α) n d, a.QueryBound n → a.Always Q → (replay a d).QueryBound n ∧ (replay a d).Always (Q ·.1)
  | .done _, _, _, _, v => ⟨trivial, v⟩
  | .query _ _, 0, _, u, _ => u.elim
  | .query _ k, n + 1, d, u, v => ⟨fun x => (replay_asks (k x) n d (u x) (v x)).1, fun x => (replay_asks (k x) n d (u x) (v x)).2⟩
  | .sample b k, n, d, u, v => by
    have e x r := (replay_asks (k x) n r (u x) (v x)).imp (Rolled.few (f := fun y => (y.1, (⟨b, x⟩ :: y.2 : Draws)))) fun w => Rolled.all (f := fun y => (y.1, (⟨b, x⟩ :: y.2 : Draws))) (P := (Q ·.1)) _ w fun _ => id
    obtain _ | ⟨⟨c, x⟩, r⟩ := d <;> simp only [replay]; · exact ⟨fun x => (e x _).1, fun x => (e x _).2⟩
    split; exacts [e .., ⟨fun x => (e x _).1, fun x => (e x _).2⟩]

/-! ## A world that acts at releases alone -/

def lifted (order : Order I.Mode W) (y : Shown I) : Shown (holding I W) := (order, .inl y.2.1, y.2.2.map (Prod.map id some))
def silent (bit : Bool) (b : Batch (Order I.Mode W)) : Shown (holding I W) := (b.mode, .inr bit, b.corrupted.map (·, none))
def passed (most : ℕ) (turns : List Bool) : Order I.Mode W → I.Mode ⊕ Bool
  | .release mode _ => if turns.count true < most then .inl mode else .inr false
  | _ => .inr true
variable (W) in
def upon (most : ℕ) (U : World PMF I) : World PMF (holding I W) where
  State := List Bool × U.State
  start := U.start.map fun x => (x.1, x.2.1, [], x.2.2)
  draw := U.draw
  query s x := (U.query s.2 x).map fun y => (y.1, s.1, y.2)
  batch s b := (passed most s.1 b.mode).elim (fun m => (U.batch s.2 ⟨m, b.members⟩).map fun y => (lifted b.mode y.1, s.1 ++ [true], y.2)) fun bit => PMF.pure (silent bit b, s.1 ++ [false], s.2)
  part s t a := (leftAt s.1 t).elim (PMF.pure (none, s)) fun i => (U.part s.2 i a).map fun y => (y.1, s.1, y.2)
section
variable (most : ℕ) (sched : ServiceView (holding I W) → Option (Batch (Order I.Mode W)))
def build : Adversary (holding I W) → ℕ → ServiceView (holding I W) → List Bool → Tree I (ServiceView (holding I W))
  | .stop, _, v, _ | .nextBatch _, 0, v, _ => .stop v
  | .query x next, n, v, b => .query x fun d => build (next d) n { v with queryLog := v.queryLog ++ [(x, d)] } b
  | .sample c next, n, v, b => .sample c fun d => build (next d) n { v with randomSamples := v.randomSamples ++ [d.val] } b
  | .nextBatch next, n + 1, v, b => (sched v).elim (.stop v) fun x => let rest shown left := build (next shown) n { v with batches := v.batches ++ [shown] } (b ++ [left])
    (passed most b x.mode).elim (fun m => .nextBatch v ⟨m, x.members⟩ fun y => rest (lifted x.mode y) true) fun bit => rest (silent bit x) false
  | .askPart t a next, n, v, b => let rest p := build (next p) n { v with parts := v.parts ++ [(t, a, p)] } b
    (leftAt b t).elim (rest none) fun i => .askPart i a rest
end
theorem leftAt_lt {b t i} (e : leftAt b t = some i) : i < b.count true := by
  obtain ⟨m, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 m
  conv_rhs => rw [← List.take_append_drop t b, List.drop_eq_getElem_cons lt, e]
  simp
theorem leftAt_more {b : List Bool} {t} (lt : t < b.length) (x) : leftAt (b ++ [x]) t = leftAt b t := by rw [leftAt, leftAt, List.getElem?_append_left lt, List.take_append_of_le_length lt.le]
theorem passed_left {most b} {o : Order I.Mode W} {m} (e : passed most b o = .inl m) : b.count true < most ∧ ∃ i, o = .release m i := by
  cases o <;> simp only [passed] at e <;> [split at e; skip; skip; skip; skip] <;> cases e; exact ⟨‹_›, _, rfl⟩
variable {limits : Limits I.Mode} {turns : ℕ} (run : Run (holding I W) (heldLimits W limits turns))
theorem built (adv : Adversary (holding I W)) : ∀ n v b q p s, adv.Bounded q p s → let t := build limits.batches run.scheduler adv n v b; t.erase.Bounded q p (b.count true) ∧ t.Batches fun x => limits.admits x.mode (x.members.map (·.1)) := by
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
  | askPart i a k ih =>
    intro n v b q p s h
    rw [build]; cases e : leftAt b i
    exacts [(ih none n _ b _ _ _ (h.2.2 _)).imp_left (·.mono le_rfl (Nat.sub_le p 1)), ⟨⟨h.1, leftAt_lt e, fun d => (ih _ _ _ _ _ _ _ (h.2.2 _)).1⟩, fun d => (ih _ _ _ _ _ _ _ (h.2.2 _)).2⟩]
def root (c : Commitment) (p : I.Published) := build limits.batches run.scheduler (run.adversary c p) run.batchCount { commitment := c, published := p } []
def below : Run I limits := ⟨scheduler (root run), fun c p => (root run c p).erase, limits.batches,
  fun _ x m => Tree.replay_batch (P := fun x => limits.admits x.mode (x.members.map (·.1))) _ (built run _ _ _ _ _ _ _ (run.bounded ..)).2 _ _ _ _ x m, fun c p => (built run _ _ _ _ _ _ _ (run.bounded c p)).1, le_rfl⟩
theorem experiment {U : World PMF I} (named : ∀ s b, ∀ y ∈ (U.batch s b).support, y.1.1 = b.mode) : ((upon W limits.batches U).experiment run.scheduler run.adversary run.batchCount).map (fun z => (z, released z, AllAgree limits.batches z)) =
    (U.experiment (below run).scheduler (below run).adversary limits.batches).map fun u => (back (root run) u, u, True) := by
  let T := limits.batches
  have steps (adv : Adversary (holding I W)) : ∀ n z b w q p, adv.Bounded q p b.length → b = z.batches.map (·.2.1.isLeft) → (∀ x ∈ z.parts, x.1 < b.length) → AllAgree T z → InStep (root run) (released z) (build T run.scheduler adv n z b) →
      ((upon W T U).steps run.scheduler adv n z (b, w)).map (fun z => (z, released z, AllAgree T z)) = (U.steps (scheduler (root run)) (build T run.scheduler adv n z b).erase (T - b.count true) (released z) w).map fun u => (back (root run) u, u, True) := by
    have ends {z} (k : AllAgree T z) (s : InStep (root run) (released z) (.stop z)) : (PMF.pure z).map (fun z => (z, released z, AllAgree T z)) = (PMF.pure (released z)).map fun u => (back (root run) u, u, True) := by
      rw [PMF.pure_map, PMF.pure_map, back, s, eq_true k]; rfl
    induction adv with
    | «stop» => exact fun _ _ _ _ _ _ _ _ _ => ends
    | query x k ih => exact fun n z b w q p h e l t s => (PMF.map_bind ..).trans ((PMF.bind_map ..).trans (.trans (congrArg _ (funext fun y => ih y.1 _ _ _ _ _ _ (h.2 _) e l t (s.query _))) (PMF.map_bind ..).symm))
    | sample c k ih => exact fun n z b w q p h e l t s => (PMF.map_bind ..).trans (.trans (congrArg _ (funext fun d => ih d _ _ _ _ _ _ (h d) e l t (s.sample d))) (PMF.map_bind ..).symm)
    | nextBatch k ih =>
      rintro (_ | n) z b w q p h e l t s; · exact ends t s
      rw [build] at s ⊢; rw [World.steps]; revert s; rcases run.scheduler z with _ | x; · exact ends t
      have next (y : Shown (holding I W)) (w) (ok : match y.1 with | .release _ _ => y.2.1.isLeft = decide (b.count true < T) | _ => y.2.1 = .inr true) := ih y n { z with batches := z.batches ++ [y] } (b ++ [y.2.1.isLeft]) w q p (by simpa using h y) (by simp [e])
        (fun x m => (l x m).trans (by simp)) fun i y' m => by
          have long : b.length = z.batches.length := by simp [e]
          rcases lt_or_ge i z.batches.length with lt | le
          · dsimp only at m ⊢; rw [List.getElem?_append_left lt] at m; rw [List.take_append_of_le_length lt.le]; exact t i y' m
          obtain ⟨u, rfl⟩ := List.getElem?_eq_some_iff.1 m
          obtain rfl : i = z.batches.length := by simp at u; omega
          simpa only [List.getElem_concat_length, List.take_left', ← e] using ok
      have parts (y : Shown (holding I W)) : (released { z with batches := z.batches ++ [y] }).parts = (released z).parts := List.filterMap_congr fun x m => by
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
    | askPart i a k ih =>
      intro n z b w q p h e l t s
      have next d w := ih d n { z with parts := z.parts ++ [(i, a, d)] } b w _ _ (h.2.2 d) e (List.forall_mem_append.2 ⟨l, List.forall_mem_singleton.2 h.2.1⟩) t
      rw [World.steps]; rw [build] at s ⊢; dsimp only [upon] at s ⊢; revert s; rcases u : leftAt b i with _ | j <;> intro s
      · have r : released { z with parts := z.parts ++ [(i, a, none)] } = released z := by simp [released, ← e, u]
        exact (congrArg (PMF.map _) (PMF.pure_bind ..)).trans (r ▸ next none w (r.symm ▸ s))
      refine (PMF.map_bind ..).trans ((PMF.bind_map ..).trans (.trans (congrArg _ (funext fun y => ?_)) (PMF.map_bind ..).symm))
      have r : released { z with parts := z.parts ++ [(i, a, y.1)] } = { released z with parts := (released z).parts ++ [(j, a, y.1)] } := by simp [released, ← e, u]
      exact r ▸ next y.1 y.2 (r.symm ▸ s.part _)
  exact (PMF.map_bind ..).trans ((PMF.bind_map ..).trans (.trans (congrArg _ (funext fun x => steps _ _ _ [] _ _ _ (run.bounded ..) rfl nofun nofun fun _ _ _ _ => rfl)) (PMF.map_bind ..).symm))

/-! ## Draws that are made ahead -/

/-- From a law of states on one side and a state on the other, a step gives the same and leads to such a pair. -/
def Step {σ τ γ : Type} (R : PMF σ → τ → Prop) (f : PMF (γ × σ)) (g : PMF (γ × τ)) : Prop := ∀ (δ : Type) (F : γ × σ → PMF δ) G, (∀ d μ s, R μ s → μ.bind (fun x => F (d, x)) = G (d, s)) → f.bind F = g.bind G
theorem mixed {J : Interface} {V V' : World PMF J} {R : PMF V.State → V'.State → Prop} (draw : V.draw = V'.draw) (k : ∀ μ s, R μ s → (∀ x, Step R (μ.bind (V.query · x)) (V'.query s x)) ∧ (∀ b, Step R (μ.bind (V.batch · b)) (V'.batch s b)) ∧
    ∀ t a, Step R (μ.bind (V.part · t a)) (V'.part s t a)) (sched) : ∀ (D : Adversary J) n v μ s, R μ s → μ.bind (V.steps sched D n v) = V'.steps sched D n v s
  | .stop, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _ => PMF.bind_const ..
  | .sample _ next, _, _, _, _, r => (PMF.bind_comm ..).trans (by rw [draw]; exact congrArg _ (funext fun d => mixed draw k sched (next d) _ _ _ _ r))
  | .query x next, _, _, _, _, r => (PMF.bind_bind ..).symm.trans ((k _ _ r).1 x _ _ _ fun d μ s r => by dsimp only; exact mixed draw k sched (next d) _ _ μ s r)
  | .askPart t a next, _, _, _, _, r => (PMF.bind_bind ..).symm.trans ((k _ _ r).2.2 t a _ _ _ fun d μ s r => by dsimp only; exact mixed draw k sched (next d) _ _ μ s r)
  | .nextBatch next, n + 1, v, μ, s, r => by
    show μ.bind (fun x => V.steps sched (.nextBatch next) (n + 1) v x) = _
    simp only [World.steps]; cases sched v; · exact PMF.bind_const ..
    exact (PMF.bind_bind ..).symm.trans ((k _ _ r).2.1 _ _ _ _ fun d μ s r => by dsimp only; exact mixed draw k sched (next d) _ _ μ s r)
theorem quietly {M γ : Type} (b : Batch M) : ((b.members.zipIdx.filter (·.1.2)).map fun m => (m.1.1, (none : Option γ))) = b.corrupted.map (·, none) := by
  rw [Batch.corrupted]; conv_rhs => rw [← List.zipIdx_map_fst 0 b.members, List.filter_map, List.map_map, List.map_map]
  rfl
theorem ideal (X : ServiceSimulator I A B) (leak most count sched D n) : ((waiting W most X).world (leakAtRelease leak) count).experiment sched D n = (upon W most (X.world leak most)).experiment sched D n := by
  refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (.trans (congrArg _ (funext fun x => .trans (by erw [PMF.pure_bind]; rfl) (mixed (V := (waiting W most X).world (leakAtRelease leak) count) (V' := upon W most (X.world leak most))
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
variable {S : Service I} (h)
def dress (j : Job S) : PMF (Proved S) := ((replay (filesOf S j.state j.mode j.requests) []).run h).map (j, ·)
def dressed : List (Job S) → PMF (List (Proved S))
  | [] => PMF.pure []
  | j :: rest => (dress h j).bind fun y => (dressed rest).map (y :: ·)
variable {h}
theorem dressed_more (j : Job S) : ∀ l, dressed h (l ++ [j]) = (dressed h l).bind fun L => (dress h j).map (L ++ [·])
  | [] => by simp only [List.nil_append, dressed, PMF.pure_bind, PMF.pure_map]; rfl
  | i :: l => by simp only [List.cons_append, dressed, dressed_more j l, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
theorem pick {γ} : ∀ (l : List (Job S)) (i : ℕ) (k : Option (Proved S) → List (Proved S) → PMF γ), (dressed h l).bind (fun L => k L[i]? (L.eraseIdx i)) = (l[i]?.elim (PMF.pure none) fun j => (dress h j).map some).bind fun o => (dressed h (l.eraseIdx i)).bind (k o)
  | [], _, _ => by simp [dressed]
  | j :: l, 0, _ => by simp [dressed, PMF.bind_map, Function.comp_def]
  | j :: l, i + 1, k => by
    simp only [dressed, PMF.bind_bind, PMF.bind_map, Function.comp_def, List.getElem?_cons_succ, List.eraseIdx_cons_succ, fun y => pick l i fun o L => k o (y :: L)]
    exact PMF.bind_comm ..
theorem mem_dressed : ∀ (l : List (Job S)), ∀ L ∈ (dressed h l).support, L.map (·.1) = l ∧ ∀ y ∈ L, y ∈ (dress h y.1).support
  | [], _, m => by cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨rfl, nofun⟩
  | j :: l, _, m => by
    obtain ⟨y, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨L, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
    exact ⟨congrArg _ (mem_dressed l L v).1, List.forall_mem_cons.2 ⟨u, (mem_dressed l L v).2⟩⟩
variable {work : W → Desk S → List ClientRequest → RA Unit}
theorem real (most sched D n) : ((withheld S most work).world.at h).experiment sched D n = (upon W most (S.world.at h)).experiment sched D n := by
  have k (x : Commitment × I.Published × S.State) d := mixed (V := (withheld S most work).world.at h) (V' := upon W most (S.world.at h)) (R := fun μ s => ∃ d l, μ = (dressed h l).map fun L => (s.2, d, L, s.1)) rfl ?_ sched (D x.1 x.2.1) n { commitment := x.1, published := x.2.1 } _ ([], x.2.2) ⟨d, [], rfl⟩
  · refine .trans ?_ (PMF.bind_map ..).symm
    show (((replay S.start []).bind _).run h).bind _ = (S.start.run h).bind _
    erw [run_map, ← replay_law S.start, PMF.bind_map, PMF.bind_map]
    exact congrArg _ (funext fun y => .trans (by erw [dressed, PMF.pure_map, PMF.pure_bind]; rfl) (k y.1 y.2))
  rintro _ ⟨b, s⟩ ⟨d, l, rfl⟩
  refine ⟨fun x _ F G e => ?_, fun ⟨o, m⟩ _ F G e => ?_, fun t a _ F G e => ?_⟩ <;> replace e y b s l := (PMF.bind_map ..).symm.trans (e y _ (b, s) ⟨d, l, rfl⟩) <;>
    simp only [World.at, Service.world, withheld, upon, bind, pure, through_run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, PMF.pure_map, Function.comp_def] at e ⊢
  · exact e ..
  swap
  · cases leftAt b t <;> simp only [Option.elim, through_run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, Function.comp_def]; · exact e ..
    exact (PMF.bind_comm ..).trans (congrArg _ (funext fun _ => e ..))
  have none := quietly (γ := I.Package) ⟨o, m⟩
  cases o <;> simp only [passed, Sum.elim_inr, through_run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.bind_const, none, silent]
  · rename_i mode i
    split; swap
    · simp only [Sum.elim_inr, RandomizedOracleAlgorithm.run, PMF.pure_bind, none]; exact e ..
    simp only [Sum.elim_inl, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, lifted, List.map_map, Prod.map, id]
    by_cases stands : ∃ j ∈ l[i]?, j.Stands s mode (m.map (·.1))
    · obtain ⟨⟨σ, mode, _⟩, at', ⟨⟩, ⟨⟩, same⟩ := stands
      let k (o : Option (Proved S)) L := o.elim (G (silent true ⟨.lose 0, []⟩, b, s)) fun y => ((replay (S.batch s mode (m.map (·.1))) y.2.2).run h).bind fun z =>
        F ((.release mode i, .inl y.2.1.1, (m.zipIdx.filter (·.1.2)).map fun x => (x.1.1, some (y.2.1.2 x.2))), z.1.2.2, d, L, b ++ [true])
      refine (on (g := fun L => k L[i]? (L.eraseIdx i)) fun L u => ?_).trans ((pick l i k).trans ?_)
      · obtain ⟨y, v, w⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans ((mem_dressed l L u).1 ▸ at'))
        rw [v, Option.filter_some, if_pos (by rw [w]; exact decide_eq_true ⟨rfl, rfl, same⟩)]
        simp only [k, through_run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, Option.elim]; rfl
      rw [at', Option.elim, dress]; dsimp only at same ⊢
      rw [same, filesOf, replay_map, run_map, ← replay_law (S.batch ..)]
      simp only [PMF.bind_map, Function.comp_def, k, Option.elim]
      exact on fun z u => by simp only [replay_again _ z u, PMF.pure_bind]; exact e ..
    refine (on fun L u => ?_).trans ((PMF.bind_comm ..).trans (congrArg _ (funext fun z => e _ _ _ l)))
    rw [Option.filter_eq_none_iff.2 fun y v w => stands ⟨y.1, by rw [← (mem_dressed l L u).1, List.getElem?_map, v]; rfl, of_decide_eq_true w⟩]
    simp only [through_run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  · rw [← e _ _ _ (l ++ [⟨s, _, m.map (·.1)⟩]), dressed_more]; simp only [dress, PMF.bind_bind, PMF.bind_map, Function.comp_def]; rfl
  · rename_i i
    refine (on fun L u => ?_).trans (e _ _ _ l)
    cases v : L[i]? <;> simp only [Option.elim, through_run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, none]
    obtain ⟨z, w, y⟩ := (PMF.mem_support_map_iff ..).1 ((mem_dressed l L u).2 _ (List.mem_of_getElem? v))
    rw [← y]; simp only [replay_again _ z w, PMF.pure_bind, decide_true]
  · rename_i i
    exact (pick l i fun _ L => F (_, s, d, L, b ++ [false])).trans ((congrArg _ (funext fun _ => e ..)).trans (PMF.bind_const ..))
  · exact e ..
omit run
variable (turns)
theorem named (h) : (∀ s b, ∀ y ∈ ((S.world.at h).batch s b).support, y.1.1 = b.mode) ∧ ∀ (X : ServiceSimulator I A B) leak n s b, ∀ y ∈ ((X.world leak n).batch s b).support, y.1.1 = b.mode :=
  ⟨fun _ _ _ m => by
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (_ ∈ PMF.support ·) (run_map ..)).mp m); rfl, fun _ _ _ _ _ _ m => by
    obtain ⟨_, -, u⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨_, -, v⟩ := (PMF.mem_support_bind_iff ..).1 u; cases (PMF.mem_support_pure_iff ..).1 v; rfl⟩
theorem holds {P} (k : HoldsInEveryRun S limits P) : HoldsInEveryRun (withheld S limits.batches work) (heldLimits W limits turns) fun h view => P h (released view) ∧ AllAgree limits.batches view := fun run h z seen => by
  have e := experiment run (named (S := S) (A := Unit) (B := Unit) h).1
  rw [← real (work := work), ← World.experiment_at, ← World.experiment_at] at e
  obtain ⟨u, m, y⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ (PMF.mem_support_map_iff ..).2 ⟨z, seen, rfl⟩)
  obtain ⟨a, b⟩ := Prod.mk.inj (Prod.mk.inj y).2
  exact ⟨a ▸ k (below run) h _ m, b.mp trivial⟩
theorem hides {X : ServiceSimulator I A B} {leak e} (k : ZeroKnowledgeBy X S leak limits e) : ZeroKnowledgeBy (waiting W limits.batches X) (withheld S limits.batches work) (leakAtRelease leak) (heldLimits W limits turns) e := fun run => by
  obtain ⟨near, zero⟩ := k (below run)
  have at' {U} (f) (E) := (PMF.toOuterMeasure_map_apply _ _ E).symm.trans ((congrArg (·.toOuterMeasure E) (experiment run (U := U) f)).trans (PMF.toOuterMeasure_map_apply ..))
  have own := (named (S := S) fun _ _ => false).2 X leak limits.batches
  dsimp only; rw [ideal]
  refine ⟨iSup_le fun E => le_of_eq_of_le ?_ ((le_iSup _ (back (root run) ⁻¹' E)).trans near), (at' own {x | ¬x.2.1.queryLog.Consistent}).trans zero⟩
  rw [show eventProbability _ E = eventProbability _ (back (root run) ⁻¹' E) from at' own (Prod.fst ⁻¹' E), show Prob _ E = Prob _ (back (root run) ⁻¹' E) from MeasureTheory.lintegral_congr fun h => by
    rw [World.experiment_at, World.experiment_at, real]; exact at' (named (A := A) (B := B) h).1 (Prod.fst ⁻¹' E)]; rfl
theorem asks {a b most} (k : S.AsksAtMost a b 0) (few : ∀ w d l, (work w d l).QueryBound b) : (withheld S most work).AsksAtMost a b 0 := by
  obtain ⟨R, x, y, z⟩ := k
  have yes {α : Type} (u : RA α) : u.Always fun _ => True := by induction u with | done => trivial | query _ _ ih | sample _ _ ih => exact ih
  have files s (r : R s) m l d := (replay_asks (filesOf S s m l) b d (Rolled.few ((z s r).1 m l).1) (yes _)).1
  refine ⟨fun s => R s.1 ∧ ∀ t ∈ s.2.2.1, R t.1.state, Rolled.few (replay_asks _ _ _ x y).1, Rolled.all _ (replay_asks _ _ _ x y).2 fun _ r => ⟨r, nofun⟩, fun ⟨s, d, L, t⟩ ⟨r, all⟩ => ⟨fun o l => ?_, fun i a => ?_⟩⟩ <;> simp only [withheld]; swap
  · cases leftAt t i; exacts [⟨trivial, r, all⟩, ⟨Rolled.few ((z _ r).2 ..).1, Rolled.all _ ((z _ r).2 ..).2 fun _ u => ⟨u, all⟩⟩]
  have less i y (m : y ∈ L.eraseIdx i) := all y (List.mem_of_mem_eraseIdx m)
  cases o <;> dsimp only
  · split; swap; · exact ⟨trivial, r, all⟩
    split
    · exact (replay_asks _ _ _ ((z s r).1 ..).1 ((z s r).1 ..).2).imp Rolled.few fun u => Rolled.all _ u fun _ v => ⟨v, less _⟩
    · exact ((z s r).1 ..).imp Rolled.few fun u => Rolled.all _ u fun _ v => ⟨v, all⟩
  · exact ⟨Rolled.few (files s r ..), Rolled.all _ (yes _) fun _ _ => ⟨r, List.forall_mem_append.2 ⟨all, List.forall_mem_singleton.2 r⟩⟩⟩
  · rename_i i; cases v : L[i]?; exacts [⟨trivial, r, all⟩, ⟨Rolled.few (files _ (all _ (List.mem_of_getElem? v)) ..), Rolled.all _ (yes _) fun _ _ => ⟨r, all⟩⟩]
  · exact ⟨trivial, r, less _⟩
  · exact ⟨Rolled.few (few ..), Rolled.all _ (yes _) fun _ _ => ⟨r, all⟩⟩
end KL.Withheld
