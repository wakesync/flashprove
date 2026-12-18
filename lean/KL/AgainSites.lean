-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainSites.lean: services whose present copy is tied again at any turn are their copies with all tries made ahead. After KL/JointSites. -/
import KL.Retie
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint
open VerifiableInference Ride Star Kits Function Counted
open RandomizedOracleAlgorithm (each)
open Sites (stepAt)
local notation "RA" => RandomizedOracleAlgorithm
variable {Report Tail X : Type}
/-- **One more tie of the present copy**: the first proof or the link again, with part of the kept draw written over the new one. -/
def tieAgain (A : Node Report) (x : A.Secrets) (re : A.T.Randomness → A.T.Randomness → A.T.Randomness) (re' : A.later.Fresh → A.later.Fresh → A.later.Fresh) (now : Option (ℕ × A.later.Fresh)) (kept : A.T.Randomness) : RA (List ProofFiles) :=
  now.elim ((outset A x (re kept)).bind fun y => .done y.2.1) fun c => A.later.draw.bind fun f => (renewal A x kept c.1 (re' c.2 f)).asExperimentStep.bind fun y => .done y.2
section
variable {m N : ℕ} (M : Fin m → Type) (budget : Fin m → LinkBudget) {site : Fin N → Fin m} (find : ∀ i, ℕ → {e // site e = i}) (n : Fin m → ℕ)
abbrev Ahead (site : Fin N → Fin m) : Type := ∀ e, Fin (n (site e)) → List ProofFiles
def tallied (turns : Fin m → List Served) (u : Σ i, Option (M i)) := update turns u.1 (turns u.1 ++ [if (budget u.1).Allows (turns u.1) u.2 then if u.2.isSome then .batch else .link else .refused])
/-- It shows tries that were made ahead, each once. -/
def retier (R X : Type) : Wrap (((Ride.Linked Unit R).all fun i => Option (M i)).also (X × Ahead n site)) ((Σ i, Option (M i)) ⊕ Fin m) ((Fin m → Commitment × List ProofFiles) × X) where
  State := Ahead n site × (Fin m → List Served) × List (Option (Fin m × ℕ))
  first := none
  start _ p _ := .done ((p.1, p.2.1), p.2.2, fun _ => [], [])
  fresh σ := (σ.1, fun _ => [], [])
  top _ _ := none
  pass σ := Sum.elim .inl fun i => let k := (σ.2.1 i).count .link; let c := σ.2.2.count (some (i, k)); let e := (find i k).1
    .inr (if c < n i then some (.inr (if lt : c < n (site e) then σ.1 e ⟨c, lt⟩ else [])) else none, none)
  next σ := Sum.elim (fun u => (σ.1, tallied M budget σ.2.1 u, σ.2.2 ++ [none])) fun i => (σ.1, σ.2.1, σ.2.2 ++ [some (i, (σ.2.1 i).count .link)])
  place σ := placed (σ.2.2.map (·.isNone))
end
theorem before_below {I : Interface} {M P A B : Type} (w : Wrap I M P) (Y : Program I A B) (flags : w.State → List Bool) (place : ∀ σ, w.place σ = placed (flags σ)) (next : ∀ σ m, flags (w.next σ m) = flags σ ++ [(w.pass σ m).isLeft]) (fresh : ∀ σ, flags (w.fresh σ) = [])
    (first : w.first = none) {told told'} (same : ∀ σ (b : VerifiableInference.Batch M) m, w.pass σ b.mode = .inl m → told ⟨m, b.members⟩ = told' b) (limits) :
    Below ((w.on (Y.layer told)).world (w.begin _ (Y.begin told))) ((before w Y).world told') limits 0 := .of_along fun h => by
  refine ⟨fun _ _ _ σ σ' => σ'.1 = (σ.1, σ.2.1) ∧ σ'.2.length = (flags σ.1).length ∧ σ.2.2.length = (flags σ.1).count true ∧ ∀ t, ∀ i ∈ placed (flags σ.1) t, σ.2.2[i]? = σ'.2[t]?, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun _ _ => ?_⟩
  · rintro _ _ _ σ ⟨_, l⟩ z ⟨rfl, r⟩
    simp only [World.at, Layer.world, run_ask]; exact .pure ⟨rfl, rfl, r⟩
  · rintro _ _ _ ⟨σ, s, l⟩ ⟨_, l'⟩ b - ⟨rfl, u, v, k⟩
    have step (p : Bool) (a) : let l₁ := if p then l ++ [a] else l; (l' ++ [a]).length = (flags σ ++ [p]).length ∧ l₁.length = (flags σ ++ [p]).count true ∧ ∀ t, ∀ i ∈ placed (flags σ ++ [p]) t, l₁[i]? = (l' ++ [a])[t]? := by
      dsimp only at u v k ⊢
      refine ⟨by simp [u], by cases p <;> simp [v], fun t i m => ?_⟩
      obtain ⟨c, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 m
      by_cases lt : t < (flags σ).length
      · rw [List.getElem?_append_left lt] at c
        rw [List.take_append_of_le_length lt.le, List.getElem?_append_left (u ▸ lt), ← k t _ (if_pos c)]
        split; exacts [List.getElem?_append_left (v ▸ count_less c), rfl]
      obtain rfl : t = (flags σ).length := by have := (List.getElem?_eq_some_iff.1 c).1; simp at this; omega
      obtain rfl : p = true := by simpa using c
      rw [List.take_left' rfl, ← v, ← u]; simp
    have n := next σ b.mode; have t := same σ b
    simp only [World.at, Layer.world, Wrap.on, Program.layer, before]
    revert n t; cases w.pass σ b.mode <;> intro n t
    · simp only [Sum.elim_inl, t _ rfl, Ride.run_map, PMF.map_comp]
      exact .maps fun z _ => ⟨rfl, rfl, n ▸ step true _⟩
    · refine .pure ⟨Prod.ext rfl (Prod.ext rfl ?_), rfl, n ▸ step false _⟩
      dsimp only; conv_lhs => rw [← List.zipIdx_map_fst 0 b.corrupted, List.map_map]
      rfl
  · rintro _ _ _ ⟨σ, s, l⟩ ⟨_, l'⟩ t a ⟨rfl, u, v, k⟩
    have k' : ∀ i ∈ w.place σ t, l[i]? = l'[t]? := place σ ▸ k t
    simp only [World.at, Layer.world, Wrap.on, Program.layer, before]
    revert k'; cases w.place σ t <;> intro k'
    · cases l'[t]? <;> exact .pure ⟨rfl, rfl, u, v, k⟩
    simp only [Option.elim_some, k' _ rfl]
    cases l'[t]?; · exact .pure ⟨rfl, rfl, u, v, k⟩
    simp only [Option.elim_some, Ride.run_map, PMF.map_comp]
    exact .maps fun _ _ => ⟨rfl, rfl, u, v, k⟩
  simp only [World.at, Layer.world, Wrap.begin, Program.begin, before, first, Option.elim, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
  exact .both fun _ _ => .of (Ride.run_bind ..) rfl <| .both fun _ _ => .pure ⟨rfl, rfl, rfl, by simp [fresh], by simp [fresh], by simp [fresh, placed]⟩
/-- Kits.ahead, for draws under any names. -/
theorem aheadOf {I : Interface} {ι : Type} [DecidableEq ι] {α : ι → Type} {h} (D : ∀ e, PMF (α e)) (μ : PMF (∀ e, α e)) (law : ∀ e, μ = (D e).bind fun x => μ.map (update · e x)) (S : Service I) (turn : (∀ e, α e) → S.State → I.Mode → List ClientRequest → RA (I.BatchFile × (ℕ → I.Package) × S.State)) (U : S.State → ι → Prop)
    (batch : ∀ σ m l, ((∀ f, turn f σ m l = S.batch σ m l) ∧ ∀ y ∈ ((S.batch σ m l).run h).support, U y.2.2 = U σ) ∨ ∃ e, ∃ k : α e → _, ¬U σ e ∧ (S.batch σ m l).run h = (D e).map k ∧
      (∀ f, (turn f σ m l).run h = PMF.pure (k (f e))) ∧ ∀ a, U (k a).2.2 = fun e' => e' = e ∨ U σ e')
    (part : ∀ σ t a, ∀ y ∈ ((S.part σ t a).run h).support, U y.2 = U σ) (sched) : ∀ (A : Adversary I) n v σ (g : ∀ e, α e),
    (S.world.steps sched A n v σ).run h = μ.bind fun f => (({ S with batch := turn fun e => if U σ e then g e else f e } : Service I).world.steps sched A n v σ).run h
  | .stop, _, _, _, _ | .nextBatch _, 0, _, _, _ => (PMF.bind_const ..).symm
  | .query x next, c, _, _, g => aheadOf D μ law S turn U batch part sched (next (h x)) c _ _ g
  | .sample b next, c, _, _, g => (congrArg (PMF.bind _) (funext fun i => aheadOf D μ law S turn U batch part sched (next i) c _ _ g)).trans (PMF.bind_comm ..)
  | .askPart t a next, c, _, σ, g => by
    refine (Ride.run_bind ..).trans (Eq.trans ((bind_on fun y m => ?_).trans (PMF.bind_comm ..)) (congrArg _ (funext fun f => (Ride.run_bind ..).symm)))
    exact part σ t a y m ▸ aheadOf D μ law S turn U batch part sched (next _) c _ _ g
  | .nextBatch next, c + 1, v, σ, g => by
    simp only [World.steps]
    cases sched v with
    | none => exact (PMF.bind_const ..).symm
    | some b =>
      have ih y v σ := aheadOf D μ law S turn U batch part sched (next y) c v σ
      simp only [Service.world, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind] at ih ⊢
      obtain ⟨same, keeps⟩ | ⟨e, k, new, a, c, d⟩ := batch σ b.mode (b.members.map (·.1))
      · simp only [same]
        exact (bind_on fun y m => keeps y m ▸ ih _ _ _ g).trans (PMF.bind_comm ..)
      simp only [a, c, PMF.pure_bind, PMF.bind_map, comp_def]
      conv_rhs => rw [law e]
      simp only [PMF.bind_bind, PMF.bind_map, comp_def]
      refine congrArg _ (funext fun x => (ih _ _ _ (update g e x)).trans (congrArg _ (funext fun f => ?_)))
      have : (fun e' => if U σ e' then g e' else update f e x e') = fun e' => if U (k x).2.2 e' then update g e x e' else f e' := funext fun e' => by
        rw [d]; by_cases u : e' = e
        · subst u; simp [new]
        · simp [u]
      rw [if_neg new, update_self, this]
variable [Fintype Tail] [Nonempty Tail] (S : Sites Report Tail) (x : ∀ i, (S.node i).Secrets) (re : ∀ i, (S.node i).T.Randomness → (S.node i).T.Randomness → (S.node i).T.Randomness)
  (re' : ∀ i, (S.node i).later.Fresh → (S.node i).later.Fresh → (S.node i).later.Fresh) (n : Fin S.m → ℕ) (own : (∀ i, (S.node i).T.Randomness) → RA X)
abbrev tiedFace (X : Type) := ((nodes S.node).also X).retied (Fin S.m)
def tieAt (σ : (S.service x).State) (i : Fin S.m) : RA (nodes S.node).BatchFile := (tieAgain _ (x i) (re i) (re' i) (σ.1 i).2.1 (σ.1 i).2.2.1).bind fun f => .done (some (.inr f))
/-- The services, whose present copies are tied again when a turn asks. -/
def retying : Service (tiedFace S X) := (service S own x).retying (fun σ i => (σ.1 i).1.count .link) (tieAt S x re re') n none
abbrev retierOf (X : Type) := retier (fun i => (S.node i).T.Mode) (fun i => (S.node i).budget) S.find n Report X
/-- The simulator's program makes all tries ahead. -/
def laterTies (more : Begun S.toKits → RA (X × Ahead n S.site)) : Program (tiedFace S X) (Option (List Bool × List ℕ)) (Option (List Report)) := before (retierOf S n X) (before (turns S _) (copies more))
abbrev laterTold : VerifiableInference.Batch ((nodes S.node).Mode ⊕ Fin S.m) → Option (List Bool × List ℕ) × Option (List Report) := fun b => b.mode.elim (fun m => leakOfAll (fun i => (S.node i).tells (x i)) ⟨m, b.members⟩) fun _ => (none, none)
variable {S x re re' n own} {y : S.Secrets} (L : S.Lives x y) (join : ∀ e, (S.life e).types.Randomness → (S.life e).types.Randomness → (S.life e).types.Randomness)
abbrev fixedAt (f : ∀ e, (S.life e).types.Randomness) : Service ((nodes S.node).also (X × Ahead n S.site)) := { service S (fun r => (own r).bind fun a => .done (a, fun _ _ => [])) x with batch := stepAt L f }
/-- All copies are drawn at the start. -/
def drawnLayer : Star.Layer ((nodes S.node).also (X × Ahead n S.site)) := ⟨(∀ e, (S.life e).types.Randomness) × (S.service x).State, fun _ _ => none,
  fun σ b => ((fixedAt (n := n) (own := own) L σ.1).world.batch σ.2 b).bind fun z => .done (z.1, σ.1, z.2), fun σ t a => ((S.service x).part σ.2 t a).bind fun z => .done (z.1, σ.1, z.2)⟩
theorem drawn_steps (a sched f) : ∀ (A : Adversary _) k v σ, ((drawnLayer (n := n) (own := own) L).world a).steps sched A k v (f, σ) = (fixedAt (own := own) L f).world.steps sched A k v σ
  | .stop, _, _, _ | .nextBatch _, 0, _, _ => rfl
  | .query _ next, _, _, _ | .sample _ next, _, _, _ => congrArg _ (funext fun _ => drawn_steps a sched f (next _) ..)
  | .askPart _ _ next, _, _, _ => (Ride.assoc ..).trans (congrArg _ (funext fun _ => drawn_steps a sched f (next _) ..))
  | .nextBatch next, c + 1, v, _ => by simp only [World.steps]; cases sched v; exacts [rfl, (Ride.assoc ..).trans (congrArg _ (funext fun _ => drawn_steps a sched f (next _) ..))]
def outsetOf (μ : Fin S.k → Master Tail) (f : ∀ e, (S.life e).types.Randomness) : (S.service x).State := (fun i => ([], none, S.write i μ (Sites.drawn L (S.find i 0) f).1, []), [])
def drawnStart (more : Begun S.toKits → RA (X × Ahead n S.site)) : RA (Commitment × ((Fin S.m → Commitment × List ProofFiles) × X × Ahead n S.site) × (drawnLayer (n := n) (own := own) L).State) := (begun y).bind fun w => (more w).bind fun z =>
  .done (default, (fun i => shown w (S.find i 0), z), fun e => (w.2 e).1, outsetOf L w.1 fun e => (w.2 e).1)
theorem begun_run (h) : (begun (K := S.toKits) y).run h = (S.masters.run h).bind fun μ => ((each fun e => (S.life e).honest.sample).run h).map fun f => (μ, fun e => (f e, ((S.life e).made (y e) (μ ∘ S.of e) (f e)).evaluate h)) :=
  (Ride.run_bind ..).trans (congrArg _ (funext fun μ => (Ride.run_map ..).trans ((congrArg _ (each_map (h := h) (f := fun e => (S.life e).honest.sample) (fun e r => (r, ((S.life e).made (y e) (μ ∘ S.of e) r).evaluate h)) fun e =>
    (Ride.run_bind ..).trans (congrArg _ (funext fun r => step_map ..)))).trans (PMF.map_comp ..))))
theorem drawn_below (more limits) : let c := also (plainly (S.toKits.service y)) (X × Ahead n S.site)
    Below ((drawnLayer (own := own) L).world (drawnStart L more)) (((turns S _).on c).world ((turns S _).begin c (extended (real y) y more).start)) limits 0 := fun run E => prob_le fun h => Lift.event (E := E) <| by
  refine .of ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) ((congrArg (RandomizedOracleAlgorithm.run h) ((Ride.assoc ..).trans (Ride.assoc ..))).trans (Ride.run_bind ..)) ?_
  rw [begun_run, PMF.bind_bind, PMF.bind_bind]
  refine .both fun μ _ => .of (PMF.bind_map ..) (PMF.bind_map ..) (.both fun f _ => .of ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) (.both fun z _ => ?_))
  exact .of ((congrArg (RandomizedOracleAlgorithm.run h) (drawn_steps L ..)).trans (World.steps_at ..)) (World.steps_at ..) (real_steps L _ h μ f _ (run.bounded ..))
/-- A tie from a given draw. -/
def tieFrom (h : Hash) {i} (e : {e // S.site e = i}) (r : (S.life e).types.Randomness) (s : ((S.node i).service (x i)).State) : List ProofFiles := let d : _ × _ := e.2 ▸ (L.first e r, L.fresh e r)
  s.2.1.elim (((S.node i).honest.release (S.node i).honest.first (x i) (re i s.2.2.1 d.1)).evaluate h).2 fun c => ((renewal _ (x i) s.2.2.1 c.1 (re' i c.2 d.2)).evaluate h).2
theorem tie_run (h) {i} (e : {e // S.site e = i}) (σ : (S.service x).State) : (tieAt S x re re' σ i).run h = (((S.life e).honest.sample).run h).map fun r => some (.inr (tieFrom (re := re) (re' := re') L h e r (σ.1 i))) := by
  obtain ⟨e, rfl⟩ := e
  simp only [tieAt, tieAgain, tieFrom]; cases (σ.1 (S.site e)).2.1
  · simp only [Option.elim, outset, Ride.run_bind, ((L.each e).2.2 h).1.1, run_step, RandomizedOracleAlgorithm.run, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, comp_def]; rfl
  simp only [Option.elim, Ride.run_bind, ((L.each e).2.2 h).1.2, run_step, RandomizedOracleAlgorithm.run, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, comp_def]; rfl
abbrev Key (S : Sites Report Tail) (n : Fin S.m → ℕ) : Type := Σ e, Fin (n (S.site e))
abbrev TieTurn := RA ((tiedFace S X).BatchFile × (ℕ → (tiedFace S X).Package) × (retying S x re re' n own).State)
def linked (f : ∀ e, (S.life e).types.Randomness) (σ : (retying S x re re' n own).State) : (tiedFace S X).Mode → List ClientRequest → TieTurn (x := x) (re := re) (re' := re') (n := n) (own := own)
  | .inl u, l => (stepAt L f σ.1 u l).bind fun y => .done (y.1, y.2.1, y.2.2, σ.2 ++ [none])
  | .inr i, l => (retying S x re re' n own).batch σ (.inr i) l
def tiedAt (h : Hash) (f : ∀ e, (S.life e).types.Randomness) (g : ∀ j : Key S n, (S.life j.1).types.Randomness) (σ : (retying S x re re' n own).State) : (tiedFace S X).Mode → List ClientRequest → TieTurn (x := x) (re := re) (re' := re') (n := n) (own := own)
  | .inl u, l => linked L f σ (.inl u) l
  | .inr i, l => let k := (σ.1.1 i).1.count .link; let e := S.find i k; if ok : σ.2.count (some (i, k)) < n (S.site e) ∧ S.number e = k then
    .done (some (.inr (tieFrom (re := re) (re' := re') L h e (g ⟨e, _, ok.1⟩) (σ.1.1 i))), fun _ => none, σ.1, σ.2 ++ [some (i, k)]) else linked L f σ (.inr i) l
omit L in
theorem part_same (h σ t a) : ∀ z ∈ (((retying S x re re' n own).part σ t a).run h).support, z.2 = σ := fun z m => by
  simp only [retying, Service.retying] at m; cases c : placed (σ.2.map (·.isNone)) t <;> rw [c] at m
  · cases (PMF.mem_support_pure_iff ..).1 m; rfl
  obtain ⟨_, u, rfl⟩ := mem_map_run m
  erw [Sites.part_all (s := fun i => (S.node i).service (x i)) (T := fun _ σ => σ.1) (a := fun _ σ => σ.2.2.2) fun _ _ _ => Node.part_eq ..] at u; cases (PMF.mem_support_pure_iff ..).1 u; rfl
theorem links_ahead (h sched A k v σ g) : ((retying S x re re' n own).world.steps sched A k v σ).run h = ((each fun e => (S.life e).honest.sample).run h).bind fun f =>
    (({ retying S x re re' n own with batch := linked L (mix (fun e => S.number e ≤ (σ.1.1 (S.site e)).1.count .link) g f) } : Service _).world.steps sched A k v σ).run h := by
  refine Kits.ahead _ (retying S x re re' n own) (linked L) (fun σ e => S.number e ≤ (σ.1.1 (S.site e)).1.count .link) (fun ⟨σ, log⟩ u l => ?_) (fun σ t a z m => part_same h σ t a z m ▸ rfl) sched A k v σ g
  obtain ⟨i, m⟩ | i := u; swap; · exact .inl ⟨fun _ => rfl, fun z m => by obtain ⟨_, -, rfl⟩ := mem_map_run m; rfl⟩
  have up (z : ((S.node i).service (x i)).State) (e) : (update σ.1 i z (S.site e)).1 = if S.site e = i then z.1 else (σ.1 (S.site e)).1 := by
    split; exacts [by subst i; rw [update_self], by rw [update_of_ne ‹_›]]
  have same (z : ((S.node i).service (x i)).State) (u : z.1.count .link = (σ.1 i).1.count .link) : (fun e => S.number e ≤ (update σ.1 i z (S.site e)).1.count .link) = fun e => S.number e ≤ (σ.1 (S.site e)).1.count .link :=
    funext fun e => by rw [up]; split; exacts [by subst i; rw [u], rfl]
  simp only [retying, Service.retying, linked, service, Service.also, Sites.service, Kits.together, Service.all, turn_eq, stepAt, turnAt]
  split; swap; · exact .inl ⟨fun _ => rfl, fun z m => by cases (PMF.mem_support_pure_iff ..).1 m; exact same _ (by simp)⟩
  obtain _ | m := m; swap
  · exact .inl ⟨fun _ => rfl, fun z m => by obtain ⟨_, u, rfl⟩ := mem_map_run m; obtain ⟨_, u', rfl⟩ := mem_map_run u; obtain ⟨_, -, rfl⟩ := mem_map_run u'; exact same _ (by simp)⟩
  have c := L.counts i _ ‹_›
  simp only [Option.elim]
  generalize found : S.find i _ = e at c; obtain ⟨e, rfl⟩ := e
  refine .inr ⟨e, fun r => let k := (σ.1 (S.site e)).1.count .link + 1; (some (.inr ((renewal _ (x _) (σ.1 _).2.2.1 k (L.fresh e r)).evaluate h).2), fun _ => none,
    (update σ.1 _ ((σ.1 (S.site e)).1 ++ [.link], some (k, L.fresh e r), (σ.1 _).2.2), σ.2 ++ [S.site e]), log ++ [none]), by dsimp only at c; omega, ?_, fun f => ?_, fun r => funext fun e' => ?_⟩
  · rw [Ride.run_map, Ride.run_map, Ride.run_bind, ((L.each e).2.2 h).1.2, PMF.bind_map, PMF.map_bind, PMF.map_bind]
    exact congrArg _ (funext fun r => (congrArg (PMF.map _ <| PMF.map _ ·) (step_map ..)).trans (by rw [PMF.pure_map, PMF.pure_map]; rfl))
  · exact (Ride.run_map ..).trans ((congrArg _ ((Ride.run_map ..).trans ((congrArg _ (step_map ..)).trans (PMF.pure_map ..)))).trans (PMF.pure_map ..))
  rw [up]; split; swap; · simp [show e' ≠ e by rintro rfl; contradiction]
  rename_i u
  have : S.number e' = (σ.1 (S.site e)).1.count .link + 1 ↔ e' = e := ⟨fun k => by rw [← L.only e', k]; exact (by generalize S.site e' = j at u; subst u; rw [found]), fun k => k ▸ c⟩
  rw [← this, u]; simp; omega
abbrev tries (h : Hash) := ((each fun e => each fun _ : Fin (n (S.site e)) => (S.life e).honest.sample).run h).map Sigma.uncurry
theorem tries_ahead (h f sched A k v σ) (g : ∀ j : Key S n, (S.life j.1).types.Randomness) : (({ retying S x re re' n own with batch := linked L f } : Service _).world.steps sched A k v (σ, [])).run h = (tries (S := S) h).bind fun g =>
    (({ retying S x re re' n own with batch := tiedAt L h f g } : Service _).world.steps sched A k v (σ, [])).run h := by
  have law (j : Key S n) : tries (S := S) (n := n) h = ((S.life j.1).honest.sample.run h).bind fun r => (tries h).map (update · j r) := by
    let F e := each fun _ : Fin (n (S.site e)) => (S.life e).honest.sample
    have k := each_first (h := h) (f := F) (g := F) j.1 fun _ _ => rfl
    have k' := each_first (h := h) (f := fun _ : Fin (n (S.site j.1)) => (S.life j.1).honest.sample) (g := fun _ => _) j.2 fun _ _ => rfl
    unfold tries; conv_lhs => rw [k]; enter [2, 1]; rw [k']
    conv_rhs => rw [k]
    simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp, comp_def]
    refine congrArg _ (funext fun r => congrArg _ (funext fun a => congrArg (PMF.map · _) (funext fun b => ?_)))
    obtain ⟨e, t⟩ := j
    refine funext fun ⟨e', t'⟩ => ?_
    by_cases u : e' = e
    · subst u; simp only [Sigma.uncurry, update_self]
      by_cases v : t' = t; exacts [by subst v; simp, by rw [update_of_ne v, update_of_ne (by simpa using v)]; simp [Sigma.uncurry]]
    rw [update_of_ne (by simp [u])]; simp only [Sigma.uncurry, update_of_ne u]
  refine (aheadOf (h := h) _ _ law ({ retying S x re re' n own with batch := linked L f } : Service _) (tiedAt L h f) (fun σ j => j.2.1 < σ.2.count (some (S.site j.1, S.number j.1))) (fun ⟨σ, log⟩ u l => ?_)
    (fun σ t a z m => by rw [part_same (re := re) (re' := re') (n := n) (own := own) h σ t a z m]) sched A k v (σ, []) g).trans (congrArg _ (funext fun f' => congrArg (fun u => (({ retying S x re re' n own with batch := tiedAt L h f u } : Service _).world.steps sched A k v (σ, [])).run h) (funext fun _ => if_neg (Nat.not_lt_zero _))))
  obtain u | i := u; · exact .inl ⟨fun _ => rfl, fun z m => by obtain ⟨_, -, rfl⟩ := mem_map_run m; simp⟩
  simp only [tiedAt]
  have key (j : Key S n) : (S.site j.1, S.number j.1) = (i, (σ.1 i).1.count .link) → S.find i ((σ.1 i).1.count .link) = j.1 := fun e => by obtain ⟨rfl, e⟩ := Prod.mk.inj e; rw [← e]; exact L.only _
  split
  · rename_i ok
    refine .inr ⟨⟨_, _, ok.1⟩, fun r => (some (.inr (tieFrom (re := re) (re' := re') L h (S.find i _) r (σ.1 i))), fun _ => none, σ, log ++ [some (i, (σ.1 i).1.count .link)]), by simp [ok.2, (S.find i _).2], ?_, fun _ => rfl, fun r => funext fun j => ?_⟩
    · simp only [linked, retying, Service.retying]; rw [if_pos (by simpa only [(S.find i _).2] using ok.1), Ride.run_map, tie_run L h (S.find i _), PMF.map_comp]; rfl
    by_cases e : (S.site j.1, S.number j.1) = (i, (σ.1 i).1.count .link)
    · obtain ⟨j, t⟩ := j; obtain rfl := key _ e
      simp only [e, List.count_append, List.count_singleton_self, Sigma.mk.injEq, heq_eq_eq, true_and, Fin.ext_iff, eq_iff_iff]; omega
    have : j ≠ ⟨_, _, ok.1⟩ := fun c => e (by rw [c]; exact Prod.ext (S.find i _).2 ok.2)
    simp [List.count_append, List.count_singleton, Ne.symm e, this]
  rename_i no
  refine .inl ⟨fun _ => rfl, fun z m => funext fun j => ?_⟩
  obtain ⟨_, -, rfl⟩ := mem_map_run m
  by_cases e : (S.site j.1, S.number j.1) = (i, (σ.1 i).1.count .link); swap; · simp [List.count_append, List.count_singleton, Ne.symm e]
  obtain ⟨j, t⟩ := j; obtain rfl := key _ e
  have := t.2; have := not_and'.1 no (Prod.mk.inj e).2
  simp only [e, List.count_append, List.count_singleton_self, eq_iff_iff]; omega
variable (grafts : ∀ e μ r r', re _ (S.write _ μ (L.first e r)) (L.first e r') = S.write _ μ (L.first e (join e r r')) ∧ re' _ (L.fresh e r) (L.fresh e r') = L.fresh e (join e r r'))
abbrev filesAt (h : Hash) (μ : Fin S.k → Master Tail) (f : ∀ e, (S.life e).types.Randomness) (g : ∀ j : Key S n, (S.life j.1).types.Randomness) : Ahead n S.site := fun e t => (((S.life e).made (y e) (μ ∘ S.of e) (join e (f e) (g ⟨e, t⟩))).evaluate h).files
include grafts in
theorem tie_files (h μ f) {i k} (e : {e // S.site e = i}) (found : S.find i k = e) (c : S.number e = k) (r) (s : ((S.node i).service (x i)).State) (ρ : s.2.2.1 = ((outsetOf L μ f).1 i).2.2.1) (now : s.2.1 = if k = 0 then none else some (k, (Sites.drawn L (S.find i k) f).2)) :
    tieFrom (re := re) (re' := re') L h e r s = (((S.life e).made (y e) (μ ∘ S.of e) (join e (f e) r)).evaluate h).files := by
  rw [found] at now; obtain ⟨e, rfl⟩ := e; subst c
  have k r := ((L.each e).2.2 h).2 μ r
  simp only [tieFrom, now, ρ, outsetOf]; split
  · rw [show S.find _ 0 = ⟨e, rfl⟩ by rw [← found]; congr 1; exact Eq.symm ‹_›]
    exact (congrArg (fun ρ => (((S.node _).honest.release _ _ ρ).evaluate h).2) (grafts ..).1).trans (congrArg Prod.snd ((k _).1 ‹_›).1)
  exact (congrArg (fun ρ => ((renewal _ _ _ _ ρ).evaluate h).2) (grafts e μ _ _).2).trans ((k _).2 ‹_› _).1
include grafts in
theorem tied_steps (h μ f g start) {sched A k q p seen v} (bounded : Adversary.Bounded A q p seen) :
    Lift ((({ retying S x re re' n own with batch := tiedAt L h f g } : Service _).world.at h).steps sched A k v (outsetOf L μ f, []))
      (((((retierOf S n X).on (drawnLayer (own := own) L)).world start).at h).steps sched A k v ((filesAt (y := y) join h μ f g, fun _ => [], []), f, outsetOf L μ f)) (fun _ => Eq) 0 := by
  let Q (σ : (S.service x).State) := ∀ i, let s := σ.1 i; let k := s.1.count .link; k ≤ (S.node i).budget.links ∧ s.2.2.1 = ((outsetOf L μ f).1 i).2.2.1 ∧ s.2.1 = if k = 0 then none else some (k, (Sites.drawn L (S.find i k) f).2)
  refine Along.steps (ok := fun _ => True) (W := ({ retying S x re re' n own with batch := tiedAt L h f g } : Service _).world.at h) (W' := (((retierOf S n X).on (drawnLayer (own := own) L)).world start).at h)
    (R := fun _ _ _ σ σ' => σ' = ((filesAt (y := y) join h μ f g, fun i => (σ.1.1 i).1, σ.2), f, σ.1) ∧ Q σ.1) ⟨fun _ => rfl, ?_, ?_, ?_⟩ (fun _ _ _ => trivial) _ _ _ _ _ _ _ _ _ bounded ⟨rfl, fun _ => ⟨Nat.zero_le _, rfl, rfl⟩⟩
  · rintro _ _ _ σ _ _ ⟨rfl, r⟩; exact .pure ⟨rfl, rfl, r⟩
  swap
  · rintro _ _ _ σ _ t a ⟨rfl, r⟩
    simp only [World.at, Service.world, Layer.world, Wrap.on, retier, retying, Service.retying, drawnLayer]
    cases placed (σ.2.map (·.isNone)) t; · exact .pure ⟨rfl, rfl, r⟩
    erw [Option.elim_some, Option.elim_some, Sites.part_all (s := fun i => (S.node i).service (x i)) (T := fun _ σ => σ.1) (a := fun _ σ => σ.2.2.2) fun _ _ _ => Node.part_eq ..]
    exact .pure ⟨rfl, rfl, r⟩
  rintro _ _ _ ⟨σ, log⟩ _ ⟨u | i, l⟩ - ⟨rfl, r⟩
  · simp only [World.at, Service.world, Layer.world, Wrap.on, retier, tiedAt, linked, drawnLayer, Sum.elim_inl, bind, pure, Ride.run_map, PMF.map_comp]
    refine .maps fun z m => ?_
    obtain ⟨z, m', rfl⟩ := mem_map_run m; obtain ⟨i, u⟩ := u; clear m; rename' m' => m
    have k : z.2.2.1 = tallied (fun i => (S.node i).T.Mode) (fun i => (S.node i).budget) (fun i => (σ.1 i).1) ⟨i, u⟩ i ∧ let s := z.2.2; let k := s.1.count .link; k ≤ (S.node i).budget.links ∧ s.2.2.1 = ((outsetOf L μ f).1 i).2.2.1 ∧ s.2.1 = if k = 0 then none else some (k, (Sites.drawn L (S.find i k) f).2) := by
      simp only [turnAt, tallied, update_self] at m ⊢
      split at m; swap; · cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨by simp [*], by simpa using r i⟩
      obtain _ | u := u
      · obtain ⟨_, -, rfl⟩ := mem_map_run m; exact ⟨by simp [*], by simpa using ⟨‹_›, (r i).2.1⟩⟩
      obtain ⟨_, -, rfl⟩ := mem_map_run m; exact ⟨by simp [*], by simpa using r i⟩
    refine ⟨rfl, Prod.ext (Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)) rfl, fun j => ?_⟩ <;> by_cases e : j = i
    exacts [by subst e; simp only [comp_apply, update_self]; exact k.1.symm, by simp only [comp_apply, tallied, update_of_ne e], by subst e; simp only [comp_apply, update_self]; exact k.2, by simp only [comp_apply, update_of_ne e]; exact r j]
  have shown : ((l.zipIdx.filter (·.1.2)).map fun z => (z.1.1, (none : (nodes S.node).Package))) = (VerifiableInference.Batch.corrupted ⟨(.inr i : (tiedFace S X).Mode), l⟩).map (·, none) := by rw [Ride.corrupted_eq _ fun _ => (none : (nodes S.node).Package), List.map_map, List.map_map]; rfl
  obtain ⟨few, ρ, now⟩ := r i; have c := L.counts i _ few
  have s := (S.find i ((σ.1 i).1.count .link)).2
  simp only [World.at, Service.world, Layer.world, Wrap.on, retier, tiedAt, linked, retying, Service.retying, Sum.elim_inr, bind, pure]
  by_cases lt : log.count (some (i, (σ.1 i).1.count .link)) < n i
  · rw [dif_pos ⟨s.symm ▸ lt, c⟩, if_pos lt, dif_pos (s.symm ▸ lt)]
    exact .pure ⟨Prod.ext rfl (Prod.ext (congrArg (some <| Sum.inr ·) (tie_files L join grafts h μ f _ rfl c _ _ ρ now)) shown), rfl, r⟩
  rw [dif_neg fun u => lt (u.1.trans_eq (congrArg n s)), if_neg lt, if_neg lt]
  exact .pure ⟨Prod.ext rfl (Prod.ext rfl shown), rfl, r⟩
variable {more : Begun S.toKits → RA (X × Ahead n S.site)} (shows : ∀ h w, (more w).run h = (tries h).bind fun g => ((own (draws S L.first w)).run h).map (·, filesAt (y := y) join h w.1 (fun e => (w.2 e).1) g))
include grafts shows
theorem tied_below (limits) : Below (retying S x re re' n own).world (((retierOf S n X).on (drawnLayer (own := own) L)).world ((retierOf S n X).begin _ (drawnStart L more))) limits 0 := fun run E => prob_le fun h => Lift.event (E := E) <| by
  let W := ((retierOf S n X).on (drawnLayer (own := own) L)).world ((retierOf S n X).begin _ (drawnStart L more))
  let D := (each fun e => (S.life e).honest.sample).run h
  let kept μ (f : ∀ e, _) e := ((S.life e).made (y e) (μ ∘ S.of e) (f e)).evaluate h
  let pub μ f i := ((kept μ f (S.find i 0)).2.1.commitment, (kept μ f (S.find i 0)).files)
  let rest (s : World RA (tiedFace S X)) μ f z := s.steps run.scheduler (run.adversary default (pub μ f, z)) run.batchCount { commitment := default, published := (pub μ f, z) }
  let M μ f := (own fun i => ((outsetOf L μ f).1 i).2.2.1).run h
  have zero i := L.counts i 0 (Nat.zero_le _)
  have at' i f : (Sites.drawn L (S.find i 0) f).1 = (S.find i 0).2 ▸ L.first _ (f (S.find i 0)) := by generalize S.find i 0 = e; obtain ⟨e, rfl⟩ := e; rfl
  refine .of (a' := (S.masters.run h).bind fun μ => D.bind fun f => (M μ f).bind fun z => (tries h).bind fun g => (rest ({ retying S x re re' n own with batch := tiedAt L h f g } : Service _).world μ f z (outsetOf L μ f, [])).run h) ?_
    (b' := (S.masters.run h).bind fun μ => D.bind fun f => (M μ f).bind fun z => (tries h).bind fun g => (rest W μ f z ((filesAt (y := y) join h μ f g, fun _ => [], []), f, outsetOf L μ f)).run h) ?_ (.both fun μ _ => .both fun f _ => .both fun z _ => .both fun g _ => ?_)
  · refine ((congrArg (RandomizedOracleAlgorithm.run h) ((Ride.assoc ..).trans ((Ride.assoc ..).trans (Ride.assoc ..)))).trans (Ride.run_bind ..)).trans (congrArg _ (funext fun μ => ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans ?_))
    let one i (e : {e // S.site e = i}) r : _ × _ × ((S.node i).service (x i)).State := let k := ((S.life e).made (y e) (μ ∘ S.of e) r).evaluate h; (k.2.1.commitment, k.files, [], none, S.write i μ (e.2 ▸ L.first e r), [])
    rw [each_map (h := h) (f := fun i => (S.life (S.find i 0)).honest.sample) (fun i => one i (S.find i 0)) fun i => ?_, ← Kits.each_sub (fun e => (S.life e).honest.sample) _ fun i j e => (S.find i 0).2.symm.trans ((congrArg S.site e).trans (S.find j 0).2)]
    · conv_rhs => rw [show D = _ from (each_mix _ fun e => S.number e ≤ 0).symm]
      simp only [PMF.bind_map, PMF.bind_bind, comp_def]
      refine congrArg _ (funext fun g => ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans ((congrArg _ (funext fun z => links_ahead L h _ _ _ _ _ g)).trans ((PMF.bind_comm ..).trans
        (congrArg _ (funext fun f => (congrArg _ (funext fun z => tries_ahead L h _ _ _ _ _ _ fun j => g j.1)).trans ?_)))))
      have u i : mix (fun e => S.number e ≤ 0) g f (S.find i 0) = g (S.find i 0) := if_pos (zero i).le
      simp only [rest, M, pub, kept, outsetOf, at', u, tries, PMF.bind_map]; rfl
    have := zero i
    generalize S.find i 0 = e at this ⊢; obtain ⟨e, rfl⟩ := e
    simp only [outset]; rw [Ride.run_bind, ((L.each e).2.2 h).1.1, PMF.bind_map]
    exact congrArg _ (funext fun r => (step_map ..).trans (by rw [((((L.each e).2.2 h).2 μ r).1 this).1]; rfl))
  · refine ((congrArg (RandomizedOracleAlgorithm.run h) ((Ride.assoc ..).trans (Ride.assoc ..))).trans (Ride.run_bind ..)).trans ?_
    rw [begun_run, PMF.bind_bind]
    refine congrArg _ (funext fun μ => (PMF.bind_map ..).trans (congrArg _ (funext fun f => ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans ?_)))
    simp only [shows, PMF.bind_bind, PMF.bind_map, M, outsetOf, at', comp_def]
    exact PMF.bind_comm ..
  simp only [rest, World.steps_at]
  exact tied_steps L join grafts h μ f g _ (run.bounded ..)
/-- **Ties at any turn hide as tries made ahead do.** -/
theorem later_below {more' b q p ε} (near : Below (extended (real y) y more) (extended (feigned y) S.toKits.blank more') (Limits.all (fun e => (S.life e).node.takes) b q p) ε) :
    Below (retying S x re re' n own).world ((laterTies S n more').world (laterTold S x)) ((Limits.all (fun i => (S.node i).takes) b q p).retied _) ε := by
  let Y := copies (K := S.toKits) more'; let told := leakOfAll fun e => (S.life e).node.tells (y e); let told' := leakOfAll fun i => (S.node i).tells (x i)
  have e : extended (feigned y) S.toKits.blank more' = (Y.layer told).world (Y.begin told) := congrArg (Y.layer told).world (Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun _ => Ride.assoc ..))))
  rw [e] at near
  have inner := ((drawn_below (own := own) L more _).trans (Wrap.near (w := turns S _) (c := also (plainly (S.toKits.service y)) _) (cost := 0) (admits' := fun m => (S.node m.1).takes m.2) (seen := fun σ _ => σ.2.2.count true) (fun σ m _ => ?_) (fun _ _ _ _ _ e => Retie.placed_lt e) near.near
    (fun _ _ _ => trivial) (fun _ => rfl) ⟨nofun, fun σ ⟨i, m⟩ _ l u k => ?_⟩)).trans (feigned_below L Y)
  · have := ((tied_below L join grafts shows _).trans (Wrap.near (w := retierOf S n X) (c := drawnLayer (own := own) L) (c' := (before (turns S _) Y).layer told') (cost := 0) (admits' := fun m l => m.elim (fun u => (S.node u.1).takes u.2 l) fun _ => l = [])
      (seen := fun σ _ => (σ.2.2.map (·.isNone)).count true) (fun | _, .inl _, _ | _, .inr _, _ => by simp [retier]) (fun _ _ _ _ _ e => Retie.placed_lt e) inner.near (fun _ _ _ => trivial) (fun _ => rfl) ⟨nofun, fun | _, .inl _, _, _, rfl, v => v⟩)).trans
      (before_below (retierOf S n X) _ (·.2.2.map (·.isNone)) (fun _ => rfl) (fun | _, .inl _ | _, .inr _ => List.map_append) (fun _ => rfl) rfl (told' := laterTold S x) (fun | _, ⟨.inl _, _⟩, _, rfl => rfl) _)
    rwa [zero_add, add_zero, zero_add, add_zero] at this
  · show List.count true (_ ++ [(S.turns.pass σ m).isLeft]) = _ + (S.turns.pass σ m).isLeft.toNat; cases (S.turns.pass σ m).isLeft <;> simp
  simp only [turns, Sites.turns] at u; split at u; swap; · cases u
  obtain _ | m := m <;> cases u
  generalize S.find i _ = e; obtain ⟨e, rfl⟩ := e
  exact ((L.each e).2.1 m).1 l k
end FlashProve.Compiler.Joint
