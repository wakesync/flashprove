-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KitsLinks.lean: services with links on common masters are their copies, all made at the start and shown in their turn. -/
import KL.KitsDraw
import KL.KitsAsks
import KL.StarTroupe
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits
open VerifiableInference Ride Star Function Counted
open RandomizedOracleAlgorithm (each)
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
variable {Report Tail : Type}
/-- One batch of Honest.service: its file, the packages and the bit check. -/
def serve {τ : Type} (tape : RA τ) (prove : τ → DA (ℕ → ProofFiles × Bytes)) (slots : ℕ) (slot : τ → ℕ → ℕ) (relation : List Token → List Token → Prop) (reports : (ℕ → ℕ) → List Report) (texts : List (List Token × List Token)) :
    let I := proofsOnly Unit Unit Report; RA (I.BatchFile × (ℕ → I.Package) × I.Part) := tape.bind fun t => (prove t).asExperimentStep.bind fun files =>
  let shared := { (files 0).1 with client := [] }
  .done ((shared, (shared.batch.drop 2).take 32, fun s => if s < slots then (digestIn (files s).2 4, digestIn (files s).2 36, digestIn (files s).1.client 37) else default),
    fun i => (slot t i, if ∃ text ∈ texts[i]?, relation text.1 text.2 then some (files (slot t i)).1.client else none), shared, (List.range slots).map fun s => (files s).2, reports (slot t))
abbrev textsOf (l : List ClientRequest) := l.map fun request => (request.prompt, request.output)
section
variable (A : Node Report) (x : A.Secrets)
def once (c : Option (ℕ × A.later.Fresh)) (r : A.T.Randomness) (m : A.T.Mode) (l : List ClientRequest) := serve (A.honest.seededTape m)
  (fun t => c.elim (A.honest.prove m x r t (textsOf l) fun _ => zeros) fun y => (A.honest.afterLink A.later y.1 y.2).prove m x r t (textsOf l) fun _ => zeros) (A.protocol m).slots A.honest.slot (A.honest.relation x m) (A.honest.reports x m l) (textsOf l)
def renewal (r : A.T.Randomness) (k : ℕ) (fresh : A.later.Fresh) := (A.honest.afterLink A.later k fresh).release A.honest.first x r
/-- The start, with part of the draw written over. -/
def outset (write : A.T.Randomness → A.T.Randomness) : RA (Commitment × List ProofFiles × (A.service x).State) := A.honest.sample.bind fun r =>
  (A.honest.release A.honest.first x (write r)).asExperimentStep.bind fun y => .done (y.1, y.2, [], none, write r, [])
/-- A turn whose link takes given draws. -/
def turnAt (draw : ℕ → RA A.later.Fresh) (σ : (A.service x).State) (move : Option A.T.Mode) (l : List ClientRequest) : RA (A.face.BatchFile × (ℕ → A.face.Package) × (A.service x).State) :=
  if A.budget.Allows σ.1 move then move.elim (let k := σ.1.count .link + 1; (draw k).bind fun f => (renewal A x σ.2.2.1 k f).asExperimentStep.bind fun y => .done (some (.inr y.2), fun _ => none, σ.1 ++ [.link], some (k, f), σ.2.2))
    fun m => (once A x σ.2.1 σ.2.2.1 m l).bind fun y => .done (some (.inl y.1), fun i => some (y.2.1 i), σ.1 ++ [.batch], σ.2.1, σ.2.2.1, σ.2.2.2 ++ [y.2.2])
  else .done (none, fun _ => none, σ.1 ++ [.refused], σ.2)
theorem turn_eq (σ move l) : (A.service x).batch σ move l = turnAt A x (fun _ => A.later.draw) σ move l := by
  obtain ⟨t, c, r, a⟩ := σ
  simp only [Node.service, LinkingService.within, turnAt]
  split; swap; · rfl
  obtain _ | m := move; swap; obtain _ | c := c
  all_goals simp only [Honest.linkingService, Service.linking, Honest.service, once, serve, Option.elim, bind, pure, Ride.assoc]; rfl
end
def Life.once (A : Life Report Tail) (x : A.Secrets) (y : A.Begun) (m : A.T.Mode) (l : List ClientRequest) := serve (A.honest.seededTape m)
  (fun t => proveOn (A.protocol m) A.lengths y.2.2 y.2.1 (A.honest.strategy m x y.1 t (textsOf l))) (A.Q m).slots A.honest.slot (A.honest.relation x m) (A.honest.reports x m l) (textsOf l)
theorem Life.turn_eq (A : Life Report Tail) (x y σ m l) (yes : A.node.budget.Allows σ.2.1 (some m)) : (A.service x y).batch σ (some m) l =
    (A.once x (σ.2.2.2.1, σ.1) m l).bind fun z => .done (some (.inl z.1), fun i => some (z.2.1 i), σ.1, σ.2.1 ++ [.batch], σ.2.2.1, σ.2.2.2.1, σ.2.2.2.2 ++ [z.2.2]) := by
  obtain ⟨k, t, c, r, a⟩ := σ
  simp only [Life.service, if_pos yes, once, serve, Ride.assoc]; rfl
/-- A party before a simulator's program. -/
def before {I : Interface} {M P A B : Type} (w : Wrap I M P) (Y : Program I A B) : Program w.face A B where
  State := w.State × Y.State
  laid σ y := (w.top σ.1 y).or (Y.laid σ.2 y)
  start := Y.start.bind fun s => ((w.start s.1 s.2.1 none).withValues (Y.laid s.2.2)).bind fun y => .done (s.1, y.1, w.fresh y.2, s.2.2)
  batch σ m l a := (w.pass σ.1 m).elim (fun m' => (Y.batch σ.2 m' l a).bind fun y => .done (y.1, y.2.1, w.next σ.1 m, y.2.2)) fun no => .done (no.1, fun _ => no.2, w.next σ.1 m, σ.2)
  part σ t a b := (w.place σ.1 t).elim (.done (none, σ)) fun i => (Y.part σ.2 i a b).bind fun y => .done (y.1, σ.1, y.2)
/-- Services with links, and their copies: the first of each and one for each link. -/
structure Sites (Report Tail : Type) extends Kits Report Tail where
  m : ℕ
  node : Fin m → Node Report
  write : ∀ i, (Fin k → Master Tail) → (node i).T.Randomness → (node i).T.Randomness
  site : Fin n → Fin m
  number : Fin n → ℕ
  find : ∀ i, ℕ → {e // site e = i}
  mode : ∀ e, (node (site e)).T.Mode → (life e).T.Mode
namespace Sites
variable [Fintype Tail] [Nonempty Tail] (S : Sites Report Tail)
def service (x : ∀ i, (S.node i).Secrets) : Service (nodes S.node) := together (I := Ride.Linked Unit Report) S.masters (fun i => (S.node i).service (x i)) fun i μ => outset _ (x i) (S.write i μ)
def into {i} (e : {e // S.site e = i}) (u : (S.node i).T.Mode) : S.face.Mode := ⟨e, some (S.mode e (e.2.symm ▸ u))⟩
/-- It shows each service's first files, a further copy's files as a link, and sends a batch to the newest copy. -/
def turns : Wrap S.face (Σ i, Option (S.node i).T.Mode) (Fin S.m → Commitment × List ProofFiles) :=
  let pass (σ : S.face.Published × (Fin S.m → List Served) × List Bool) (m : Σ i, Option (S.node i).T.Mode) : S.face.Mode ⊕ _ := let k := (σ.2.1 m.1).count .link
    if (S.node m.1).budget.Allows (σ.2.1 m.1) m.2 then m.2.elim (.inr (some (.inr (σ.1 (S.find m.1 (k + 1))).2), none)) fun u => .inl (S.into (S.find m.1 k) u) else .inr (none, none)
  { State := _, first := none, pass, top _ _ := none
    start _ p _ := .done (fun i => p (S.find i 0), p, fun _ => [], [])
    fresh σ := (σ.1, fun _ => [], [])
    next σ m := (σ.1, update σ.2.1 m.1 (σ.2.1 m.1 ++ [if (S.node m.1).budget.Allows (σ.2.1 m.1) m.2 then if m.2.isSome then .batch else .link else .refused]), σ.2.2 ++ [(pass σ m).isLeft])
    place σ := placed σ.2.2 }
def program : Program (nodes S.node) (Option (List Bool × List ℕ)) (Option (List Report)) := before S.turns S.toKits.program
def simulator : ServiceSimulator (nodes S.node) (Option (List Bool × List ℕ)) (Option (List Report)) := S.program.simulator.extend (same _).remembering
variable (x : ∀ i, (S.node i).Secrets) (y : S.Secrets)
structure Lives where
  first : ∀ e, (S.life e).types.Randomness → (S.node (S.site e)).T.Randomness
  fresh : ∀ e, (S.life e).types.Randomness → (S.node (S.site e)).later.Fresh
  counts : ∀ i, ∀ k ≤ (S.node i).budget.links, S.number (S.find i k) = k
  only : ∀ e, S.find (S.site e) (S.number e) = e
  each : ∀ e, let A := S.node (S.site e); let B := S.life e; let x := x (S.site e); let k := S.number e
    B.batches = A.budget.batches ∧ (∀ m, (∀ l, A.admits m l → B.admits (S.mode e m) l) ∧ ∀ l, A.told x ⟨m, l⟩ = B.told (y e) ⟨S.mode e m, l⟩) ∧ ∀ h,
    (A.honest.sample.run h = (B.honest.sample.run h).map (first e) ∧ A.later.draw.run h = (B.honest.sample.run h).map (fresh e)) ∧ ∀ μ r, let kept := (B.made (y e) (μ ∘ S.of e) r).evaluate h
    (k = 0 → let ρ := S.write _ μ (first e r); (A.honest.release A.honest.first x ρ).evaluate h = (kept.2.1.commitment, kept.files) ∧ ∀ m l, (once A x none ρ m l).run h = (B.once (y e) (r, kept) (S.mode e m) l).run h) ∧
    (k ≠ 0 → ∀ ρ, let ρ := S.write _ μ ρ; ((renewal A x ρ k (fresh e r)).evaluate h).2 = kept.files ∧ ∀ m l, (once A x (some (k, fresh e r)) ρ m l).run h = (B.once (y e) (r, kept) (S.mode e m) l).run h)
variable {S x y} (L : S.Lives x y) {limits : Limits (nodes S.node).Mode}
include L
theorem feigned_below : let told := leakOfAll fun e => (S.life e).node.tells (y e); let c := S.toKits.program.layer told
    Below ((S.turns.on c).world (S.turns.begin c (S.toKits.program.begin told))) (S.program.world (leakOfAll fun i => (S.node i).tells (x i))) limits 0 := .of_along fun h => by
  generalize e : S.toKits.program = Y
  have told σ (b : VerifiableInference.Batch _) m (u : S.turns.pass σ b.mode = .inl m) : leakOfAll (fun e => (S.life e).node.tells (y e)) ⟨m, b.members⟩ = leakOfAll (fun i => (S.node i).tells (x i)) b := by
    obtain ⟨⟨i, v⟩, l⟩ := b
    simp only [turns] at u; split at u; swap; · cases u
    obtain _ | v := v <;> cases u
    generalize S.find i _ = e; obtain ⟨e, rfl⟩ := e
    exact congrArg (Prod.map some some) (((L.each e).2.1 v).2 l).symm
  unfold program; rw [e]
  refine ⟨fun _ _ _ σ σ' => σ'.1 = (σ.1, σ.2.1) ∧ σ'.2.length = σ.1.2.2.length ∧ σ.2.2.length = σ.1.2.2.count true ∧ ∀ t, ∀ i ∈ placed σ.1.2.2 t, σ.2.2[i]? = σ'.2[t]?, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun _ _ => ?_⟩
  · rintro _ _ _ σ ⟨_, l⟩ z ⟨rfl, r⟩
    simp only [World.at, Layer.world, run_ask]; exact .pure ⟨rfl, rfl, r⟩
  · rintro _ _ _ ⟨σ, s, l⟩ ⟨_, l'⟩ b - ⟨rfl, u, v, w⟩
    have step (p : Bool) (a) : let l₁ := if p then l ++ [a] else l; (l' ++ [a]).length = (σ.2.2 ++ [p]).length ∧ l₁.length = (σ.2.2 ++ [p]).count true ∧ ∀ t, ∀ i ∈ placed (σ.2.2 ++ [p]) t, l₁[i]? = (l' ++ [a])[t]? := by
      dsimp only at u v w ⊢
      refine ⟨by simp [u], by cases p <;> simp [v], fun t i m => ?_⟩
      obtain ⟨c, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 m
      by_cases lt : t < σ.2.2.length
      · rw [List.getElem?_append_left lt] at c
        rw [List.take_append_of_le_length lt.le, List.getElem?_append_left (u ▸ lt), ← w t _ (if_pos c)]
        split; exacts [List.getElem?_append_left (v ▸ count_less c), rfl]
      obtain rfl : t = σ.2.2.length := by have := (List.getElem?_eq_some_iff.1 c).1; simp at this; omega
      obtain rfl : p = true := by simpa using c
      rw [List.take_left' rfl, ← v, ← u]; simp
    have n : (S.turns.next σ b.mode).2.2 = σ.2.2 ++ [(S.turns.pass σ b.mode).isLeft] := rfl
    have t := told σ b
    simp only [World.at, Layer.world, Wrap.on, Program.layer, before]
    revert n t; cases S.turns.pass σ b.mode <;> intro n t
    · simp only [Sum.elim_inl, t _ rfl, Ride.run_map, PMF.map_comp]
      exact .maps fun z _ => ⟨rfl, rfl, n ▸ step true _⟩
    · refine .pure ⟨Prod.ext rfl (Prod.ext rfl ?_), rfl, n ▸ step false _⟩
      dsimp only; conv_lhs => rw [← List.zipIdx_map_fst 0 b.corrupted, List.map_map]
      rfl
  · rintro _ _ _ ⟨σ, s, l⟩ ⟨_, l'⟩ t a ⟨rfl, u, v, w⟩
    have k : ∀ i ∈ S.turns.place σ t, l[i]? = l'[t]? := w t
    simp only [World.at, Layer.world, Wrap.on, Program.layer, before]
    revert k; cases S.turns.place σ t <;> intro k
    · cases l'[t]? <;> exact .pure ⟨rfl, rfl, u, v, w⟩
    simp only [Option.elim_some, k _ rfl]
    cases l'[t]?; · exact .pure ⟨rfl, rfl, u, v, w⟩
    simp only [Option.elim_some, Ride.run_map, PMF.map_comp]
    exact .maps fun _ _ => ⟨rfl, rfl, u, v, w⟩
  refine .of ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) (.both fun _ _ => .pure ⟨rfl, rfl, rfl, rfl, rfl, nofun⟩)
def drawn {i} (e : {e // S.site e = i}) (f : ∀ e, (S.life e).types.Randomness) : (S.node i).T.Randomness × (S.node i).later.Fresh := e.2 ▸ (L.first e (f e), L.fresh e (f e))
def stepAt (f : ∀ e, (S.life e).types.Randomness) (σ : (S.service x).State) (m : (nodes S.node).Mode) (l : List ClientRequest) : RA ((nodes S.node).BatchFile × (ℕ → (nodes S.node).Package) × (S.service x).State) :=
  (turnAt _ (x m.1) (fun k => .done (drawn L (S.find m.1 k) f).2) (σ.1 m.1) m.2 l).bind fun z => .done (z.1, z.2.1, update σ.1 _ z.2.2, σ.2 ++ [m.1])
omit L in
theorem part_all {n} {M : Fin n → Type} {s : ∀ i, Service ((Ride.Linked Unit Report).moded (M i))} {T : ∀ i, (s i).State → _} {a : ∀ i, (s i).State → _} (k : ∀ i σ t, (s i).part σ t () = .done (look (T i σ) (a i σ) t, σ)) (σ t) :
    (Service.all s).part σ t () = .done (σ.2[t]?.bind fun i => look (T i (σ.1 i)) (a i (σ.1 i)) ((σ.2.take t).count i), σ) := by
  simp only [Service.all]; cases σ.2[t]?; · rfl
  simp only [Option.elim_some, k, RandomizedOracleAlgorithm.bind, update_eq_self]; rfl
theorem drawn_ahead (h sched A n v σ g) : ((S.service x).world.steps sched A n v σ).run h = ((each fun e => (S.life e).honest.sample).run h).bind fun f =>
    (({ S.service x with batch := stepAt L (mix (fun e => S.number e ≤ (σ.1 (S.site e)).1.count .link) g f) } : Service _).world.steps sched A n v σ).run h := by
  refine ahead _ (S.service x) (stepAt L) (fun σ e => S.number e ≤ (σ.1 (S.site e)).1.count .link) (fun σ ⟨i, m⟩ l => ?_) (fun σ t a z m => ?_) sched A n v σ g; swap
  · erw [part_all (s := fun i => (S.node i).service (x i)) (T := fun _ σ => σ.1) (a := fun _ σ => σ.2.2.2) fun _ _ _ => Node.part_eq ..] at m; cases (PMF.mem_support_pure_iff ..).1 m; rfl
  have up (z : ((S.node i).service (x i)).State) (e) : (update σ.1 i z (S.site e)).1 = if S.site e = i then z.1 else (σ.1 (S.site e)).1 := by
    split; exacts [by subst i; rw [update_self], by rw [update_of_ne ‹_›]]
  have same (z : ((S.node i).service (x i)).State) (u : z.1.count .link = (σ.1 i).1.count .link) : (fun e => S.number e ≤ (update σ.1 i z (S.site e)).1.count .link) = fun e => S.number e ≤ (σ.1 (S.site e)).1.count .link :=
    funext fun e => by rw [up]; split; exacts [by subst i; rw [u], rfl]
  simp only [service, together, Service.all, turn_eq, stepAt, turnAt]
  split; swap; · exact .inl ⟨fun _ => rfl, fun z m => by cases (PMF.mem_support_pure_iff ..).1 m; exact same _ (by simp)⟩
  obtain _ | m := m; swap
  · exact .inl ⟨fun _ => rfl, fun z m => by obtain ⟨_, u, rfl⟩ := mem_map_run m; obtain ⟨_, -, rfl⟩ := mem_map_run u; exact same _ (by simp)⟩
  have c := L.counts i _ ‹_›
  simp only [Option.elim]
  generalize found : S.find i _ = e at c; obtain ⟨e, rfl⟩ := e
  refine .inr ⟨e, fun r => let k := (σ.1 (S.site e)).1.count .link + 1; (some (.inr ((renewal _ (x _) (σ.1 _).2.2.1 k (L.fresh e r)).evaluate h).2), fun _ => none,
    update σ.1 _ ((σ.1 (S.site e)).1 ++ [.link], some (k, L.fresh e r), (σ.1 _).2.2), σ.2 ++ [S.site e]), by dsimp only at c; omega, ?_, fun f => ?_, fun r => funext fun e' => ?_⟩
  · rw [Ride.run_map, Ride.run_bind, ((L.each e).2.2 h).1.2, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => (congrArg _ (step_map ..)).trans (PMF.pure_map ..))
  · exact (Ride.run_map ..).trans ((congrArg _ (step_map ..)).trans (PMF.pure_map ..))
  rw [up]; split; swap; · simp [show e' ≠ e by rintro rfl; contradiction]
  rename_i u
  have : S.number e' = (σ.1 (S.site e)).1.count .link + 1 ↔ e' = e := ⟨fun k => by rw [← L.only e', k]; exact (by generalize S.site e' = j at u; subst u; rw [found]), fun k => k ▸ c⟩
  rw [← this, u]; simp; omega
theorem real_below : let c := plainly (S.toKits.service y); Below (S.service x).world ((S.turns.on c).world (S.turns.begin c (S.toKits.service y).start)) limits 0 := fun run E => prob_le fun h => Lift.event (E := E) <| by
  let D := (each fun e => (S.life e).honest.sample).run h
  let kept μ (f : ∀ e, _) e := ((S.life e).made (y e) (μ ∘ S.of e) (f e)).evaluate h
  let pub μ f e := ((kept μ f e).2.1.commitment, (kept μ f e).files)
  let σ₀ μ f : (S.service x).State := (fun i => ([], none, S.write i μ (drawn L (S.find i 0) f).1, []), [])
  let rest (s : Service (nodes S.node)) μ f := s.world.steps run.scheduler (run.adversary default fun i => pub μ f (S.find i 0)) run.batchCount { commitment := default, published := fun i => pub μ f (S.find i 0) }
  have zero i := L.counts i 0 (Nat.zero_le _)
  refine .of (a' := (S.masters.run h).bind fun μ => D.bind fun f => (rest { S.service x with batch := stepAt L f } μ f (σ₀ μ f)).run h) ?_
    (b' := (S.masters.run h).bind fun μ => D.bind fun f => (((S.turns.on (plainly (S.toKits.service y))).world (S.turns.begin _ (S.toKits.service y).start)).steps run.scheduler (run.adversary default fun i => pub μ f (S.find i 0)) run.batchCount
      { commitment := default, published := fun i => pub μ f (S.find i 0) } ((pub μ f, fun _ => [], []), fun e => (kept μ f e, [], none, f e, []), [])).run h) ?_ (.both fun μ _ => .both fun f _ => ?_)
  · refine ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans (congrArg _ (funext fun μ => ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans ?_))
    let one i (e : {e // S.site e = i}) r : _ × _ × ((S.node i).service (x i)).State := let k := ((S.life e).made (y e) (μ ∘ S.of e) r).evaluate h; (k.2.1.commitment, k.files, [], none, S.write i μ (e.2 ▸ L.first e r), [])
    rw [each_map (h := h) (f := fun i => (S.life (S.find i 0)).honest.sample) (fun i => one i (S.find i 0)) fun i => ?_, ← each_sub (fun e => (S.life e).honest.sample) _ fun i j e => (S.find i 0).2.symm.trans ((congrArg S.site e).trans (S.find j 0).2)]
    · conv_rhs => rw [show D = _ from (each_mix _ fun e => S.number e ≤ 0).symm]
      simp only [PMF.bind_map, PMF.bind_bind, comp_def]
      refine congrArg _ (funext fun g => (drawn_ahead L h _ _ _ _ _ g).trans (congrArg _ (funext fun f => ?_)))
      have u i : mix (fun e => S.number e ≤ 0) g f (S.find i 0) = g (S.find i 0) := if_pos (zero i).le
      have v i : (drawn L (S.find i 0) (mix (fun e => S.number e ≤ 0) g f)).1 = (S.find i 0).2 ▸ L.first _ (g (S.find i 0)) := by
        rw [← u]; generalize S.find i 0 = e; obtain ⟨e, rfl⟩ := e; rfl
      simp only [rest, pub, kept, σ₀, u, v]; rfl
    have := zero i
    generalize S.find i 0 = e at this ⊢; obtain ⟨e, rfl⟩ := e
    simp only [outset]; rw [Ride.run_bind, ((L.each e).2.2 h).1.1, PMF.bind_map]
    exact congrArg _ (funext fun r => (step_map ..).trans (by rw [((((L.each e).2.2 h).2 μ r).1 this).1]; rfl))
  · refine ((congrArg (RandomizedOracleAlgorithm.run h) ((Ride.assoc ..).trans (Ride.assoc ..))).trans (Ride.run_bind ..)).trans (congrArg _ (funext fun μ => ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans ?_))
    refine (congrArg (PMF.bind · _) (each_map (h := h) (f := fun e => (S.life e).honest.sample) (fun e r => let k := ((S.life e).made (y e) (μ ∘ S.of e) r).evaluate h; (k.2.1.commitment, k.files, k, [], none, r, [])) fun e => ?_)).trans (PMF.bind_map ..)
    exact (congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans ((Ride.run_bind ..).trans (congrArg _ (funext fun r => (congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (step_map ..))))
  simp only [rest, World.steps_at]
  let since (l : List Served) := (l.reverse.takeWhile (· ≠ .link)).count .batch
  let R (σ : (S.service x).State) (σ' : S.turns.State × (S.toKits.service y).State) : Prop := ∃ T : List (Option _), σ'.1 = (pub μ f, fun i => (σ.1 i).1, T.map (·.isSome)) ∧ Answers σ.2 (fun i => (σ.1 i).1) (fun i => (σ.1 i).2.2.2) T ∧
    Answers σ'.2.2 (fun e => (σ'.2.1 e).2.1) (fun e => (σ'.2.1 e).2.2.2.2) (T.filter (·.isSome)) ∧
    (∀ i, let s := σ.1 i; let k := s.1.count .link; k ≤ (S.node i).budget.links ∧ s.2.2.1 = ((σ₀ μ f).1 i).2.2.1 ∧ s.2.1 = if k = 0 then none else some (k, (drawn L (S.find i k) f).2)) ∧
    ∀ e, let s := σ'.2.1 e; let t := (σ.1 (S.site e)).1; (s.1 = kept μ f e ∧ s.2.2.2.1 = f e) ∧ (S.number e = t.count .link → since s.2.1 = since t) ∧ (t.count .link < S.number e → s.2.1 = [])
  refine Along.steps (ok := fun _ => True) (W := ({ S.service x with batch := stepAt L f } : Service _).world.at h) (W' := ((S.turns.on (plainly (S.toKits.service y))).world (S.turns.begin _ (S.toKits.service y).start)).at h) (R := fun _ _ _ => R) ⟨fun _ => rfl, fun _ _ _ _ _ _ r => .pure ⟨rfl, r⟩, ?_, ?_⟩ (fun _ _ _ => trivial) _ _ _ _ _ _ _ _ _ (run.bounded ..)
    ⟨[], rfl, ⟨⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, fun _ => rfl⟩, ⟨⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, fun _ => rfl⟩, fun _ => ⟨Nat.zero_le _, rfl, rfl⟩, fun _ => ⟨⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩⟩; swap
  · rintro _ _ _ σ ⟨_, τ⟩ t ⟨⟩ ⟨T, rfl, a, b, r⟩
    refine .of (congrArg (RandomizedOracleAlgorithm.run h) (part_all (s := fun i => (S.node i).service (x i)) (T := fun _ σ => σ.1) (a := fun _ σ => σ.2.2.2) (fun _ _ _ => Node.part_eq ..) σ t)) (b' := PMF.pure (T[t]?.join, _, τ)) ?_ (.pure ⟨a.2 t, T, rfl, a, b, r⟩)
    rw [← placed_at]
    show RandomizedOracleAlgorithm.run h ((placed (T.map (·.isSome)) t).elim _ _) = _
    cases placed _ t; · rfl
    exact (congrArg (fun a : RA _ => (a.bind _).run h) (part_all (s := fun e => (S.life e).service (y e) (S.life e).any) (T := fun _ σ => σ.2.1) (a := fun _ σ => σ.2.2.2.2) (fun _ _ _ => by simp only [Life.service, Node.part_eq]; rfl) τ _)).trans (congrArg (PMF.pure <| Prod.mk · _) (b.2 _))
  rintro _ _ _ ⟨σ, who⟩ ⟨_, τ, who'⟩ ⟨⟨i, m⟩, l⟩ - ⟨T, rfl, a, b, c, d⟩
  dsimp only at a b c d
  have turns (z : ((S.node i).service (x i)).State) : update (fun i => (σ i).1) i z.1 = fun j => (update σ i z j).1 := funext fun j => (apply_update (fun _ s => s.1) σ i z j).symm
  have push {s o} (z : ((S.node i).service (x i)).State) (u v w) : Answers _ (fun j => (update σ i z j).1) (fun j => (update σ i z j).2.2.2) _ :=
    a.push (i := i) (s := s) (o := o) u (by simp only [update_self]; exact ⟨v, w⟩) fun j ne => by simp only [update_of_ne ne, and_self]
  have shown (p : (nodes S.node).Package) : ((l.zipIdx.filter (·.1.2)).map fun z => (z.1.1, p)) = (VerifiableInference.Batch.corrupted ⟨(⟨i, m⟩ : (nodes S.node).Mode), l⟩).map (·, p) := by rw [Ride.corrupted_eq _ fun _ => p, List.map_map, List.map_map]; rfl
  have site {z} (new) (j) := keep (σ := σ) (i := i) (z := z) (Q := fun i s => let k := s.1.count .link; k ≤ (S.node i).budget.links ∧ s.2.2.1 = ((σ₀ μ f).1 i).2.2.1 ∧ s.2.1 = if k = 0 then none else some (k, (drawn L (S.find i k) f).2)) (c j) fun _ => new
  have copy {z} e := keep (σ := σ) (i := i) (z := z) (Q := fun _ z => ((τ e).1 = kept μ f e ∧ (τ e).2.2.2.1 = f e) ∧ (S.number e = z.1.count .link → since (τ e).2.1 = since z.1) ∧ (z.1.count .link < S.number e → (τ e).2.1 = [])) (d e)
  simp only [World.at, Service.world, Layer.world, Wrap.on, Sites.turns, stepAt, turnAt, bind, pure]
  by_cases yes : (S.node i).budget.Allows (σ i).1 m <;> simp only [yes, if_true, if_false]; swap
  · refine .pure ⟨congrArg (_, _, ·) (shown _), T ++ [none], Prod.ext rfl (Prod.ext (turns (_, (σ i).2)) (Eq.symm (by exact List.map_append))), push _ (by simp) rfl (List.append_nil _).symm, by simpa using b, site (by simpa using c i), fun e => ?_⟩
    exact copy e (by simp [since])
  obtain _ | m := m <;> simp only [Option.elim]
  · have n := L.counts i _ yes
    refine .of ((Ride.run_map ..).trans ((congrArg _ ((Ride.run_map ..).trans ((congrArg _ (step_map ..)).trans (PMF.pure_map ..)))).trans (PMF.pure_map ..))) rfl
      (.pure ⟨Prod.ext rfl (Prod.ext (congrArg (some <| Sum.inr ·) ?_) (shown _)), T ++ [none], Prod.ext rfl (Prod.ext (turns (_, _, (σ i).2.2)) (Eq.symm (by exact List.map_append))), push _ (by simp) rfl (List.append_nil _).symm, by simpa using b,
        site (by simpa using ⟨yes, (c i).2.1⟩), fun e => ?_⟩)
    · rw [(c i).2.1]; simp only [σ₀]
      generalize (drawn L (S.find i 0) f).1 = ρ; generalize S.find i _ = e at n ⊢; obtain ⟨e, rfl⟩ := e
      rw [show _ + 1 = _ from n.symm]; exact ((((L.each e).2.2 h).2 μ (f e)).2 (n ▸ Nat.succ_ne_zero _) ρ).1
    exact copy e fun k => ⟨k.1, fun u => by rw [k.2.2 (by simp at u; omega)]; simp [since], fun u => k.2.2 (by simp at u; omega)⟩
  have n := L.counts i _ (c i).1; obtain ⟨few, ρ, now⟩ := c i
  generalize found : S.find i _ = e at n now ⊢; obtain ⟨e, rfl⟩ := e
  obtain ⟨⟨u, v⟩, w, -⟩ := d e
  have same : (once _ (x _) (σ _).2.1 (σ _).2.2.1 m (l.map (·.1))).run h = ((S.life e).once (y e) ((τ e).2.2.2.1, (τ e).1) (S.mode e m) (l.map (·.1))).run h := by
    have k := ((L.each e).2.2 h).2 μ (f e)
    rw [u, v, ρ, now, ← n]; simp only [σ₀]; split; swap; · exact (k.2 ‹_› _).2 ..
    rw [show S.find _ 0 = ⟨e, rfl⟩ by rw [← found, ← n]; congr 1; exact Eq.symm ‹_›]; exact (k.1 ‹_›).2 ..
  simp only [Sum.elim_inl, plainly, Service.world, Kits.service, together, Service.all, into, bind, pure]
  rw [Life.turn_eq _ _ _ _ _ _ ((w n).trans_lt (lt_of_lt_of_eq yes (L.each e).1.symm))]
  simp only [Ride.run_map, PMF.map_comp, same]; erw [Ride.run_map, PMF.map_comp]
  refine .maps fun z _ => ⟨rfl, T ++ [some z.2.2], Prod.ext rfl (Prod.ext (turns (_, _, _, _)) (Eq.symm (by exact List.map_append))), push _ (by simp) rfl rfl, ?_, site (by simpa using c _), fun e' => ?_⟩
  · rw [List.filter_append]
    exact b.push (i := e) (s := .batch) (o := some z.2.2) (by simp) (by simp) fun j ne => by simp only [comp_apply, update_of_ne ne, and_self]
  by_cases o : e' = e
  · subst o; simp only [comp_apply, update_self]
    exact ⟨⟨u, v⟩, fun _ => by simpa [since] using w n, fun k => absurd k (by simp [n])⟩
  simp only [comp_apply, update_of_ne o]
  by_cases s : S.site e' = S.site e; swap; · rw [update_of_ne s]; exact d e'
  have k := d e'; have one := L.only e'
  generalize S.site e' = j at s k one; subst s; rw [update_self]
  exact ⟨k.1, fun q => absurd (one.symm.trans (by rw [q]; simp [found])) o, by simpa using k.2.2⟩
variable {b q p ε} (near : Below (S.toKits.service y).world (S.toKits.program.world (leakOfAll fun e => (S.life e).node.tells (y e))) (Limits.all (fun e => (S.life e).node.takes) b q p) ε)
include near
/-- **The services with links hide as their copies do.** -/
theorem hides : ZeroKnowledgeBy S.simulator (S.service x) (leakOfAll fun i => (S.node i).leak (x i)) (Limits.all (fun i => (S.node i).takes) b q p) ε := by
  rw [show (leakOfAll fun i => (S.node i).leak (x i)) = fun b => PMF.pure (leakOfAll (fun i => (S.node i).tells (x i)) b) from funext fun b => congrFun (Node.leak_eq ..) _]
  have := ((real_below L).trans (Wrap.near (w := S.turns) (c := plainly (S.toKits.service y)) (cost := 0) (admits' := fun m => (S.node m.1).takes m.2) (seen := fun σ _ => σ.2.2.count true) (fun σ m _ => ?_) (fun _ _ _ _ _ e => ?_) near.near
    (fun _ _ _ => trivial) (fun _ => rfl) ⟨nofun, fun σ ⟨i, m⟩ _ l u k => ?_⟩)).trans (feigned_below L)
  · rw [zero_add, add_zero] at this; exact remembered fun run => Program.lazy _ _ run ▸ this.near run
  · show List.count true (_ ++ [(S.turns.pass σ m).isLeft]) = _; cases (S.turns.pass σ m).isLeft <;> simp
  · obtain ⟨m, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact count_less m
  simp only [turns] at u; split at u; swap; · cases u
  obtain _ | m := m <;> cases u
  generalize S.find i _ = e; obtain ⟨e, rfl⟩ := e
  exact ((L.each e).2.1 m).1 l k
omit L near
theorem quiet : S.masters.QueryBound 0 := Nat.mul_zero S.k ▸ qb_each fun _ _ => Twin2.quiet_bind (fun _ => qb_done (Twin2.drawBytes_quiet _) _) _ (Twin2.drawList_quiet ..)
theorem service_asks {a} (good : ∀ i, ∃ V f b z o, Nonempty (((S.node i).narrow V f).Good b z o a)) : (S.service x).AsksAtMost (S.m * a) a 0 := by
  choose _ _ _ _ _ g using good
  have k i := And.intro (g i).some.form.draws.1 (And.intro (fun r => ((g i).some.turn.2 (x i) r).1.1) (Node.service_asks (g i).some (x i)).2)
  refine ⟨fun _ => True, Nat.zero_add (S.m * a) ▸ ManyProofsKit.qb_bind quiet fun _ => qb_done (qb_each fun i => Nat.zero_add a ▸ ManyProofsKit.qb_bind (k i).1 fun _ => qb_done
    (FewAlg.queryBound (Q := Any) (Counted.step (m := DA) ((k i).2.1 _) (fun _ _ => Counted.done trivial) le_rfl)) _) _, KL.always_true _, fun σ _ => ⟨fun _ _ => ⟨qb_done (((k _).2.2 _).1 ..) _, KL.always_true _⟩, fun t _ => ⟨?_, KL.always_true _⟩⟩⟩
  simp only [service, together, Service.all]; cases σ.2[t]?; exacts [trivial, qb_done (((k _).2.2 _).2 ..) _]
theorem program_asks {bounds sizes moves once asks} (good : S.Good bounds sizes moves once asks) : S.program.Asks (S.n * (9 * once + 14)) (turn sizes once asks) := by
  have k e := Life.program_asks (good.life e) (S.life e).any
  refine ⟨qb_done (Nat.zero_add (S.n * _) ▸ ManyProofsKit.qb_bind quiet fun _ => qb_done (qb_each fun e => qb_done (Life.begin_asks (good.life e) ..) _) _) _, fun σ => ⟨fun m _ _ => ?_, fun t _ _ => ?_⟩⟩ <;> simp only [program, before]
  · cases S.turns.pass σ.1 m; exacts [qb_done (qb_done ((k _ _).1 ..) _) _, trivial]
  cases S.turns.place σ.1 t; · trivial
  refine qb_done ?_ _; simp only [Kits.program, programs, Program.all]
  rename_i u; cases σ.2.2[u]?; exacts [trivial, qb_done ((k _ _).2 ..) _]
end Sites
end FlashProve.Compiler.Kits
