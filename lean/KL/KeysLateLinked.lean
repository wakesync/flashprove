-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysLateLinked.lean: KL/KeysLate with links. A safeguard is committed at the first batch that names it; if links were made before, it is linked at once; later links renew it with the others. -/
import KL.KeysLate
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Kits Function
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
variable {V Report : Type} (K : Keys V Report)
/-- A batch shows the first files of its safeguard; a link shows the files of the safeguards that are there. -/
abbrev joinFace : Interface := { K.lateFace with BatchFile := Posted × K.face.BatchFile }
abbrev Some : Type := Posted × (Fin K.n → Option Posted)
abbrev lateLinked : Interface := K.joinFace.withLinks K.Some
/-- The string, first and current commitments, and whether a link was made. -/
abbrev Both : Type := List Bytes × (K.model.Made × K.model.Made) × Bool × ∀ k, Option ((K.guard k).Made × (K.guard k).Made)
def beginBoth (x : K.Secrets) : RA K.Both := (K.beginLate x).bind fun y => .done (y.1, (y.2.1, y.2.1), false, fun _ => none)
variable {K} (R : K.Links) (budget : LinkBudget) (x : K.Secrets)
def Both.shown (y : K.Both) : K.Some := (posted y.2.1.2.2, fun k => (y.2.2.2 k).map (posted ·.2.2))
namespace Links
def joined (y : K.Both) (k : Fin K.n) : RA ((K.guard k).Made × (K.guard k).Made) := (y.2.2.2 k).elim (((K.guard k).make K.trees K.leaves (x.2 k)).bind fun g =>
  (bif y.2.2.1 then (R.guard k).relink K.trees K.leaves (x.2 k) g else .done g).bind fun g' => .done (g, g')) .done
def called (y : K.Both) (k : Fin K.n) : RA (Posted × K.Kept × K.Both) := (R.joined x y k).bind fun g =>
  .done (posted g.1.2, (y.1, y.2.1.2, update (fun _ => Classical.arbitrary _) k g.2), y.1, y.2.1, y.2.2.1, update y.2.2.2 k (some g))
def renewedOne (y : K.Both) (k : Fin K.n) : RA (Option ((K.guard k).Made × (K.guard k).Made)) := (y.2.2.2 k).elim (.done none) fun g => ((R.guard k).relink K.trees K.leaves (x.2 k) g.1).bind fun g' => .done (some (g.1, g'))
def renewAll (y : K.Both) : RA K.Both := (R.model.relink K.trees K.leaves x.1 y.2.1.1).bind fun a => (each (R.renewedOne x y)).bind fun b => .done (y.1, (y.2.1.1, a), true, b)
def lateLinking : LinkingService K.joinFace K.Some where
  State := K.Both × List (ProofFiles × List Bytes × List Report)
  start := (K.beginBoth x).bind fun y => .done (y.2.1.1.2.commitment, posted y.2.1.1.2, y, [])
  batch s m requests := (R.called x s.1 m.1).bind fun u => ((K.service x).batch (u.2.1, s.2) m requests).bind fun z => .done ((u.1, z.1), z.2.1, u.2.2, z.2.2.2)
  part s t _ := .done (s.2[t]?, s)
  link s _ := (R.renewAll x s.1).bind fun y => .done (y.shown, y, s.2)
/-- **The service with links whose safeguards come later.** -/
abbrev lateService : Service K.lateLinked := (R.lateLinking x).within budget
def lateProgram (z : K.Secrets) : Program K.lateLinked (Option (List Bool × List ℕ)) (Option (List Report)) where
  State := List Served × K.Both × K.Drafts
  laid σ := σ.2.2.1
  start := (K.beginBoth z).bind fun y => .done (y.2.1.1.2.commitment, posted y.2.1.1.2, [], y, fun _ => none, [])
  batch σ move requests told := if budget.Allows σ.1 move then match move, told with
      | some m, some told => (R.called z σ.2.1 m.1).bind fun u => ((K.program z).batch (u.2.1, σ.2.2) m requests told).bind fun v => .done (some (.inl (u.1, v.1)), fun i => some (v.2.1 i), σ.1 ++ [.batch], u.2.2, v.2.2.2)
      | _, _ => (R.renewAll z σ.2.1).bind fun y => .done (some (.inr y.shown), fun _ => none, σ.1 ++ [.link], y, σ.2.2)
    else .done (none, fun _ => none, σ.1 ++ [.refused], σ.2)
  part σ t _ told := match batchAt σ.1 t, told with
    | some i, some told => (K.opening σ.2.2 i told).bind fun u => .done (u.1, σ.1, σ.2.1, u.2)
    | _, _ => .done (none, σ)
abbrev lateSimulator := (R.lateProgram budget K.blank).simulator
end Links

/-! ## A party that holds the posts back -/
variable (K) in
abbrev Held : Type := (Fin K.n → Posted) × (Fin K.n → Bool)
def Held.seen (σ : K.Held) (y : Shown K.linked) : Shown K.lateLinked × K.Held := match y.2.1, y.1 with
  | some (.inl f), some m => ((y.1, some (.inl (σ.1 m.1, f)), y.2.2), σ.1, update σ.2 m.1 true)
  | some (.inr l), _ => ((y.1, some (.inr (l.1, fun k => bif σ.2 k then some (l.2 k) else none)), y.2.2), σ)
  | _, _ => ((y.1, none, y.2.2), σ)
variable (K) in
def holding : Veil K.linked K.lateLinked where
  State := K.Held
  start c p := .done (c, p.1, p.2, fun _ => false)
  laid _ _ := none
  name _ := id
  call _ b := some b
  batch σ b o := .done (o.elim ((b.mode, none, []), σ) σ.seen)
  ask _ t a := some (t, a)
  part σ _ _ p := .done (p, σ)
def heldWorld (c : Star.Layer K.linked) (a : RA (Commitment × K.linked.Published × c.State)) : World RA K.lateLinked where
  State := K.Held × c.State
  start := a.bind fun s => .done (s.1, s.2.1.1, (s.2.1.2, fun _ => false), s.2.2)
  draw b := .sample b .done
  query σ y := Star.ask (c.laid σ.2 y) y σ
  batch σ b := (c.batch σ.2 b).bind fun y => .done ((σ.1.seen y.1).1, (σ.1.seen y.1).2, y.2)
  part σ t x := (c.part σ.2 t x).bind fun y => .done (y.1, σ.1, y.2)
variable {h : Hash}
theorem each_then : ∀ {n} {α β γ : Fin n → Type} (p : ∀ i, RA (α i)) (q : ∀ i, α i → RA (β i)) (φ : ∀ i, α i → β i → γ i),
    (each fun i => (p i).bind fun a => (q i a).bind fun b => .done (φ i a b)).run h = ((each p).run h).bind fun a => ((each fun i => q i (a i)).run h).map fun b i => φ i (a i) (b i)
  | 0, _, _, _, _, _, _ => Eq.symm ((PMF.pure_bind ..).trans ((PMF.pure_map ..).trans (congrArg PMF.pure (funext finZeroElim))))
  | n + 1, _, _, _, p, q, φ => by
    simp only [run_each, each_then (fun i => p i.succ) (fun i => q i.succ) fun i => φ i.succ, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.map, PMF.bind_bind, PMF.pure_bind, comp_def, Fin.cons_zero, Fin.cons_succ]
    exact congrArg _ (funext fun a => (PMF.bind_comm ..).trans (congrArg _ (funext fun u => congrArg _ (funext fun b => congrArg _ (funext fun v => congrArg PMF.pure (funext (Fin.cases rfl fun _ => rfl)))))))
def Links.fill (h : Hash) (y : K.Both) : PMF (K.Kept × K.Kept) := ((each (R.joined x y)).run h).map fun g => ((y.1, y.2.1.1, fun k => (g k).1), y.1, y.2.1.2, fun k => (g k).2)
def Both.held (y : K.Both) (κ : K.Kept × K.Kept) : K.Held := (κ.1.shown.2.2, fun k => (y.2.2.2 k).isSome)
theorem renew_fill (y : K.Both) : (((R.renewAll x y).run h).bind fun y' => (R.fill x h y').map fun κ => (y'.shown, y'.held κ, κ)) =
    (R.fill x h y).bind fun κ => ((R.relink x κ.1).run h).map fun z => ((z.shown.2.1, fun k => bif (y.2.2.2 k).isSome then some (z.shown.2.2 k) else none), y.held κ, κ.1, z) := by
  let out (a : K.model.Made) (g : ∀ k, (Option Posted × Bool) × (K.guard k).Made × (K.guard k).Made) : K.Some × K.Held × K.Kept × K.Kept :=
    ((posted a.2, fun k => (g k).1.1), (fun k => posted (g k).2.1.2, fun k => (g k).1.2), (y.1, y.2.1.1, fun k => (g k).2.1), y.1, a, fun k => (g k).2.2)
  have one k : ((R.renewedOne x y k).bind fun b => (b.elim (((K.guard k).make K.trees K.leaves (x.2 k)).bind fun g => ((R.guard k).relink K.trees K.leaves (x.2 k) g).bind fun g' => .done (g, g')) .done).bind fun g => .done ((b.map (posted ·.2.2), b.isSome), g)).run h =
      (((R.joined x y k).bind fun g => ((R.guard k).relink K.trees K.leaves (x.2 k) g.1).bind fun g' => .done ((bif (y.2.2.2 k).isSome then some (posted g'.2) else none, (y.2.2.2 k).isSome), g.1, g')).run h).map id := by
    simp only [Links.renewedOne, Links.joined, PMF.map_id]
    cases y.2.2.2 k <;> simp only [Option.elim, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.bind_const] <;> rfl
  have all := each_map (fun _ => id) one
  rw [each_then, each_then] at all
  refine .trans (b := ((R.model.relink K.trees K.leaves x.1 y.2.1.1).run h).bind fun a => PMF.map (out a) _) ?_ ((congrArg _ (funext fun a => congrArg (PMF.map (out a)) all)).trans ?_)
  · simp only [Links.renewAll, Links.fill, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.map_comp]; rfl
  · simp only [Links.relink, Links.fill, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_map, PMF.map_bind, PMF.map_comp, PMF.pure_map, comp_def]
    exact PMF.bind_comm ..
section
variable {A T S S' : Type} (put : K.Held → K.Kept × K.Kept → T → S) (put' : K.Both → T → S') {Φ : S' → PMF S} (e : ∀ y r, Φ (put' y r) = (R.fill x h y).map fun κ => put (y.held κ) κ r) (y : K.Both) (r : T)
include e
theorem both_blind (ν : PMF (A × T)) {a b} (u : a = ν.map fun q => (q.1, put' y q.2)) (v : ∀ σ κ, b (put σ κ r) = ν.map fun q => (q.1, put σ κ q.2)) : Completes Φ (put' y r) a b := by
  simp only [Completes, u, e, PMF.bind_map, comp_def, v, PMF.map_comp]
  exact PMF.bind_comm ..
theorem both_called {B : Type} (k) (ν : K.Kept → PMF (B × T)) (f : Posted → B → A) {a b} (u : a = ((R.called x y k).run h).bind fun c => (ν c.2.1).map fun q => (f c.1 q.1, put' c.2.2 q.2))
    (v : ∀ σ κ, b (put σ κ r) = (ν κ.2).map fun q => (f (σ.1 k) q.1, put (σ.1, update σ.2 k true) κ q.2))
    (only : ∀ g g' : ∀ j, (K.guard j).Made, g k = g' k → ν (y.1, y.2.1.2, g) = ν (y.1, y.2.1.2, g')) : Completes Φ (put' y r) a b := by
  have one g : (each (R.joined x (y.1, y.2.1, y.2.2.1, update y.2.2.2 k (some g)))).run h = ((each (R.joined x y)).run h).map (update · k g) :=
    (each_first (g := R.joined x y) k fun i n => by simp only [Links.joined, update_of_ne n]).trans (by simp only [Links.joined, update_self, Option.elim]; exact PMF.pure_bind ..)
  simp only [Completes, u, Links.called, run_map, e, Links.fill, one, PMF.bind_map, comp_def, v, PMF.map_comp, PMF.bind_bind]
  conv_rhs => rw [each_first (g := R.joined x y) k fun _ _ => rfl]
  simp only [PMF.bind_bind, PMF.bind_map, comp_def]
  refine congrArg _ (funext fun g => (PMF.bind_comm ..).trans (congrArg _ (funext fun o => ?_)))
  rw [only (fun j => (update o k g j).2) (update (fun _ => Classical.arbitrary _) k g.2) (by simp)]
  have : (fun j => (update y.2.2.2 k (some g) j).isSome) = update (fun j => (y.2.2.2 j).isSome) k true := funext fun j => by by_cases c : j = k; exacts [by subst c; simp, by simp [c]]
  simp only [Both.held, Kept.shown, update_self, this]; rfl
theorem both_linked (f : K.Some → A) (r') {a b} (u : a = ((R.renewAll x y).run h).map fun y' => (f y'.shown, put' y' r'))
    (v : ∀ σ κ, b (put σ κ r) = ((R.relink x κ.1).run h).map fun z => (f (z.shown.2.1, fun k => bif σ.2 k then some (z.shown.2.2 k) else none), put σ (κ.1, z) r')) : Completes Φ (put' y r) a b := by
  have := congrArg (PMF.map fun q => (f q.1, put q.2.1 q.2.2 r')) (renew_fill R x (h := h) y)
  simp only [PMF.map_bind, PMF.map_comp, comp_def] at this
  simp only [Completes, u, e, PMF.bind_map, comp_def, v, PMF.map_comp]; exact this
end
theorem completedBoth {W W' : World RA K.lateLinked} {T : Type} (put : K.Held → K.Kept × K.Kept → T → W.State) (put' : K.Both → T → W'.State) (Φ : W'.State → PMF W.State) (r : T) (e : ∀ y r, Φ (put' y r) = (R.fill x h y).map fun κ => put (y.held κ) κ r)
    (draw : ∀ b, W'.draw b = W.draw b) (start : W.start.run h = ((K.begin x).run h).map fun y => (y.shown.1, y.shown.2.1, put (y.shown.2.2, fun _ => false) (y, y) r))
    (start' : W'.start.run h = ((K.beginBoth x).run h).map fun y => (y.2.1.1.2.commitment, posted y.2.1.1.2, put' y r))
    (query : ∀ s y, Completes Φ s ((W'.query s y).run h) fun t => (W.query t y).run h) (batch : ∀ s b, Completes Φ s ((W'.batch s b).run h) fun t => (W.batch t b).run h)
    (part : ∀ s i a, Completes Φ s ((W'.part s i a).run h) fun t => (W.part t i a).run h) (sched D n) : (W'.experiment sched D n).run h = (W.experiment sched D n).run h := by
  simp only [World.experiment_at]
  show (W'.start.run h).bind _ = (W.start.run h).bind _
  rw [start, start', beginBoth, begin, beginLate]
  simp only [Ride.run_bind, run_step, PMF.pure_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.map_bind, PMF.pure_map]
  refine congrArg _ (funext fun a => (completed_steps (W := W.at h) (W' := W'.at h) (Φ := Φ) (fun b => by simp only [World.at, draw]) query batch part ..).trans ((congrArg (PMF.bind · _) (e ..)).trans ?_))
  erw [Links.fill, each_map (g := R.joined x (_, (a, a), false, fun _ => none)) (f := fun k => (K.guard k).make K.trees K.leaves (x.2 k)) (fun _ g => (g, g)) fun k => run_map .., PMF.map_comp, PMF.map_comp, PMF.bind_map]; rfl
theorem lateLinked_at (sched D n) : ((R.lateService budget x).world.experiment sched D n).run h = ((heldWorld (plainly (R.service budget x)) (R.service budget x).start).experiment sched D n).run h := by
  let put (σ : K.Held) (κ : K.Kept × K.Kept) (r : List Served × List (ProofFiles × List Bytes × List Report)) := (σ, r.1, κ.1, κ.2, r.2); let put' (y : K.Both) (r : List Served × List (ProofFiles × List Bytes × List Report)) := (r.1, y, r.2)
  refine completedBoth R x (W := heldWorld (plainly (R.service budget x)) (R.service budget x).start) (W' := (R.lateService budget x).world) put put' (fun s => (R.fill x h s.2.1).map fun κ => put (s.2.1.held κ) κ (s.1, s.2.2)) ([], []) (fun _ _ => rfl) (fun _ => rfl)
    ?_ ((run_map ..).trans ((congrArg _ (run_map ..)).trans (PMF.map_comp ..))) (fun s y => ?_) (fun ⟨t, y, l⟩ ⟨move, members⟩ => ?_) (fun ⟨t, y, l⟩ i a => ?_) sched D n
  · exact (run_map ..).trans ((congrArg _ ((run_map ..).trans ((congrArg _ (run_map ..)).trans (PMF.map_comp ..)))).trans (PMF.map_comp ..))
  · exact both_blind R x put put' (fun _ _ => rfl) s.2.1 (s.1, s.2.2) (.pure (h y, s.1, s.2.2)) (by rw [PMF.pure_map]; rfl) fun _ _ => by rw [PMF.pure_map]; rfl
  · let own (p : ℕ → Option K.face.Package) := (members.zipIdx.filter (·.1.2)).map fun u => (u.1.1, p u.2)
    by_cases ok : budget.Allows t move; swap
    · refine both_blind R x put put' (fun _ _ => rfl) y (t, l) (.pure ((move, none, own fun _ => none), t ++ [.refused], l)) ?_ fun _ _ => ?_ <;>
        simp only [put, heldWorld, plainly, Service.world, LinkingService.within, if_neg ok, Option.elim, bind, pure, PMF.pure_map] <;> cases move <;> rfl
    obtain _ | m := move
    · refine both_linked R x put put' (fun _ _ => rfl) y (t, l) (fun f => (none, some (.inr f), own fun _ => none)) (t ++ [.link], l) ?_ fun _ _ => ?_ <;>
        simp only [put, heldWorld, plainly, Service.world, LinkingService.within, Links.linking, Links.lateLinking, if_pos ok, Option.elim, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind] <;> rfl
    refine both_called R x put put' (fun _ _ => rfl) y (t, l) m.1 (fun κ => (((K.service x).batch (κ, l) m (members.map (·.1))).run h).map fun q => ((q.1, q.2.1), t ++ [.batch], q.2.2.2)) (fun p q => (some m, some (.inl (p, q.1)), own fun i => some (q.2 i))) ?_ (fun _ κ => ?_) fun g g' e => ?_
    · simp only [Service.world, LinkingService.within, Links.lateLinking, if_pos ok, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_comp]; rfl
    · simp only [put, heldWorld, plainly, Service.world, LinkingService.within, Links.linking, service, if_pos ok, Option.elim, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
    · simp only [service, prover, e, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  · refine both_blind R x put put' (fun _ _ => rfl) y (t, l) (.pure ((batchAt t i).bind (l[·]?), t, l)) ?_ fun _ _ => ?_ <;>
      simp only [put, heldWorld, plainly, Service.world, LinkingService.within, PMF.pure_map] <;> cases batchAt t i <;> rfl
theorem lateLinkedProgram_at (told sched D n) : let P := R.program budget x
    (((R.lateProgram budget x).world told).experiment sched D n).run h = ((heldWorld (P.layer told) (P.begin told)).experiment sched D n).run h := by
  intro P
  let put (σ : K.Held) (κ : K.Kept × K.Kept) (r : List Served × K.Drafts × List (Option (List Report))) := (σ, (r.1, κ.1, κ.2, r.2.1), r.2.2); let put' (y : K.Both) (r : List Served × K.Drafts × List (Option (List Report))) := ((r.1, y, r.2.1), r.2.2)
  refine completedBoth R x (W := heldWorld (P.layer told) (P.begin told)) (W' := (R.lateProgram budget x).world told) put put' (fun s => (R.fill x h s.1.2.1).map fun κ => put (s.1.2.1.held κ) κ (s.1.1, s.1.2.2, s.2)) ([], (fun _ => none, []), []) (fun _ _ => rfl) (fun _ => rfl)
    ?_ ((run_map ..).trans ((congrArg _ (run_map ..)).trans (PMF.map_comp ..))) (fun s y => ?_) (fun ⟨⟨t, y, d⟩, l⟩ b => ?_) (fun ⟨⟨t, y, d⟩, l⟩ i a => ?_) sched D n
  · simp only [P, heldWorld, Program.begin, Links.program, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  · exact both_blind R x put put' (fun _ _ => rfl) s.1.2.1 (s.1.1, s.1.2.2, s.2) (.pure ((s.1.2.2.1 y).getD (h y), s.1.1, s.1.2.2, s.2)) (by rw [PMF.pure_map]; exact run_ask ..) fun _ _ => by
      rw [PMF.pure_map]; exact run_ask ..
  · let own (p : ℕ → Option K.face.Package) := b.corrupted.zipIdx.map fun u => (u.1, p u.2)
    by_cases ok : budget.Allows t b.mode; swap
    · refine both_blind R x put put' (fun _ _ => rfl) y (t, d, l) (.pure ((b.mode, none, own fun _ => none), t ++ [.refused], d, l ++ [(told b).2])) ?_ fun _ _ => ?_ <;>
        simp only [put, P, heldWorld, Star.Layer.world, Program.layer, Links.program, Links.lateProgram, if_neg ok, Option.elim, PMF.pure_map] <;> cases b.mode <;> rfl
    have link (c : b.mode = none ∨ (told b).1 = none) := both_linked R x put put' (Φ := fun s => (R.fill x h s.1.2.1).map fun κ => put (s.1.2.1.held κ) κ (s.1.1, s.1.2.2, s.2)) (fun _ _ => rfl) y (t, d, l)
      (fun f => ((b.mode, some (.inr f), own fun _ => none) : Shown K.lateLinked)) (t ++ [.link], d, l ++ [(told b).2]) (a := (((R.lateProgram budget x).world told).batch ((t, y, d), l) b).run h) (b := fun s => ((heldWorld (P.layer told) (P.begin told)).batch s b).run h)
      (by simp only [Star.Layer.world, Program.layer, Links.lateProgram, if_pos ok]
          split; · simp_all
          simp only [Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl)
      fun _ _ => by
        simp only [put, P, heldWorld, Program.layer, Links.program, if_pos ok, Option.elim]
        split; · simp_all
        exact (run_map ..).trans ((congrArg _ ((run_map ..).trans ((congrArg _ (run_map ..)).trans (PMF.map_comp ..)))).trans (PMF.map_comp ..))
    obtain e | ⟨m, e⟩ := b.mode.eq_none_or_eq_some; · exact link (.inl e)
    obtain e' | ⟨w, e'⟩ := (told b).1.eq_none_or_eq_some; · exact link (.inr e')
    rw [e] at ok
    refine both_called R x put put' (fun _ _ => rfl) y (t, d, l) m.1 (fun κ => (((K.program x).batch (κ, d) m b.corrupted w).run h).map fun q => ((q.1, q.2.1), t ++ [.batch], q.2.2.2, l ++ [(told b).2])) (fun p q => (some m, some (.inl (p, q.1)), own fun i => some (q.2 i))) ?_ (fun _ κ => ?_) fun g g' e => ?_
    · simp only [Star.Layer.world, Program.layer, Links.lateProgram, e, e', if_pos ok, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_comp]; rfl
    · simp only [put, P, heldWorld, Program.layer, Links.program, program, e, e', if_pos ok, Option.elim, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
    · simp only [program, draft, prover, e, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  · refine both_blind R x put put' (fun _ _ => rfl) y (t, d, l) (l[i]?.elim (.pure (none, t, d, l)) fun o => match batchAt t i, o with
      | some j, some w => ((K.opening d j w).run h).map fun q => (q.1, t, q.2, l)
      | _, _ => .pure (none, t, d, l)) ?_ fun _ _ => ?_
    all_goals
      simp only [put, put', P, heldWorld, Star.Layer.world, Program.layer, Links.program, Links.lateProgram, program]
      rcases e : l[i]? with _ | _ | w <;> (try erw [e]) <;> cases batchAt t i <;>
        simp only [Option.elim, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_comp, PMF.pure_map] <;> rfl
variable {limits : Limits (Option K.Mode)} {ε : ℝ≥0∞}
theorem lateLinked_simulated {A B} {X : ServiceSimulator K.lateLinked A B} {leak} (k : (heldWorld (plainly (R.service budget x)) (R.service budget x).start).SimulatedBy X leak limits ε) :
    (R.lateService budget x).world.SimulatedBy X leak limits ε := fun run => le_of_eq_of_le (congrArg (statisticalDistance · _) (same_law fun _ => lateLinked_at R budget x ..)) (k run)
theorem simulated_lateLinked {s : Service K.linked} {told : Batch (Option K.Mode) → _} (k : s.world.SimulatedBy (R.simulator budget) (fun b => PMF.pure (told b)) limits ε) :
    (heldWorld (plainly s) s.start).SimulatedBy (R.lateSimulator budget) (fun b => PMF.pure (told b)) limits ε := fun run => by
  have near : s.world.Near ((R.program budget K.blank).world told) limits ε := fun run => by rw [Program.lazy]; exact k run
  rw [← Program.lazy, same_law fun _ => lateLinkedProgram_at R budget K.blank ..]
  exact (Veil.near (w := K.holding) (c := plainly s) (a := s.start) (asks := true) (cost := 0) (admits' := limits.admits)
    { start _ _ := trivial, batch _ _ _ := trivial, part _ _ _ _ := trivial, call _ _ k := ⟨fun _ => rfl, by rintro _ ⟨⟩; exact k⟩, ask := by rintro _ _ _ _ ⟨⟩; exact ⟨rfl, rfl⟩ } near).near run
/-- A turn as it is shown late, beside the turn with all posts. -/
def Beside (posts : Fin K.n → Posted) (a : Shown K.lateLinked) (w : Shown K.linked) : Prop := a.1 = w.1 ∧ a.2.2 = w.2.2 ∧ (∀ f, a.2.1 = some (.inl f) → w.2.1 = some (.inl f.2) ∧ ∀ m ∈ w.1, f.1 = posts m.1) ∧
  (∀ l, a.2.1 = some (.inr l) → ∃ l', w.2.1 = some (.inr l') ∧ l.1 = l'.1 ∧ ∀ k, ∀ p ∈ l.2 k, p = l'.2 k) ∧ (a.2.1 = none → w.2.1 = none ∨ w.1 = none)
def Partly (v : ServiceView K.lateLinked) (u : ServiceView K.linked) : Prop := (v.commitment, v.published, v.parts) = (u.commitment, u.published.1, u.parts) ∧ List.Forall₂ (Beside u.published.2) v.batches u.batches
theorem seen_beside (σ : K.Held) (y) : Beside σ.1 (σ.seen y).1 y ∧ (σ.seen y).2.1 = σ.1 := by
  have link (l : K.Files) k : ∀ p ∈ bif σ.2 k then some (l.2 k) else none, p = l.2 k := by cases σ.2 k <;> simp [eq_comm]
  obtain ⟨_ | m, _ | f | l, _⟩ := y <;> refine ⟨⟨rfl, rfl, ?_⟩, rfl⟩
  exacts [⟨nofun, nofun, fun _ => .inl rfl⟩, ⟨nofun, nofun, fun _ => .inr rfl⟩, ⟨nofun, by rintro _ ⟨⟩; exact ⟨l, rfl, rfl, link l⟩, nofun⟩, ⟨nofun, nofun, fun _ => .inl rfl⟩,
    ⟨by rintro _ ⟨⟩; exact ⟨rfl, by rintro _ ⟨⟩; rfl⟩, nofun, nofun⟩, ⟨nofun, by rintro _ ⟨⟩; exact ⟨l, rfl, rfl, link l⟩, nofun⟩]
def informed (σ : K.Held) : Adversary K.lateLinked → Adversary K.linked
  | .stop => .stop
  | .query x next => .query x fun d => informed σ (next d)
  | .sample b next => .sample b fun d => informed σ (next d)
  | .nextBatch next => .nextBatch fun y => informed (σ.seen y).2 (next (σ.seen y).1)
  | .askPart i a next => .askPart i a fun d => informed σ (next d)
theorem informed_bounded : ∀ (D : Adversary K.lateLinked) σ q p n, D.Bounded q p n → (informed σ D).Bounded q p n
  | .stop, _, _, _, _, _ => trivial
  | .query _ next, _, _, _, _, h => ⟨h.1, fun d => informed_bounded (next d) _ _ _ _ (h.2 d)⟩
  | .sample _ next, _, _, _, _, h => fun d => informed_bounded (next d) _ _ _ _ (h d)
  | .nextBatch next, _, _, _, _, h => fun _ => informed_bounded (next _) _ _ _ _ (h _)
  | .askPart _ _ next, _, _, _, _, h => ⟨h.1, h.2.1, fun d => informed_bounded (next d) _ _ _ _ (h.2.2 d)⟩
def walked (u : ServiceView K.linked) : List (Shown K.lateLinked) × K.Held := u.batches.foldl (fun a y => (a.1 ++ [(a.2.seen y).1], (a.2.seen y).2)) ([], u.published.2, fun _ => false)
def heldView (u : ServiceView K.linked) : ServiceView K.lateLinked := { u with published := u.published.1, batches := (walked u).1 }
theorem heldView_partly (u : ServiceView K.linked) : Partly (heldView u) u := by
  obtain ⟨c, p, l, _, _, _⟩ := u
  refine ⟨rfl, And.left (b := (walked ⟨c, p, l, [], [], []⟩).2.1 = p.2) ?_⟩
  simp only [heldView, walked]
  induction l using List.reverseRecOn with
  | nil => exact ⟨.nil, rfl⟩
  | append_singleton l y ih => rw [List.foldl_append]; exact ⟨List.rel_append ih.1 (.cons ((congrArg (Beside · _ y) ih.2).mp (seen_beside _ y).1) .nil), (seen_beside _ y).2.trans ih.2⟩
theorem held_steps (c : Star.Layer K.linked) (a sched) (D : Adversary K.lateLinked) : ∀ n u s, (heldWorld c a).steps sched D n (heldView u) ((walked u).2, s) =
    ((c.world a).steps (sched ∘ heldView) (informed (walked u).2 D) n u s).bind fun v => .done (heldView v) := by
  induction D with
  | «stop» => exact fun _ _ _ => rfl
  | sample _ _ ih => exact fun _ u _ => congrArg (RandomizedOracleAlgorithm.sample _) (funext fun d => ih d _ { u with randomSamples := u.randomSamples ++ [d.val] } _)
  | query y _ ih =>
    intro _ u s
    show (Star.ask (c.laid s y) y _).bind _ = ((Star.ask (c.laid s y) y _).bind _).bind _
    cases c.laid s y; exacts [congrArg (RandomizedOracleAlgorithm.query _) (funext fun d => ih d _ { u with queryLog := u.queryLog ++ [(y, d)] } _), ih _ _ { u with queryLog := u.queryLog ++ [(y, _)] } _]
  | askPart i x _ ih => exact fun _ u _ => (Ride.assoc ..).trans (Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun d => (ih d.1 _ { u with parts := u.parts ++ [(i, x, d.1)] } _).symm))))
  | nextBatch _ ih =>
    rintro (_ | n) u s; · rfl
    rw [informed, World.steps, World.steps, comp_apply]
    cases sched (heldView u); · rfl
    refine (Ride.assoc ..).trans (Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun d => ?_))))
    have := ih ((walked u).2.seen d.1).1 n { u with batches := u.batches ++ [d.1] } d.2
    simp only [heldView, walked, List.foldl_append, List.foldl_cons, List.foldl_nil] at this ⊢; exact this.symm
theorem holds_lateLinked {P} (k : HoldsInEveryRun (R.service budget x) limits P) : HoldsInEveryRun (R.lateService budget x) limits fun h v => ∃ u, Partly v u ∧ P h u := fun run h v m => by
  rw [lateLinked_at] at m
  obtain ⟨_, a₀, m⟩ := mem_bind m; obtain ⟨s, a, rfl⟩ := mem_map_run a₀
  obtain ⟨u, b, rfl⟩ := mem_map_run ((congrArg (fun z => v ∈ (z.run h).support) (held_steps (plainly (R.service budget x)) (R.service budget x).start run.scheduler (run.adversary s.1 s.2.1.1) run.batchCount { commitment := s.1, published := s.2.1 } s.2.2)).mp m)
  exact ⟨u, heldView_partly u, k ⟨run.scheduler ∘ heldView, fun c p => informed (p.2, fun _ => false) (run.adversary c p.1), run.batchCount, fun _ => run.fits _, fun _ _ => informed_bounded _ _ _ _ _ (run.bounded ..), run.few⟩ h u
    (by rw [World.experiment]; exact (Ride.run_bind ..).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨s, a, b⟩)⟩
end FlashProve.Compiler.Keys
