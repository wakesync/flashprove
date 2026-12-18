-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Proofs.Bridge.Compiler
import Proofs.Steps.Separate
/-! The page's committers keep the random string between their two steps, the earlier ones draw it again: the laws are the same. -/
set_option autoImplicit false
set_option maxRecDepth 20000
noncomputable section
open scoped ENNReal Classical
namespace Statements.Bridge
open Proofs Proofs.Steps Proofs.Keys Proofs.Writer Proofs.Prover Proofs.Serves
section
variable {K P X Y : Type} {Z : Surface.StatefulProver K P X Y} {st : K → Z.Secrets → RandomizedAlgorithm (P × Z.State)} (e : ∀ h k x, (st k x).run h = (Z.start k x).run h)
include e
theorem zk_start {index S ζ} : Surface.StatefulProver.IsZeroKnowledge { Z with start := st } index S ζ ↔ Z.IsZeroKnowledge index S ζ := by
  refine forall₄_congr fun t t' k A => iff_of_eq (congrArg (statisticalDistance · _ ≤ _) (funext fun U => MeasureTheory.lintegral_congr fun h => ?_))
  simp only [Surface.StatefulProver.realGame, RandomizedAlgorithm.run_bind, e]
theorem runs_start {h k x} : Surface.StatefulProver.possibleRuns { Z with start := st } h k x = Z.possibleRuns h k x :=
  Set.ext fun (p, l) => exists_congr fun s => show Surface.StatefulProver.Reaches { Z with start := st } h k x p l s ↔ Z.Reaches h k x p l s from by
    constructor <;> intro r
    · change (Surface.StatefulProver.mk Z.Secrets Z.Witness Z.State st Z.prove Z.Admits).State at s
      induction r with
      | start s a => exact Surface.StatefulProver.Reaches.start (Z := Z) s (e h k x ▸ a)
      | step _ _ _ _ _ _ _ a b ih => exact Surface.StatefulProver.Reaches.step (Z := Z) _ _ _ _ _ _ ih a b
    · change Z.State at s
      induction r with
      | start s a => exact Surface.StatefulProver.Reaches.start (Z := { Z with start := st }) s ((e h k x).symm ▸ a)
      | step _ _ _ _ _ _ _ a b ih => exact Surface.StatefulProver.Reaches.step (Z := { Z with start := st }) _ _ _ _ _ _ ih a b
end
section
variable {R : Surface.Relation} {A : Surface.BatchArgument R}
/-- Other steps for the same secrets. -/
structure Steps (p : A.Prover) where
  (ModelState State : Type)
  commitModel : A.CommitKey → p.Model → RandomizedAlgorithm ((A.Commitment × A.CommitProof) × ModelState)
  commitConstraints : A.CommitKey → ModelState → p.Constraints → RandomizedAlgorithm ((A.Commitment × A.CommitProof) × State)
  modelOpening : ModelState → A.model.Opening
  constraintsOpening : State → A.constraints.Opening
  renew : State → RandomizedAlgorithm (A.Published × State)
  prove : A.KeyName → A.ProverKey → State → List (Option R.Request) → RandomizedAlgorithm ((A.Proof × (ℕ → A.Part)) × State)
@[reducible] def Steps.prover {p : A.Prover} (u : Steps p) : A.Prover := { u, p with }
def Checks (A : Surface.BatchArgument R) (h : Hash) (k k' : A.CommitKey) (M : R.Model) (B : R.Constraints) (y y' : A.Commitment × A.CommitProof) (o : A.model.Opening) (o' : A.constraints.Opening) : Prop :=
  ∀ check ∈ [A.model.opens k y.1 M o, A.constraints.opens k' y'.1 B o', A.model.verify k y.1 y.2, A.constraints.verify k' y'.1 y'.2], check.evaluate h = true
def Row (p : A.Prover) (h : Hash) (k k' : A.CommitKey) (w : p.Model) (g : p.Constraints) : Prop :=
  ∀ C π state, ((C, π), state) ∈ ((p.commitModel k w).run h).support → ∀ C' π' state', ((C', π'), state') ∈ ((p.commitConstraints k' state g).run h).support →
    Checks A h k k' (p.model w) (p.constraints g) (C, π) (C', π') (p.modelOpening state) (p.constraintsOpening state')
structure Steps.Same {p : A.Prover} (u : Steps p) where
  σ : u.State → p.State
  renew : ∀ s, p.renew (σ s) = Prod.map id σ <$> u.renew s
  prove : ∀ n k s b, p.prove n k (σ s) b = Prod.map id σ <$> u.prove n k s b
  start : ∀ b h k x, (Prod.map id σ <$> (u.prover.stateful b).start k x).run h = ((p.stateful b).start k x).run h
  row : ∀ h k k' w g, Row p h k k' w g ↔ Row u.prover h k k' w g
variable {p : A.Prover} {u : Steps p} (c : u.Same)
def Steps.Same.sim (b) : Surface.Sim { p.stateful b with start k x := Prod.map id c.σ <$> (u.prover.stateful b).start k x } (u.prover.stateful b) where
  gP := id; fP := id; gY := id; fY := id; hP _ := rfl; hY _ := rfl; s := .refl _; w := .refl _; σ := c.σ
  start _ _ := rfl
  prove k st x w := by
    rcases x with _ | ⟨n, d⟩
    · show p.renew (c.σ st) >>= _ = _ <$> (u.renew st >>= _)
      rw [c.renew, bind_map_left, map_bind]; rfl
    · show p.prove n _ (c.σ st) w >>= _ = _ <$> (u.prove n _ st w >>= _)
      rw [c.prove, bind_map_left, map_bind]; rfl
  admits := fun ⟨(_, _), _⟩ _ _ _ => .rfl
theorem recast_id {K P X Y} (S : StatefulSimulator K P X Y) : S.recast id id = S := by
  cases S; simp only [StatefulSimulator.recast, Prod.map_id, id_map]
include c
theorem Steps.Same.zk {b index S ζ} : (p.stateful b).IsZeroKnowledge index S ζ ↔ (u.prover.stateful b).IsZeroKnowledge index S ζ :=
  (zk_start (Z := p.stateful b) (st := fun k x => Prod.map id c.σ <$> (u.prover.stateful b).start k x) (c.start b)).symm.trans ⟨fun k => recast_id S ▸ (c.sim b).zk_new k, fun k => recast_id S ▸ (c.sim b).zk_old k⟩
theorem Steps.Same.runs {b h k x} : (p.stateful b).possibleRuns h k x = (u.prover.stateful b).possibleRuns h k x :=
  (runs_start (Z := p.stateful b) (st := fun k x => Prod.map id c.σ <$> (u.prover.stateful b).start k x) (c.start b)).symm.trans (Set.ext fun (a, l) => ((c.sim b).runs (x := x)).trans
    ⟨fun ⟨_, _, m, e, e'⟩ => by rw [e, e']; erw [Prod.map_id, List.map_id]; exact m, fun m => ⟨_, _, m, rfl, by erw [Prod.map_id, List.map_id]⟩⟩)
theorem Steps.Same.parts (onto : Function.Surjective c.σ) {φ : (ℕ → A.Part) → Prop} : (∀ h n key st b π part nx, ((π, part), nx) ∈ ((p.prove n key st b).run h).support → φ part) ↔
    ∀ h n key st b π part nx, ((π, part), nx) ∈ ((u.prover.prove n key st b).run h).support → φ part := forall₃_congr fun h n key => by
  rw [onto.forall]; simp only [c.prove, RandomizedAlgorithm.run_map, PMF.mem_support_map_iff]
  exact ⟨fun k st b π part nx m => k st b π part _ ⟨_, m, rfl⟩, fun k st b _ _ _ ⟨((_, _), _), m, e⟩ => by cases e; exact k st b _ _ _ m⟩
theorem Steps.Same.complete {b} : p.IsComplete b ↔ u.prover.IsComplete b :=
  forall_congr' fun h => and_congr (forall₃_congr fun w g _ => c.row ..) (forall_congr' fun x => by rw [c.runs])
end

variable {P : HolographicProtocol} (H : HonestProvers P) (j : H.Tape → H.Tape → H.Tape)
/-- What the boxes' provers give (Proofs/Bridge/OnceBoxes). -/
structure Once : Prop where
  tape : H.sampleTape.QueryBound 0
  few : ∀ x ρ s string, (withWorkFallback (P.safeguard.commitOutput true false string x.2 (H.safeguardCommitter x ρ none) s s)).QueryBound (2 ^ 55)
  few' : ∀ x ρ s, (withWorkFallback do P.safeguard.commitOutput true false (← P.drawString) x.2 (H.safeguardCommitter x ρ none) s s).QueryBound (2 ^ 55)
variable {R : IndexedRelation} (s : R.Spec) (m : P.Weights → R.Model) (c : P.Safeguard → R.Constraints) (q : R.Request → ProofRequest)
abbrev twice := (P.argumentProver (spec := s) (model := m) (constraints := c) (request := q) H j).new (keying s m c q)
abbrev drawnOnce : Steps (twice H j s m c q) := { (H.slim j).compile (R := R.at s) (model := m) (constraints := c) (request := q) with }
theorem drawnOnce_eq : (H.slim j).compile (R := R.at s) (model := m) (constraints := c) (request := q) = (drawnOnce H j s m c q).prover := rfl
@[reducible] def oldState (x : (H.slim j).State) : (twice H j s m c q).State := (x.secrets, (x.tape, x.salts), x.linkTape, x.outputs)
attribute [local irreducible] drawSalts withWorkFallback
theorem push {α β γ δ} (f : γ → δ) (a : RandomizedAlgorithm α) (g : α → RandomizedAlgorithm β) (k : β → RandomizedAlgorithm γ) : f <$> ((a >>= g) >>= k) = a >>= fun x => f <$> (g x >>= k) := by
  rw [bind_assoc, map_bind]
theorem once_renew (x) : (twice H j s m c q).renew (oldState H j s m c q x) = Prod.map id (oldState H j s m c q) <$> (drawnOnce H j s m c q).renew x :=
  .symm <| (push ..).trans <| bind_congr fun ρ' => (push ..).trans <| bind_congr fun b => by
    have three {α β γ δ ε ζ} (a : DeterministicAlgorithm α) (f : α → DeterministicAlgorithm β) (g : α → β → DeterministicAlgorithm γ) (u : β → γ → δ) (v : β → γ → ε) (k : δ → RandomizedAlgorithm ζ) (k' : ε → RandomizedAlgorithm ζ)
        (e : ∀ y z, k (u y z) = k' (v y z)) : withWorkFallback (a >>= fun x => f x >>= fun y => g x y >>= fun z => pure (u y z)) >>= k = withWorkFallback (a >>= fun x => f x >>= fun y => g x y >>= fun z => pure (v y z)) >>= k' := by
      simp only [ruled_bind, Surface.ruled_pure, bind_assoc, pure_bind, e]
    exact (map_bind ..).trans (three _ _ _ _ _ _ _ fun _ _ => rfl)
set_option smartUnfolding false in
theorem once_prove (n k x b) : (twice H j s m c q).prove n k (oldState H j s m c q x) b = Prod.map id (oldState H j s m c q) <$> (drawnOnce H j s m c q).prove n k x b :=
  .symm <| (push ..).trans <| bind_congr fun _ => (push ..).trans <| bind_congr fun _ => (map_bind ..).trans <| bind_congr fun _ => rfl
abbrev Sent := (Commitment × Bytes) × Bytes
def modelNew (w : P.Weights) : RandomizedAlgorithm (Sent × (H.slim j).ModelState) := do
  let ρ ← H.sampleTape; let a ← drawSalts 32; let string ← withWorkFallback P.drawString
  let o ← withWorkFallback (P.weights.commitOutput false false string w (H.modelCommitter w ρ none) a a)
  pure (P.weights.split o.commitment o.proof, ⟨w, ρ, a, string, o⟩)
theorem model_eq (k w) : (drawnOnce H j s m c q).commitModel k w = modelNew H j w := by
  show ((H.sampleTape >>= fun ρ => drawSalts 32 >>= fun a => pure (ρ, a)) >>= fun r => (H.slim j).commitModel w r >>= fun st => pure (P.weights.split st.output.commitment st.output.proof, st) : RandomizedAlgorithm (Sent × _)) = _
  simp only [Surface.HolographicIOP.Provers.commitModel, ruled_bind, Surface.ruled_pure, bind_assoc, pure_bind]; rfl
theorem once_model (k w) : (twice H j s m c q).commitModel k w = Prod.map id (fun x : (H.slim j).ModelState => (x.weights, x.tape, x.salts, x.output)) <$> modelNew H j w := by
  show (H.sampleTape >>= fun ρ => drawSalts 32 >>= fun a => withWorkFallback (P.drawString >>= fun z => P.weights.commitOutput false false z w (H.modelCommitter w ρ none) a a) >>= fun o =>
    pure (P.weights.split o.commitment o.proof, w, ρ, a, o) : RandomizedAlgorithm (Sent × P.Weights × H.Tape × Salts × CommitOutput)) = _
  simp only [modelNew, ruled_bind, bind_assoc, map_bind, map_pure]; rfl
theorem ruled_run {β} (h) (a : DeterministicAlgorithm β) : (withWorkFallback a).run h = PMF.pure (a.evaluate (ruledHash h)) := by
  unfold withWorkFallback; rw [DeterministicAlgorithm.run_toRandomized, evaluate_workRuled]
variable {H j}
def first (h : Hash) (w ρ a) := (P.weights.commitOutput false false (P.drawString.evaluate (ruledHash h)) w (H.modelCommitter w ρ none) a a).evaluate (ruledHash h)
def second (h : Hash) (x : P.Secrets) (ρ a) := (P.safeguard.commitOutput true false (P.drawString.evaluate (ruledHash h)) x.2 (H.safeguardCommitter x ρ none) (Surface.laterSalts a) (Surface.laterSalts a)).evaluate (ruledHash h)
theorem later_mixed (a b) : Surface.laterSalts (mixed a b) = Surface.laterSalts b := funext fun (_, _) => if_neg (Nat.not_lt.2 (Nat.le_add_right ..))
variable (H j)
theorem guard_eq (key w g ρ a string o) : (drawnOnce H j s m c q).commitConstraints key ⟨w, ρ, a, string, o⟩ g = (do
    let ρ' ← H.sampleTape; let b ← drawSalts 32
    let o' ← withWorkFallback (P.safeguard.commitOutput true false string g (H.safeguardCommitter (w, g) (j ρ ρ') none) (Surface.laterSalts (mixed a b)) (Surface.laterSalts (mixed a b)))
    pure (P.safeguard.split o'.commitment o'.proof, ⟨(w, g), j ρ ρ', mixed a b, none, (o, o')⟩) : RandomizedAlgorithm (Sent × (H.slim j).State)) := by
  show ((H.sampleTape >>= fun ρ => drawSalts 32 >>= fun a => pure (ρ, a)) >>= fun r => (H.slim j).commitSafeguard g ⟨w, j ρ r.1, fun x => (if x.1 < 4 then a else r.2) (x.1, x.2), string, o⟩ >>= fun st =>
    pure (P.safeguard.split st.outputs.2.commitment st.outputs.2.proof, st) : RandomizedAlgorithm (Sent × _)) = _
  have e (b : Salts) : (fun x : ℕ × ℕ × ℕ => (if x.1 < 4 then a else b) (x.1, x.2)) = mixed a b := funext fun _ => ite_apply ..
  simp only [e, Surface.HolographicIOP.Provers.commitSafeguard, ruled_bind, Surface.ruled_pure, bind_assoc, pure_bind]; rfl
theorem run_new (h w) : (modelNew H j w).run h = (H.sampleTape.run h).bind fun ρ => (table 32 (indices (2 ^ 26) (2 ^ 35))).bind fun a =>
    let o := first h w ρ a; PMF.pure (P.weights.split o.commitment o.proof, ⟨w, ρ, a, P.drawString.evaluate (ruledHash h), o⟩) := by
  simp only [modelNew, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, ruled_run, PMF.pure_bind, run_drawSalts]; rfl
theorem model_new (h key w) : ((drawnOnce H j s m c q).commitModel key w).run h = (H.sampleTape.run h).bind fun ρ => (table 32 (indices (2 ^ 26) (2 ^ 35))).bind fun a =>
    let o := first h w ρ a; PMF.pure (P.weights.split o.commitment o.proof, ⟨w, ρ, a, P.drawString.evaluate (ruledHash h), o⟩) := model_eq .. ▸ run_new ..
theorem guard_new (h key w g ρ a o) : ((drawnOnce H j s m c q).commitConstraints key ⟨w, ρ, a, P.drawString.evaluate (ruledHash h), o⟩ g).run h = (H.sampleTape.run h).bind fun ρ' => (table 32 (indices (2 ^ 26) (2 ^ 35))).bind fun b =>
    let o' := second h (w, g) (j ρ ρ') (mixed a b); PMF.pure (P.safeguard.split o'.commitment o'.proof, ⟨(w, g), j ρ ρ', mixed a b, none, (o, o')⟩) := by
  rw [guard_eq]
  refine (RandomizedAlgorithm.run_bind ..).trans <| congrArg _ <| funext fun ρ' => (RandomizedAlgorithm.run_bind ..).trans <| (congrArg (PMF.bind · _) (run_drawSalts ..)).trans <| congrArg _ <| funext fun b =>
    (RandomizedAlgorithm.run_bind ..).trans <| (congrArg (PMF.bind · _) (ruled_run ..)).trans <| (PMF.pure_bind ..).trans <| (RandomizedAlgorithm.run_pure ..).trans rfl
theorem model_old (h key w) : ((twice H j s m c q).commitModel key w).run h = (H.sampleTape.run h).bind fun ρ => (table 32 (indices (2 ^ 26) (2 ^ 35))).bind fun a =>
    let o := first h w ρ a; PMF.pure (P.weights.split o.commitment o.proof, w, ρ, a, o) :=
  (congrArg _ (once_model ..)).trans <| (RandomizedAlgorithm.run_map ..).trans <| by rw [run_new]; simp only [PMF.map_bind, PMF.pure_map]; rfl
theorem guard_old (h key w g ρ a o) : ((twice H j s m c q).commitConstraints key (w, ρ, a, o) g).run h = (H.sampleTape.run h).bind fun ρ' => (table 32 (indices (2 ^ 26) (2 ^ 35))).bind fun b =>
    let o' := second h (w, g) (j ρ ρ') (mixed a b); PMF.pure (P.safeguard.split o'.commitment o'.proof, (w, g), (j ρ ρ', mixed a b), none, o, o') :=
  (RandomizedAlgorithm.run_bind ..).trans <| congrArg _ <| funext fun ρ' => (RandomizedAlgorithm.run_bind ..).trans <| (congrArg (PMF.bind · _) (run_drawSalts ..)).trans <| congrArg _ <| funext fun b =>
    (RandomizedAlgorithm.run_bind ..).trans <| (congrArg (PMF.bind · _) (ruled_run ..)).trans <| (PMF.pure_bind ..).trans <| (RandomizedAlgorithm.run_pure ..).trans <| congrArg PMF.pure <| by
      erw [DeterministicAlgorithm.evaluate_bind]; simp only [second, later_mixed]
      rw [show mixed a b = fun x => (if x.1 < 4 then a else b) (x.1, x.2) from funext fun _ => (ite_apply ..).symm]; rfl
theorem two {α β γ} {T : PMF α} {S : PMF β} {f : α → β → γ} {z} : z ∈ (T.bind fun x => S.bind fun y => PMF.pure (f x y)).support ↔ ∃ x ∈ T.support, ∃ y ∈ S.support, z = f x y := by
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
variable {H j}
attribute [local irreducible] first second table Checks
theorem once_start (b h keys x) : (Prod.map id (oldState H j s m c q) <$> ((drawnOnce H j s m c q).prover.stateful b).start keys x).run h = (((twice H j s m c q).stateful b).start keys x).run h := by
  obtain ⟨⟨w, g⟩, _⟩ := x
  let S := table 32 (indices (2 ^ 26) (2 ^ 35))
  let G (ρ a ρ' a') : PMF ((Sent × Sent) × (twice H j s m c q).State) := let o := first h w ρ a; let o' := second h (w, g) (j ρ ρ') (mixed a a')
    PMF.pure ((P.weights.split o.commitment o.proof, P.safeguard.split o'.commitment o'.proof), (w, g), (j ρ ρ', mixed a a'), none, o, o')
  refine Eq.trans (b := (H.sampleTape.run h).bind fun ρ => S.bind fun a => (H.sampleTape.run h).bind fun ρ' => S.bind (G ρ a ρ')) ?_ (.symm ?_)
  · refine (RandomizedAlgorithm.run_map ..).trans <| (congrArg _ ((RandomizedAlgorithm.run_bind ..).trans (congrArg (PMF.bind · _) (model_new (key := keys.modelKey) ..)))).trans ?_
    refine (congrArg _ (PMF.bind_bind ..)).trans <| (PMF.map_bind ..).trans <| congrArg _ <| funext fun ρ => (congrArg _ (PMF.bind_bind ..)).trans <| (PMF.map_bind ..).trans <| congrArg _ <| funext fun a => ?_
    refine (congrArg _ (PMF.pure_bind ..)).trans <| (congrArg _ (RandomizedAlgorithm.run_bind ..)).trans ?_
    refine (congrArg (fun z => PMF.map _ (PMF.bind z _)) (guard_new H j s m c q h keys.constraintsKey w g ρ a _)).trans ?_
    refine (congrArg _ (PMF.bind_bind ..)).trans <| (PMF.map_bind ..).trans <| congrArg _ <| funext fun ρ' => (congrArg _ (PMF.bind_bind ..)).trans <| (PMF.map_bind ..).trans <| congrArg _ <| funext fun a' => ?_
    exact (congrArg _ (PMF.pure_bind ..)).trans <| (congrArg _ (RandomizedAlgorithm.run_pure ..)).trans (PMF.pure_map ..)
  · refine (RandomizedAlgorithm.run_bind ..).trans <| (congrArg (PMF.bind · _) (model_old (key := keys.modelKey) ..)).trans <| (PMF.bind_bind ..).trans <| congrArg _ <| funext fun ρ => (PMF.bind_bind ..).trans <| congrArg _ <| funext fun a => ?_
    refine (PMF.pure_bind ..).trans <| (RandomizedAlgorithm.run_bind ..).trans <| (congrArg (PMF.bind · _) (guard_old (key := keys.constraintsKey) ..)).trans <| (PMF.bind_bind ..).trans <| congrArg _ <| funext fun ρ' => (PMF.bind_bind ..).trans <| congrArg _ <| funext fun b => ?_
    exact (PMF.pure_bind ..).trans <| (RandomizedAlgorithm.run_pure ..).trans rfl
theorem once_row (h key key' w g) : Row (twice H j s m c q) h key key' w g ↔ Row (drawnOnce H j s m c q).prover h key key' w g := by
  let T := H.sampleTape.run h; let S := table 32 (indices (2 ^ 26) (2 ^ 35))
  let A := (keying s m c q).argument
  let F (ρ a ρ' a') : Prop := let o := first h w ρ a; let o' := second h (w, g) ρ' a'
    Checks A h key key' (m w) (c g) (P.weights.split o.commitment o.proof) (P.safeguard.split o'.commitment o'.proof) (w, (H.modelCommitter w ρ none).randomness, a) (g, (H.safeguardCommitter (w, g) ρ' none).randomness, Surface.laterSalts a')
  have old : Row (twice H j s m c q) h key key' w g ↔ ∀ ρ ∈ T.support, ∀ a ∈ S.support, ∀ ρ' ∈ T.support, ∀ b ∈ S.support, F ρ a (j ρ ρ') (mixed a b) := by
    refine ⟨fun r ρ u a v ρ' u' b v' => r _ _ (w, ρ, a, first h w ρ a) ((congrArg (_ ∈ PMF.support ·) (model_old H j s m c q h key w)).mpr (two.2 ⟨ρ, u, a, v, rfl⟩)) _ _ ((w, g), (j ρ ρ', mixed a b), none, first h w ρ a, second h (w, g) (j ρ ρ') (mixed a b))
      ((congrArg (_ ∈ PMF.support ·) (guard_old H j s m c q h key' w g ρ a _)).mpr (two.2 ⟨ρ', u', b, v', rfl⟩)), fun r C π st y C' π' st' z => ?_⟩
    obtain ⟨ρ, u, a, v, ⟨⟩⟩ := two.1 ((congrArg (_ ∈ PMF.support ·) (model_old H j s m c q h key w)).mp y)
    obtain ⟨ρ', u', b, v', ⟨⟩⟩ := two.1 ((congrArg (_ ∈ PMF.support ·) (guard_old H j s m c q h key' w g ρ a _)).mp z)
    exact r ρ u a v ρ' u' b v'
  have new : Row (drawnOnce H j s m c q).prover h key key' w g ↔ ∀ ρ ∈ T.support, ∀ a ∈ S.support, ∀ ρ' ∈ T.support, ∀ b ∈ S.support, F ρ a (j ρ ρ') (mixed a b) := by
    refine ⟨fun r ρ u a v ρ' u' b v' => r _ _ ⟨w, ρ, a, _, first h w ρ a⟩ ((congrArg (_ ∈ PMF.support ·) (model_new H j s m c q h key w)).mpr (two.2 ⟨ρ, u, a, v, rfl⟩)) _ _ ⟨(w, g), j ρ ρ', mixed a b, none, (first h w ρ a, second h (w, g) (j ρ ρ') (mixed a b))⟩
      ((congrArg (_ ∈ PMF.support ·) (guard_new H j s m c q h key' w g ρ a _)).mpr (two.2 ⟨ρ', u', b, v', rfl⟩)), fun r C π st y C' π' st' z => ?_⟩
    obtain ⟨ρ, u, a, v, ⟨⟩⟩ := two.1 ((congrArg (_ ∈ PMF.support ·) (model_new H j s m c q h key w)).mp y)
    obtain ⟨ρ', u', b, v', ⟨⟩⟩ := two.1 ((congrArg (_ ∈ PMF.support ·) (guard_new H j s m c q h key' w g ρ a _)).mp z)
    exact r ρ u a v ρ' u' b v'
  exact old.trans new.symm
def same : (drawnOnce H j s m c q).Same := ⟨oldState H j s m c q, once_renew H j s m c q, once_prove H j s m c q, once_start s m c q, once_row s m c q⟩
theorem guard_bounds (o : Once H) : (∀ key st g, ((twice H j s m c q).commitConstraints key st g).QueryBound (2 ^ 55)) ∧ ∀ key st g, ((drawnOnce H j s m c q).commitConstraints key st g).QueryBound (2 ^ 55) :=
  ⟨fun _ (w, ρ, a, made) g => bound_after o.tape fun _ => bound_after (bound_salts _) fun _ => bound_before (o.few' (w, g) ..) fun _ => bound_pure ..,
    fun _ ⟨w, ρ, a, string, made⟩ g => guard_eq .. ▸ bound_after o.tape fun _ => bound_after (bound_salts _) fun _ => bound_before (o.few (w, g) ..) fun _ => bound_pure ..⟩
theorem map_iff {α β} (f : α → β) {a : RandomizedAlgorithm α} {n} : (f <$> a).QueryBound n ↔ a.QueryBound n := ⟨bound_unmap' f, bound_map' f⟩
theorem old_onto (x : (twice H j s m c q).State) : ∃ y, oldState H j s m c q y = x := ⟨⟨x.1, x.2.1.1, x.2.1.2, x.2.2.1, x.2.2.2⟩, rfl⟩
theorem model_bound {t} : (∀ key w, ((twice H j s m c q).commitModel key w).QueryBound t) ↔ ∀ key w, ((drawnOnce H j s m c q).commitModel key w).QueryBound t :=
  forall₂_congr fun _ _ => by rw [once_model, model_eq]; exact map_iff _
theorem prove_bound {t} : (∀ n key x b, ((twice H j s m c q).prove n key x b).QueryBound t) ↔ ∀ n key x b, ((drawnOnce H j s m c q).prove n key x b).QueryBound t :=
  forall₂_congr fun n key => (Function.Surjective.forall (old_onto s m c q)).trans (forall₂_congr fun _ _ => by rw [once_prove]; exact map_iff _)
theorem once_bound (o : Once H) : (twice H j s m c q).QueryBound (2 ^ 55) ↔ (drawnOnce H j s m c q).prover.QueryBound (2 ^ 55) :=
  and_congr (model_bound s m c q) (and_congr (iff_of_true (guard_bounds s m c q o).1 (guard_bounds s m c q o).2)
    (and_congr ((Function.Surjective.forall (old_onto s m c q)).trans (forall_congr' fun _ => by rw [once_renew]; exact map_iff _)) (prove_bound s m c q)))
end Statements.Bridge
