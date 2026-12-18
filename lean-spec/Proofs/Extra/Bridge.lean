-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Corruptions
import Proofs.Extra.BridgeScript

/-! From the properties of services to provers with a state. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Bridge
open Statements Proofs.Wrapper MeasureTheory
variable {J : Interface} {A C α β Keys K X Y Pf : Type}

/-- A simulator that reads labels and values. -/
structure Teller (J : Interface) (A C : Type) where
  State : Type
  start : PMF (Commitment × J.Published × State)
  query : State → BitString → PMF (Digest × State)
  batch : State → A → PMF (Shown J × State)
  ask : State → ℕ → J.Ask → C → PMF (Option J.Answer × State)

def Teller.Tells (T : Teller J A C) (U : World PMF J) (D : Rules J A C) : Prop := ∃ R : List (Batch J.Mode) → U.State → T.State → Prop,
  Lift (fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ R [] a.2.2 b.2.2) U.start T.start ∧ (∀ l σ τ q, R l σ τ → Lift (fun a b => a.1 = b.1 ∧ R l a.2 b.2) (U.query σ q) (T.query τ q)) ∧
  (∀ l σ τ b a, R l σ τ → D.Now l b a → Lift (fun x y => x.1 = y.1 ∧ D.Shows b x.1 ∧ R (l ++ [b]) x.2 y.2) (U.batch σ b) (T.batch τ a)) ∧
  ∀ l σ τ i w c, R l σ τ → D.Later l i w c → Lift (fun x y => x.1 = y.1 ∧ R l x.2 y.2) (U.ask σ i w) (T.ask τ i w c)

/-- **The simulator** plays the script against the teller. -/
def Script.simulator (L : Script J A C K X Pf) (T : Teller J A C) : AnsweringSimulator K X Pf where
  State := L.M × T.State
  start := T.start.map fun y => ((L.begin y.1 y.2.1).1, (L.begin y.1 y.2.1).2, y.2.2)
  answerQuery σ q := (T.query σ.2 q).map fun y => (y.1, σ.1, y.2)
  simulateProof σ x := ((L.turn σ.1 x).run T.batch T.ask σ.2).map fun y => (y.1.1, y.1.2, y.2)

theorem lift_map {γ} {R : α → β → Prop} {S : α → γ → Prop} {μ ν} {g : β → γ} (h : Lift R μ ν) (k : ∀ a b, R a b → S a (g b)) : Lift S μ (ν.map g) := fun _ f g' e => by
  rw [PMF.bind_map]; exact h _ _ _ fun a b r => e _ _ (k a b r)
theorem lift_on {γ : Type} {R : α → β → Prop} {μ : PMF γ} {f ν} (k : ∀ x ∈ μ.support, Lift R (f x) ν) : Lift R (μ.bind f) ν := fun _ f' g e => by
  have := bind_congr_support (μ := μ) (f := fun x => (f x).bind f') (g := fun _ => ν.bind g) fun x m => k x m _ f' g e
  rw [PMF.bind_bind, this, PMF.bind_const]

theorem Teller.Tells.acts {W} {T : Teller J A C} {U D} (tells : T.Tells U D) {L : Script J A C K X Pf} {fill : X → W → _} {Admits k Inv} (keeps : L.Keeps (fun x _ => x) fill Admits k D Inv) :
    let S := L.simulator T; L.Acts (fun x _ => x) fill Admits k U S.start S.answerQuery fun σ x _ => S.simulateProof σ x := by
  obtain ⟨R, start, query, batch, ask⟩ := tells
  have moves {fill post} (m : Moves J A C (Pf × L.M)) : ∀ u past σ τ, m.Ok D fill post u past → R past σ τ →
      Lift (fun a b => a.1 = b.1 ∧ ∃ u past, post a.1 u past ∧ R past a.2 b.2) (m.on U fill σ) (m.run T.batch T.ask τ) := by
    induction m with
    | done => exact fun _ _ _ _ g r => .pure ⟨rfl, _, _, g, r⟩
    | batch a k ih => exact fun _ _ _ _ g r => (batch _ _ _ _ _ r g.1).bind fun ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, f, r⟩ => ih _ _ _ _ _ (g.2 _ f) r
    | ask i w c k ih => exact fun _ _ _ _ g r => (ask _ _ _ _ _ _ r g.1.2.2).bind fun ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, r⟩ => ih _ _ _ _ _ (g.2 _) r
  refine ⟨fun l μ σ τ => μ = τ.1 ∧ ∃ u past, Inv l μ u past ∧ R past σ τ.2, lift_map start ?_, ?_, ?_⟩
  · rintro ⟨c, p, _⟩ ⟨_, _, _⟩ ⟨⟨⟩, ⟨⟩, r⟩; exact ⟨rfl, rfl, _, _, keeps.start c p, r⟩
  · rintro l _ σ τ q ⟨rfl, u, past, i, r⟩; exact lift_map (query _ _ _ q r) fun a b e => ⟨e.1, rfl, _, _, i, e.2⟩
  · rintro l _ σ τ x w lt ok ⟨rfl, u, past, i, r⟩
    exact lift_map (moves _ _ _ _ _ (keeps.turn _ _ _ _ x w lt ok i) r) fun ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, e⟩ => ⟨rfl, rfl, e⟩

section
variable {Z : StatefulProver Keys K X Pf} (L : Script J A C K Y Pf) (read : X → Z.Witness → Y) (fill : X → Z.Witness → A → Batch J.Mode)

/-- **What is to be shown of the prover**: at this hash function and for k proofs, it acts as the script does in the world. -/
def Script.Plays (U : World PMF J) (x : Z.Secrets) (keys : Keys) (k : ℕ) (h : Hash) : Prop :=
  ∃ R : List (X × Pf) → L.M → U.State → Z.State → Prop, Lift (fun a b => (L.begin a.1 a.2.1).1 = b.1 ∧ R [] (L.begin a.1 a.2.1).2 a.2.2 b.2) U.start ((Z.start keys x).run h) ∧
    ∀ l μ σ τ y w, l.length < k → Z.Admits x (l.map (·.1)) y w → R l μ σ τ →
      Lift (fun a b => a.1.1 = b.1 ∧ R (l ++ [(y, b.1)]) a.1.2 a.2 b.2) ((L.turn μ (read y w)).on U (fill y w) σ) ((Z.prove keys τ y w).run h)

variable {L read fill}
theorem Script.Plays.acts {U x keys k h} (plays : L.Plays read fill U x keys k h) (sure : ∀ σ q, U.query σ q = .pure (h q, σ)) :
    L.Acts read fill (Z.Admits x) k U ((Z.start keys x).run h) (fun τ q => .pure (h q, τ)) fun τ y w => (Z.prove keys τ y w).run h :=
  let ⟨R, a, b⟩ := plays; ⟨R, a, fun _ _ _ _ _ r => sure .. ▸ .pure ⟨rfl, r⟩, b⟩

theorem run_real {n k} (s : Z.Session n k) (keys h) : (s.real keys).run h = ((Z.start keys s.secrets).run h).bind fun y => (s.verifier y.1).steps (fun _ => PMF.uniformOfFintype _)
    (fun τ q => .pure (h q, τ)) (fun τ y w => (Z.prove keys τ y w).run h) s.environment s.proofs { key := y.1 } y.2 :=
  (RandomizedAlgorithm.run_bind ..).trans (congrArg _ (funext fun _ => Core.At.run_steps ..))
end

def law (p : Hash → PMF α) (E : Set α) : ℝ≥0∞ := ∫⁻ h, (p h).toOuterMeasure E ∂Measure.infinitePi fun _ : BitString => (PMF.uniformOfFintype Digest).toMeasure

/-- Worlds that are near in all runs within these rules, with a teller for the ideal one. -/
structure Close (real : Hash → World PMF J) (T : Teller J A C) (D : Rules J A C) (q : ℕ) (ε : ℝ≥0∞) : Prop where
  draw : ∀ h, (real h).draw = fun _ => PMF.uniformOfFintype _
  query : ∀ h σ y, (real h).query σ y = .pure (h y, σ)
  shows : ∀ h σ b, ∀ y ∈ ((real h).batch σ b).support, D.Shows b y.1
  near : ∃ (ideal : World PMF J) (P : List J.Mode → Batch J.Mode → Prop) (N : ℕ), (ideal.draw = fun _ => PMF.uniformOfFintype _) ∧ (∀ σ b, ∀ y ∈ (ideal.batch σ b).support, D.Shows b y.1) ∧ T.Tells ideal D ∧
    (∀ past b a, D.Now past b a → P (past.map (·.mode)) b) ∧ (∀ l b, P l b → l.length < N) ∧
    ∀ sched (adv : _ → _ → Adversary J), (∀ u, ∀ b ∈ sched u, P (u.batches.map (·.1)) b) → (∀ c p, (adv c p).Bounded q D.asks 0) →
      statisticalDistance (law fun h => (real h).experiment sched adv N) (ideal.experiment sched adv N).toOuterMeasure ≤ ε ∧ ∀ u ∈ (ideal.experiment sched adv N).support, u.trace.Consistent

theorem more : ∀ (V : InstanceVerifier X Pf) {n q}, V.QueryBound n → n ≤ q → V.QueryBound q
  | .stop, _, _, _, _ => trivial
  | .query _ k, _, _, b, le => ⟨b.1.trans_le le, fun d => more (k d) (b.2 d) (by omega)⟩
  | .sample _ k, _, _, b, le => fun d => more (k d) (b d) le
  | .requestProof k, _, _, b, le => fun x π => more (k x π) (b x π) le

/-- **Zero knowledge carries over.** -/
theorem hides {index : DeterministicAlgorithm Keys} {Z : StatefulProver Keys K X Pf} (L : Script J A C K X Pf) (T : Teller J A C) {n k ε}
    (each : ∀ x : Z.Secrets, ∃ real D q fill Inv, Close real T D q ε ∧ n ≤ q ∧ L.Keeps (fun y _ => y) fill (Z.Admits x) k D Inv ∧ ∀ h, L.Plays (fun y _ => y) fill (real h) x (index.evaluate h) k h) :
    Z.ZeroKnowledgeAhead index (L.simulator T) n k ε := fun s => by
  obtain ⟨real, D, q, fill, Inv, ⟨draw, query, shows, ideal, P, N, draw', shows', tells, now, most, near⟩, le, keeps, plays⟩ := each s.secrets
  obtain ⟨sched, adv, back, fits, bounded, all⟩ := keeps.run s.fair (o := none) now most s.verifier s.few fun _ key => more _ (s.bounded key) le
  obtain ⟨near, steady⟩ := near sched adv fits bounded
  obtain ⟨b, ends⟩ := all ideal _ _ _ _ (tells.acts keeps) nofun shows'
  have a h := (all (real h) _ _ _ _ ((plays h).acts (query h)) nofun (shows h)).1
  simp only [draw, ← run_real] at a; rw [draw'] at b
  intro r v
  rw [show v = _ from b]
  refine ⟨iSup_le fun E => (le_of_eq ?_).trans ((le_iSup _ (back ⁻¹' E)).trans near), fun w m => ?_⟩
  · simp only [r, Prob, law, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, a, PMF.toOuterMeasure_map_apply]
  · obtain ⟨u, z, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact (ends u z).2.1 rfl ▸ steady u z

variable {I : Interface} {B : Type}

def Shows (b : Batch I.Mode) (s : Shown I) : Prop := s.1 = b.mode ∧ s.2.2.map (·.1) = b.corrupted
theorem shows_real (S : Service I) (h σ b) : ∀ y ∈ ((atHash S h).batch σ b).support, Shows b y.1 := fun y m => by
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  refine ⟨rfl, ?_⟩
  rw [Batch.corrupted, List.map_map]; conv_rhs => rw [← List.zipIdx_map_fst 0 b.members, List.filter_map, List.map_map]
  rfl

/-- The rules for completeness: the limits. -/
def serving (limits : Limits I.Mode) (A C : Type) : Rules I A C :=
  ⟨Shows, fun _ _ => And.left, fun past b _ => past.length < limits.batches ∧ limits.admits b.mode (b.members.map (·.1)), fun _ _ _ _ => True, limits.asks⟩

/-- **Completeness carries over**, to any number of queries. The script may read the witness and mark all requests. -/
theorem holds {S : Service I} {limits φ} (old : HoldsInEveryRun S limits φ) {Z : StatefulProver Keys K X Pf} {L : Script I A C K Y Pf} {read fill n k} (s : Z.Session n k) {Inv keys h}
    (keeps : L.Keeps read fill (Z.Admits s.secrets) k (serving limits A C) Inv) (plays : L.Plays read fill (atHash S h) s.secrets keys k h) :
    ∀ v ∈ ((s.real keys).run h).support, ∃ u, φ h u ∧ v.key = (L.begin u.commitment u.published).1 ∧ ∃ μ past, Inv v.proofs μ (bare u) past := fun v m => by
  obtain ⟨sched, adv, back, fits, bounded, all⟩ := keeps.run s.fair (o := some h) (q := limits.queries) (P := fun l b => l.length < limits.batches ∧ limits.admits b.mode (b.members.map (·.1)))
    (fun _ _ _ a => by simpa [serving] using a) (fun _ _ => And.left) s.verifier s.few nofun
  obtain ⟨a, ends⟩ := all _ _ _ _ _ (plays.acts fun _ _ => rfl) (by rintro _ ⟨⟩ _ _; rfl) (shows_real S h)
  rw [run_real, a] at m
  obtain ⟨u, z, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exact ⟨u, old ⟨sched, adv, _, fun u b m => (fits u b m).2, bounded, le_rfl⟩ h u (by rwa [run_experiment]), (ends u z).1, (ends u z).2.2⟩

variable (S : ServiceSimulator I A B) (leak : Batch I.Mode → PMF (A × B)) (limits : Limits I.Mode)

/-- The label has the marked requests and the first part of the leak. -/
def Told (b : Batch I.Mode) (a : List ClientRequest × A) : Prop := a.1 = b.corrupted ∧ ∀ t ∈ (leak b).support, t.1 = a.2
/-- At this ask the value does for the second part. -/
def Enough (past : List (Batch I.Mode)) (i : ℕ) (w : I.Ask) (c : B) : Prop := ∃ b ∈ past[i]?, ∀ t ∈ (leak b).support, ∀ σ, S.ask σ i w t.2 = S.ask σ i w c

def teller (count : ℕ) : Teller I (I.Mode × List ClientRequest × A) B :=
  ⟨S.State, S.start count, S.query, fun σ a => (S.batch σ a.1 a.2.1 a.2.2).map fun y => ((a.1, y.1, a.2.1.zipIdx.map fun m => (m.1, y.2.1 m.2)), y.2.2), S.ask⟩
def telling : Rules I (I.Mode × List ClientRequest × A) B :=
  ⟨Shows, fun _ _ => And.left, fun past b a => (past.length < limits.batches ∧ limits.admits b.mode (b.members.map (·.1))) ∧ a.1 = b.mode ∧ Told leak b a.2, Enough S leak, limits.asks⟩

def Kept (past : List (Batch I.Mode)) (later : List B) : Prop := List.Forall₂ (fun b y => ∃ t, (t, y) ∈ (leak b).support) past later

variable {S leak limits}
theorem batch_told {count σ later past b a} (kept : Kept leak past later) (told : Told leak b a) :
    Lift (fun x y => x.1 = y.1 ∧ Shows b x.1 ∧ x.2.1 = y.2 ∧ Kept leak (past ++ [b]) x.2.2) ((S.world leak count).batch (σ, later) b) ((teller S count).batch σ (b.mode, a)) := by
  obtain ⟨_, a⟩ := a; obtain ⟨⟨⟩, told⟩ := told
  refine lift_on ?_
  rintro ⟨_, y⟩ m; cases told _ m
  exact Lift.maps fun x => ⟨rfl, ⟨rfl, by simp [Function.comp_def, List.zipIdx_map_fst]⟩, rfl, List.rel_append kept (.cons ⟨_, m⟩ .nil)⟩
theorem ask_told {count σ later past i w c} (kept : Kept leak past later) (enough : Enough S leak past i w c) :
    (S.world leak count).ask (σ, later) i w = (S.ask σ i w c).map fun y => (y.1, y.2, later) := by
  obtain ⟨b, e, k⟩ := enough
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
  have lt' := lt.trans_eq kept.length_eq
  obtain ⟨t, m⟩ := kept.get lt lt'
  simp only [ServiceSimulator.world, List.getElem?_eq_getElem lt']
  exact congrArg _ (k _ m σ)
theorem shows_ideal (count σ b) : ∀ y ∈ ((S.world leak count).batch σ b).support, Shows b y.1 := fun y m => by
  obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  cases (PMF.mem_support_pure_iff ..).1 m
  exact ⟨rfl, by simp [Function.comp_def, List.zipIdx_map_fst]⟩
theorem lift_left {R : α → β → Prop} {ν : PMF β} {f} (k : ∀ x, R (f x) x) : Lift R (ν.map f) ν := by simpa only [PMF.map_id] using Lift.maps (μ := ν) (g := id) k

theorem close {Z : Service I} {ε} (zk : ZeroKnowledgeBy S Z leak limits ε) : Close (atHash Z) (teller S limits.batches) (telling S leak limits) limits.queries ε := by
  refine ⟨fun _ => rfl, fun _ _ _ => rfl, shows_real Z, S.world leak limits.batches, fun l b => l.length < limits.batches ∧ limits.admits b.mode (b.members.map (·.1)), _, rfl, shows_ideal _,
    ⟨fun past σ τ => σ.1 = τ ∧ Kept leak past σ.2, lift_left fun _ => ⟨rfl, rfl, rfl, .nil⟩, ?_, ?_, ?_⟩, fun _ _ _ a => by simpa using a.1, fun _ _ => And.left, fun sched adv fits bounded => ?_⟩
  · rintro l σ _ q ⟨rfl, r⟩; exact lift_left fun _ => ⟨rfl, rfl, r⟩
  · rintro l σ _ b ⟨_, a⟩ ⟨rfl, r⟩ ⟨-, ⟨⟩, told⟩; exact batch_told r told
  · rintro l ⟨σ, later⟩ _ i w c ⟨rfl, r⟩ e; rw [ask_told r e]; exact lift_left fun _ => ⟨rfl, rfl, r⟩
  obtain ⟨a, b⟩ := zk ⟨sched, adv, _, fun u b m => (fits u b m).2, bounded, le_rfl⟩
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left] at b
  exact ⟨by simp only [← run_experiment]; exact a, fun u m => not_not.1 (b m)⟩

/-- For a simulator per ask, the value at the ask is enough. -/
theorem enough_perAsk {S : ServiceSimulator I A C} {leak past i w c b} (e : past[i]? = some b) (k : ∀ t ∈ (leak b).support, t.2 w = c) : Enough S.perAsk leak past i w fun _ => c :=
  ⟨b, e, fun t m σ => congrArg (S.ask σ i w) (k t m)⟩

end Proofs.Bridge
