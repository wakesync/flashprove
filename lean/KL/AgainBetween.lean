-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainBetween.lean: the world in which the further tries' steps are made from their stand-ins. -/
import KL.AgainMany
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Again.Hop
open VerifiableInference Ride Counted Star Kits
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
open Function Plan
variable {Report Tail X : Type} [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} {D : Plan K} {bounds sizes moves once asks} (good : D.Good bounds sizes moves once asks)
omit good in
/-- Secrets, tails for them and for the blank ones, points and coins. -/
structure At (D : Plan K) where
  x : K.Secrets
  T : Bool → Fin K.k → List Bytes → Tail
  z : Fin K.k → Digest
  τ : D.Tie → Tosses
variable (G : At D)
abbrev fixed (e : Fin K.n) : Fixed (K.life e) := ⟨G.x e, fun b c => G.T b (K.of e c), G.z ∘ K.of e, fun c => G.τ (⟨e, 0⟩, c)⟩
abbrev toys (e : Fin K.n) : Many (K.life e) := many (fixed G e) (fun i c => G.τ (⟨e, i⟩, c)) (D.graft e) (good.retry e).few
abbrev Draws (D : Plan K) : Type := ∀ e, (Fin (D.tries e + 1) → (K.life e).T.Randomness) × Salts
abbrev Ahead (D : Plan K) : Type := Draws D × (Fin K.k → Bytes × Bytes) × (Fin K.n → List Bytes)
def ahead : RA (Ahead D) := (each fun e => (toys good G e).honest.sample).bind fun r => (each fun _ => pair).bind fun ν => (each fun e => (drawString (K.life e).pieces).asExperimentStep).bind fun S => .done (r, ν, S)
abbrev Steps (D : Plan K) : Type := ∀ e, Fin (D.tries e) → Fin 2 → List Star.Step
variable (b : Bool)
def All (w : Ahead D) : Prop := ∀ e, (toys good G e).Keeps b (w.1 e).1 (w.2.2 e)
def pairs (w : Ahead D) (e) (i : Fin (D.tries e)) (j : Fin 2) := if k : All good G b w then some (pairOf (F := try' (fixed G e) (fun i c => G.τ (⟨e, i⟩, c)) i.succ) (c := j != 0) (good.kits.life e) ((k e).2 i _)) else none
def further (other : Bool) (w : Ahead D) : RA (Steps D) := each fun e => each fun i => each fun j => let A := K.life e; let P := A.part (j != 0)
  (pairs good G b w e i j).elim (.done []) fun y => fresh A.trees A.leaves (G.τ (⟨e, i.succ⟩, j != 0)) P.anchor.1 P.sealName (y.s other)
def sealing (ν : Bytes × Bytes) : DA Bytes := (nothing ν.1).bind fun y => hash (Kits.sealInput ν.2 y)
variable {c : Star.Layer K.face} (φ : (∀ e, (K.life e).Begun) → c.State) (f : D.Files → X) {limits : Limits K.face.Mode} (run : Run (K.face.also X) limits) (more : D.Told → RA (Option ((D.Tie → Bytes) × Entries)))
omit good G b in
def finish (r : D.Own) (S : Fin K.n → List Bytes) (y : Fin D.count → Option ((Bytes × List Star.Step) × (Bytes → Release ℕ))) : RA (Option (ServiceView (K.face.also X))) :=
  if all : ∀ p, (y (D.spot.symm p)).isSome then (more (S, fun p => ((y _).get (all p)).1)).bind fun w => w.elim (.done none) fun w =>
    (rest φ f run r S (fun p => ((y _).get (all p)).2 (w.1 p)) w.2).bind fun v => .done (some v)
  else .done none
def made (w : Ahead D) (L : Steps D) (sealed : Fin K.k → Bytes) (p : D.Tie) := let e := p.1.1; let A := K.life e; let o := (w.1 e).1; let r := (D.graft e (o 0) (o p.1.2), (w.1 e).2); let y := (fixed G e).secret b; let t := G.T b (under p) (w.2.2 e)
  thinWith A p.2 y t r (w.2.2 e) (G.z (under p)) (G.τ p) (sealed (under p)) (Fin.cases (steps (G.τ p) (A.part p.2).anchor.1 (A.part p.2).sealName (A.attempts p.2 y t r (w.2.2 e) (G.z (under p)) false).2 0 []) (fun i => pure (L e i (side p.2))) p.1.2)
def behind (w : Ahead D) (L : Steps D) : RA (Option (ServiceView (K.face.also X))) := (each fun j => (sealing (w.2.1 j)).asExperimentStep).bind fun sealed =>
  (each fun v => (made G b w L sealed (D.spot v)).asExperimentStep).bind (finish φ f run more (fun e i => ((w.1 e).1 i, (w.1 e).2)) w.2.2)
def between (other : Bool) := (ahead good G).bind fun w => (further good G b other w).bind (behind G b φ f run more w)
theorem made_some {w : Ahead D} {L sealed h} : (∀ p, ((made G b w L sealed p).evaluate h).isSome) ↔ All good G b w := by
  simp only [made, thinWith_at, Option.isSome_ite, All, keeps_iff]
  exact ⟨fun k e i c => k (⟨e, i⟩, c), fun k p => k p.1.1 p.1.2 p.2⟩
theorem finish_none {r S y} (no : ¬∀ p, (y (D.spot.symm p)).isSome) : finish φ f run more r S y = .done none := dif_neg no
omit good G b in
theorem finish_congr {r r' : D.Own} {S y} (e : ∀ e, r e 0 = r' e 0) : finish φ f run more r S y = finish φ f run more r' S y := by simp only [finish, rest, e]
omit good G b in
theorem after_eq (x tails z τ r sealed) : after φ f run x tails z τ more r sealed = (each fun e => (drawString (K.life e).pieces).asExperimentStep).bind fun S =>
    (each fun v => let p := D.spot v; ((K.life p.1.1).thin p.2 (x _) (tails (under p) (S p.1.1)) (tried r p) (S p.1.1) (z (under p)) (τ p) (sealed (under p))).asExperimentStep).bind (finish φ f run more r S) := by unfold after finish; rfl
omit good G b in
abbrev salts (D : Plan K) (e : Fin K.n) : RA (Fin (D.tries e) → Unit × Salts) := each fun _ => withSalts (.done ()) (K.life e).trees (K.life e).leaves 32
omit good G b in
def joined (r : Draws D) (σ : ∀ e, Fin (D.tries e) → Unit × Salts) : D.Own := fun e i => ((r e).1 i, Fin.cases (r e).2 (σ e · |>.2) i)
omit b in
theorem own_eq (h) : D.own.run h = ((each fun e => (toys good G e).honest.sample).run h).bind fun r => ((each (salts D)).run h).map (joined (D := D) r) := by
  rw [Plan.own, each_map (h := h) (f := fun e => (toys good G e).honest.sample.bind fun o => (salts D e).bind fun σ => .done (o, σ)) (fun e y i => (y.1.1 i, Fin.cases y.1.2 (y.2 · |>.2) i)) fun e => ?_, each_pair, PMF.map_bind]
  · exact congrArg _ (funext fun _ => PMF.map_comp ..)
  rw [own_law (F := fixed G e) (υ := fun i c => G.τ (⟨e, i⟩, c)) (g := D.graft e) (few := (good.retry e).few) (good.kits.life e)]
  simp only [salts, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.map_bind, PMF.pure_map]
omit good G b in
theorem seals_eq (n h) : (each fun _ : Fin n => (drawBytes 32).bind fun a => (drawBytes 32).bind fun b => ((nothing a).bind fun y => hash (Kits.sealInput b y)).asExperimentStep).run h = ((each fun _ => Kits.pair).run h).map fun ν j => (sealing (ν j)).evaluate h :=
  each_map (fun _ ν => (sealing ν).evaluate h) fun _ => by
    simp only [Kits.pair, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.map_bind, PMF.pure_map]; rfl
def stepsBy (h : Hash) (w : Ahead D) (e) (i : Fin (D.tries e)) (σ : Salts) (c : Bool) : List Star.Step := let P := (K.life e).part c
  (steps (G.τ (⟨e, i.succ⟩, c)) P.anchor.1 P.sealName ((attempt (try' (fixed G e) (fun i c => G.τ (⟨e, i⟩, c)) i.succ) c (w.2.2 e) (b, D.graft e ((w.1 e).1 0) ((w.1 e).1 i.succ))).salted (half c σ ⟨2, ·⟩)) 0 []).evaluate h
def stepsAt (h : Hash) (w : Ahead D) (σ : ∀ e, Fin (D.tries e) → Unit × Salts) : Steps D := fun e i j => stepsBy G b h w e i (σ e i).2 (j != 0)
omit good G b in
theorem side_flag (c : Bool) : (side c != 0) = c := by cases c <;> decide
include good in
theorem made_eq (h) (w : Ahead D) (σ sealed) (p : D.Tie) : ((K.life p.1.1).thin p.2 ((fixed G p.1.1).secret b) (G.T b (under p) (w.2.2 p.1.1)) (tried (joined w.1 σ) p) (w.2.2 p.1.1) (G.z (under p)) (G.τ p) (sealed (under p))).evaluate h =
    (made G b w (stepsAt G b h w σ) sealed p).evaluate h := by
  obtain ⟨⟨e, i⟩, c⟩ := p
  have low n (lt : n % 4 < 2) j a u : half c (grafted a u) (n, j) = half c a (n, j) := by cases c <;> simp [half, grafted, KL.upper, lt]
  rw [thin_eq, made, thinWith_at, thinWith_at]
  dsimp only [tried, Plan.join]
  rw [copied_eq (good.retry e) c _ (joined w.1 σ e 0).1 (joined w.1 σ e i).1 ((w.1 e).1 i) (grafted (joined w.1 σ e 0).2 (joined w.1 σ e i).2) (w.1 e).2 _ (low 1 (by decide) · _ _)]
  refine if_congr .rfl (congrArg (fun l => some ((_, l), _)) ?_) rfl
  refine Fin.cases ?_ (fun i => ?_) i
  · exact congrArg (fun σ => (steps _ _ _ ((K.life e).attempts _ _ _ (_, σ) _ _ false).2 0 []).evaluate h) (funext fun _ => ite_self _)
  have high a u : (fun j => half c (grafted a u) (2, j)) = fun j => half c u (2, j) := funext fun j => by cases c <;> simp [half, grafted, KL.upper]
  refine Eq.trans ?_ (congrArg (stepsBy G b h w e i (σ e i).2) (side_flag c).symm)
  exact congrArg (fun σ => (steps _ _ _ (Strategy.salted _ σ) 0 []).evaluate h) (high ..)
theorem further_eq (h) {w : Ahead D} (k : All good G b w) : (further good G b false w).run h = ((each (salts D)).run h).map (stepsAt G b h w) :=
  each_map (f := salts D) (fun e (σ : Fin (D.tries e) → Unit × Salts) i (j : Fin 2) => stepsBy G b h w e i (σ i).2 (j != 0)) fun e => each_map (fun i (σ : Unit × Salts) (j : Fin 2) => stepsBy G b h w e i σ.2 (j != 0)) fun i => by
  simp only [pairs, dif_pos k, Option.elim]
  exact fresh_law (fun c => G.τ (⟨e, i.succ⟩, c)) (fun c => ((K.life e).part c).anchor.1) (fun c => ((K.life e).part c).sealName) (fun c => attempt (try' (fixed G e) (fun i c => G.τ (⟨e, i⟩, c)) i.succ) c (w.2.2 e) (b, D.graft e ((w.1 e).1 0) ((w.1 e).1 i.succ))) h
theorem behind_at (h) (w : Ahead D) (L) : (behind G b φ f run more w L).run h = (finish φ f run more (fun e i => ((w.1 e).1 i, (w.1 e).2)) w.2.2 fun v => (made G b w L (fun j => (sealing (w.2.1 j)).evaluate h) (D.spot v)).evaluate h).run h := by
  rw [behind, Ride.run_bind, each_sure, PMF.pure_bind, Ride.run_bind, each_sure, PMF.pure_bind]
theorem behind_none (h) {w : Ahead D} (no : ¬All good G b w) (L) : (behind G b φ f run more w L).run h = PMF.pure none := by
  rw [behind_at, finish_none _ _ _ _ fun all => no ((made_some good G b).1 fun p => by simpa using all p)]; rfl
omit b in
theorem ahead_at (h) : (ahead good G).run h = ((each fun e => (toys good G e).honest.sample).run h).bind fun r => ((each fun _ => Kits.pair).run h).map fun ν => (r, ν, fun e => (drawString (K.life e).pieces).evaluate h) := by
  simp only [ahead, Ride.run_bind, each_sure, PMF.pure_bind]; rfl
theorem middle_eq (h) : (middle φ f run (fun e => (fixed G e).secret b) (G.T b) G.z G.τ more).run h = (between good G b φ f run more false).run h := by
  rw [middle, between, Ride.run_bind, Ride.run_bind, own_eq good G, ahead_at, PMF.bind_bind, PMF.bind_bind]
  refine congrArg _ (funext fun r => ?_)
  simp only [PMF.bind_map, Ride.run_bind, seals_eq, comp_def]
  refine (PMF.bind_comm ..).trans (congrArg _ (funext fun ν => ?_))
  let w : Ahead D := (r, ν, fun e => (drawString (K.life e).pieces).evaluate h)
  refine Eq.trans (b := ((each (salts D)).run h).bind fun σ => (behind G b φ f run more w (stepsAt G b h w σ)).run h) (congrArg _ (funext fun σ => ?_)) ?_
  · rw [behind_at, after_eq, Ride.run_bind, each_sure, PMF.pure_bind, Ride.run_bind, each_sure, PMF.pure_bind, finish_congr φ f run more (r' := fun e i => ((r e).1 i, (r e).2)) fun _ => rfl]
    exact congrArg (fun y => (finish φ f run more (fun e i => ((r e).1 i, (r e).2)) w.2.2 y).run h) (funext fun v => made_eq good G b h w σ (fun j => (sealing (ν j)).evaluate h) (D.spot v))
  by_cases k : All good G b w
  · rw [further_eq good G b h k, PMF.bind_map]; rfl
  simp only [behind_none good G b φ f run more h k, PMF.bind_const]
  exact ((congrArg _ (funext fun _ => behind_none good G b φ f run more h k _)).trans (PMF.bind_const ..)).symm
omit good G b in
theorem count_eq : D.count = 2 * K.n + 2 * ∑ e, D.tries e := by simp [Plan.count, Finset.sum_add_distrib]; ring
def swapping (D : Plan K) (sizes : ProverSizes) (moves once asks b q : ℕ) : ℝ≥0∞ := D.count * swapError 0 moves once (q + b * turn sizes once asks + (K.n + K.k + D.count) * (10 * once + 10))
theorem further_asks (other) (w : Ahead D) (e i j) : ((pairs good G b w e i j).elim (.done []) fun y => fresh (K.life e).trees (K.life e).leaves (G.τ (⟨e, i.succ⟩, j != 0)) ((K.life e).part (j != 0)).anchor.1 ((K.life e).part (j != 0)).sealName (y.s other)).QueryBound once := by
  cases pairs good G b w e i j; exacts [trivial, fresh_asks _ _ _ (Pair.neat _ other).choose_spec.2.asks]
theorem further_under {q Q} (le : q + 3 * D.count * once ≤ Q) : Under q (D.count * swapError 0 moves once Q) (further good G b false) (further good G b true) := by
  let N := ∑ e, D.tries e; have count : D.count = 2 * K.n + 2 * N := count_eq
  have most e : D.tries e ≤ N := Finset.single_le_sum (f := D.tries) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  have sum n : ∑ _ : Fin n, ∑ _ : Fin 2, once = n * (2 * once) := by simp
  have small e : q + ∑ e, ∑ _ : Fin (D.tries e), ∑ _ : Fin 2, once + ∑ _ : Fin (D.tries e), ∑ _ : Fin 2, once + ∑ _ : Fin 2, once ≤ Q := by
    have := Nat.mul_le_mul_right (2 * once) (most e); have := Nat.mul_le_mul_right (2 * once) e.pos
    simp only [sum, ← Finset.sum_mul]; rw [count] at le; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    show q + N * (2 * once) + _ + _ ≤ Q; nlinarith
  let side (other : Bool) (e i j) (w : Ahead D) : RA (List Star.Step) := (pairs good G b w e i j).elim (.done []) fun y => fresh (K.life e).trees (K.life e).leaves (G.τ (⟨e, i.succ⟩, j != 0)) ((K.life e).part (j != 0)).anchor.1 ((K.life e).part (j != 0)).sealName (y.s other)
  have inner e i := under_all (q := q + ∑ e, ∑ _ : Fin (D.tries e), ∑ _ : Fin 2, once + ∑ _ : Fin (D.tries e), ∑ _ : Fin 2, once) (a := side false e i) (b := side true e i) (c := fun _ => once) (ε := fun _ => swapError 0 moves once Q)
    (fun j _ _ pre u k p p' v => swap _ _ _ (good.kits.life e).within.two Q pre (fun w => pairs good G b (u w) e i j) k p p' (v.trans (small e))) fun j w => ⟨further_asks good G b false w e i j, further_asks good G b true w e i j⟩
  have mid e := under_all (q := q + ∑ e, ∑ _ : Fin (D.tries e), ∑ _ : Fin 2, once) (a := fun i w => each (side false e i · w)) (b := fun i w => each (side true e i · w)) (fun i => (inner e i).1) fun i => (inner e i).2
  intro W V pre u k p p' v a a' E
  refine ((under_all (q := q) (a := fun e w => each fun i => each (side false e i · w)) (b := fun e w => each fun i => each (side true e i · w)) (fun e => (mid e).1) fun e => (mid e).2).1 pre u k p p' v a a' E).trans (add_le_add le_rfl ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← Finset.sum_mul]
  refine mul_le_mul_left ?_ _
  rw [count]; push_cast [N]; rw [mul_comm]; exact le_add_self
omit b in
theorem ahead_asks : (ahead good G).QueryBound (K.n * once) :=
  Nat.zero_add (K.n * once) ▸ ManyProofsKit.qb_bind (qb_each (c := 0) fun e => Many.quiet (qb_each (c := 0) fun _ => (good.kits.life e).small.draws.1)) fun _ => Nat.zero_add (K.n * once) ▸
    ManyProofsKit.qb_bind (qb_each (c := 0) fun _ => pair_quiet) fun _ => qb_done (qb_each fun e => FewAlg.queryBound (few_le (few_strings _) (good.kits.life e).plain.2.1)) _
omit good G b in
theorem few_sealing (ν) : Few (sealing ν) 10 Any := by
  repeat refine ⟨by decide, fun _ => ?_⟩
  trivial
variable {φ more} {cost : ℕ} (tame : Tame φ (turn sizes once asks)) (few : ∀ y, (more y).QueryBound cost)
include tame few
include good in
theorem behind_asks (w : Ahead D) (L) : (behind G b φ f run more w L).QueryBound (K.k * 10 + (D.count * (2 * once + 2) + (cost + (limits.queries + limits.batches * turn sizes once asks)))) := by
  refine ManyProofsKit.qb_bind (qb_each fun _ => FewAlg.queryBound (few_sealing _)) fun _ => ManyProofsKit.qb_bind (qb_each fun v => FewAlg.queryBound (few_thinWith (good.kits.life _) _ _ _ _ _ _ _ _ ?_)) fun y => ?_
  · exact Fin.cases ((few_along _ _ _ _ 0 once ⟨[], 0, []⟩ [] [] (Life.few_attempts (good.kits.life _) ..)).1 []) (fun _ => done trivial) (D.spot v).1.2
  unfold finish; split; swap; · trivial
  refine ManyProofsKit.qb_bind (few _) fun w => ?_
  cases w; exacts [trivial, qb_done (qb_done (tame.bound ..) _) _]
/-- **The further tries change to their stand-ins.** -/
theorem swapped (E) : VerifiableInference.Prob (middle φ f run (fun e => (fixed G e).secret b) (G.T b) G.z G.τ more) E ≤
    VerifiableInference.Prob (between good G b φ f run more true) E + swapping D sizes moves once asks limits.batches (limits.queries + cost) := by
  rw [show VerifiableInference.Prob (middle ..) E = _ from MeasureTheory.lintegral_congr fun h => congrArg (eventProbability · E) (middle_eq good G b φ f run more h)]
  exact further_under good G b (by nlinarith) (ahead good G) id _ _ _ le_rfl (ahead_asks good G) (behind_asks good G b f run tame few) E
end FlashProve.Compiler.Again.Hop
