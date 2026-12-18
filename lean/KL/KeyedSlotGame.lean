-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedSlotGame.lean: a world whose parts are cut, and two worlds that differ only at inputs under hidden draws. -/
import KL.KeyedSlot
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.OwnSlot
open VerifiableInference Prob Later
open Ride (expect_swap expect_le_one event_eq)
local notation "Batch" => VerifiableInference.Batch
variable {I : Interface} {X A B A' B' : Type}
section
variable {m : Type → Type} [Monad m] (cut : I.Part → I.Part)
def cutWorld (W : World m I) : World m I := { W with part σ i a := W.part σ i a >>= fun made => pure (made.1.map cut, made.2) }
def cutView (v : ServiceView I) : ServiceView I := { v with parts := v.parts.map fun x => (x.1, x.2.1, x.2.2.map cut) }
def cutParty : Adversary I → Adversary I
  | .stop => .stop
  | .query y next => .query y fun d => cutParty (next d)
  | .sample b next => .sample b fun d => cutParty (next d)
  | .nextBatch next => .nextBatch fun s => cutParty (next s)
  | .askPart i a next => .askPart i a fun p => cutParty (next (p.map cut))
theorem cut_bounded : ∀ (D : Adversary I) q p s, D.Bounded q p s → (cutParty cut D).Bounded q p s
  | .stop, _, _, _, _ => trivial
  | .query _ next, _, _, _, b => ⟨b.1, fun d => cut_bounded (next d) _ _ _ (b.2 d)⟩
  | .sample _ next, _, _, _, b => fun d => cut_bounded (next d) _ _ _ (b d)
  | .nextBatch next, _, _, _, b => fun d => cut_bounded (next d) _ _ _ (b d)
  | .askPart _ _ next, _, _, _, b => ⟨b.1, b.2.1, fun d => cut_bounded (next _) _ _ _ (b.2.2 _)⟩
theorem cut_steps [LawfulMonad m] (W : World m I) (sched) : ∀ (D : Adversary I) n v σ,
    (cutWorld cut W).steps sched D n (cutView cut v) σ = cutView cut <$> W.steps (fun v => sched (cutView cut v)) (cutParty cut D) n v σ
  | .stop, _, _, _ | .nextBatch _, 0, _, _ => (map_pure ..).symm
  | .query y next, _, v, _ => by rw [cutParty, World.steps, World.steps, map_bind]; exact bind_congr fun x => cut_steps W sched (next _) _ { v with queryLog := v.queryLog ++ [(y, x.1)] } _
  | .sample _ next, _, v, _ => by rw [cutParty, World.steps, World.steps, map_bind]; exact bind_congr fun x => cut_steps W sched (next _) _ { v with randomSamples := v.randomSamples ++ [x.val] } _
  | .nextBatch next, n + 1, v, _ => by
    rw [cutParty, World.steps, World.steps]
    cases sched (cutView cut v)
    exacts [(map_pure ..).symm, by rw [map_bind]; exact bind_congr fun x => cut_steps W sched (next _) _ { v with batches := v.batches ++ [x.1] } _]
  | .askPart _ _ next, _, _, _ => by
    rw [cutParty, World.steps, World.steps, map_bind]
    refine (bind_assoc ..).trans (bind_congr fun x => (pure_bind ..).trans (.trans ?_ (cut_steps W sched (next _) ..)))
    simp only [cutView, List.map_append, List.map_singleton]
theorem cut_experiment [LawfulMonad m] (W : World m I) (sched D n) :
    (cutWorld cut W).experiment sched D n = cutView cut <$> W.experiment (fun v => sched (cutView cut v)) (fun c p => cutParty cut (D c p)) n := by
  rw [World.experiment, World.experiment, map_bind]; exact bind_congr fun x => cut_steps cut W sched _ _ { commitment := x.1, published := x.2.1 } _
def cutRun {limits} (run : Run I limits) : Run I limits :=
  ⟨fun v => run.scheduler (cutView cut v), fun c p => cutParty cut (run.adversary c p), run.batchCount, fun _ => run.fits _, fun c p => cut_bounded cut _ _ _ _ (run.bounded c p), run.few⟩
end
theorem undrawn {A B : Type} {a : PMF A} {b : PMF B} {p : PMF X} {R} (k : Over a b fun x y => R x (y, [])) : Over a (b.bind fun y => (draws (List.replicate 0 p)).map (y, ·)) R :=
  (k.map (f := id) (g := (·, [])) fun _ _ r => r).of (PMF.map_id _).symm (congrArg _ (funext fun _ => PMF.pure_map ..))
/-- "Ahead n z σ τ": with n batches to come, σ answers as τ but at inputs that hit a draw in z. -/
structure Shut (W W' : World PMF I) (p : PMF X) (Hit : BitString → Set X) (count all : ℕ) where
  Ahead : ℕ → List X → W.State → W'.State → Prop
  few : ∀ n z σ τ, Ahead n z σ τ → z.length ≤ all
  start : Over W.start W'.start fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Ahead count [] a.2.2 b.2.2
  draw : W.draw = W'.draw
  query : ∀ n z σ τ y, Ahead n z σ τ → (∀ x ∈ z, x ∉ Hit y) → Over (W.query σ y) (W'.query τ y) fun a b => a.1 = b.1 ∧ Ahead n z a.2 b.2
  batch : ∀ τ b, ∃ k, ∀ n z σ, Ahead (n + 1) z σ τ → Over (W.batch σ b) ((W'.batch τ b).bind fun b => (draws (List.replicate k p)).map (b, ·)) fun a b => a.1 = b.1.1 ∧ Ahead n (z ++ b.2) a.2 b.1.2
  part : ∀ τ i ask, ∃ k, ∀ n z σ, Ahead n z σ τ → Over (W.part σ i ask) ((W'.part τ i ask).bind fun b => (draws (List.replicate k p)).map (b, ·)) fun a b => a.1 = b.1.1 ∧ Ahead n (z ++ b.2) a.2 b.1.2
variable {W W' : World PMF I} {p : PMF X} {Hit : BitString → Set X} {count all : ℕ} (g : Shut W W' p Hit count all) {δ : ℝ≥0∞} (rare : ∀ y, eventProbability p (Hit y) ≤ δ)
  (sched : ServiceView I → Option (Batch I.Mode)) (F : ServiceView I → ℝ≥0∞)
def worst (D : Adversary I) (n v τ z) := ⨆ σ, ⨆ _ : g.Ahead n z σ τ, expect (W.steps sched D n v σ) F
include rare
theorem steps (one : ∀ v, F v ≤ 1) : ∀ (D : Adversary I) n v q r s τ k, D.Bounded q r s →
    expect (draws (List.replicate k p)) (worst g sched F D n v τ) ≤ expect (W'.steps sched D n v τ) F + q * (all * δ)
  | .stop, _, _, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _, _, _ => ((expect_mono _ fun z => iSup₂_le fun _ _ => le_rfl).trans_eq (expect_const ..)).trans le_self_add
  | .query _ _, _, _, 0, _, _, _, _, b => absurd b.1 (lt_irrefl _)
  | .query y next, n, v, q + 1, _, _, τ, k, b => by
    by_cases le : k ≤ all; swap
    · refine ((expect_mono_support _ (G := fun _ => 0) fun z u => iSup₂_le fun σ t => absurd (g.few _ _ _ _ t) ?_).trans_eq (expect_const ..)).trans zero_le
      rwa [draws_length u, List.length_replicate]
    refine (miss (c := all * δ) (g := fun z => expect (W'.query τ y) fun a => worst g sched F (next a.1) n { v with queryLog := v.queryLog ++ [(y, a.1)] } a.2 z) (fun _ => iSup₂_le fun _ _ => expect_le_one _ one)
      ((draws_rare _ fun _ m => List.eq_of_mem_replicate m ▸ rare y).trans (by rw [List.length_replicate]; gcongr)) fun z good => iSup₂_le fun σ t => ?_).trans ?_
    · erw [expect_bind]
      refine g.query _ _ _ _ y t (fun x m c => good ⟨x, m, c⟩) _ _ ?_
      rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, r⟩
      exact le_iSup₂_of_le _ r le_rfl
    · erw [expect_swap, expect_bind]
      refine (add_le_add_left (more fun a _ => steps one (next a.1) n _ q _ _ a.2 k (b.2 _)) _).trans (le_of_eq ?_)
      rw [add_assoc, ← add_one_mul, ← Nat.cast_succ]
  | .sample d next, n, v, q, _, _, τ, k, b => by
    refine (expect_mono _ (G := fun z => expect (W'.draw d) fun a => worst g sched F (next a) n { v with randomSamples := v.randomSamples ++ [a.val] } τ z) fun z => iSup₂_le fun σ t => ?_).trans ?_
    · erw [expect_bind, g.draw]; exact expect_mono _ fun a => le_iSup₂_of_le σ t le_rfl
    · erw [expect_swap, expect_bind]; exact more fun a _ => steps one (next a) n _ q _ _ τ k (b _)
  | .nextBatch next, n + 1, v, q, _, _, τ, k, b => by
    rw [World.steps]
    cases e : sched v with
    | none => exact ((expect_mono _ fun z => iSup₂_le fun _ _ => by rw [World.steps, e]).trans_eq (expect_const ..)).trans le_self_add
    | some t' =>
    obtain ⟨j, lies⟩ := g.batch τ t'
    refine (expect_mono _ (G := fun z => expect (W'.batch τ t') fun a => expect (draws (List.replicate j p)) fun z' => worst g sched F (next a.1) n { v with batches := v.batches ++ [a.1] } a.2 (z ++ z'))
      fun z => iSup₂_le fun σ t => ?_).trans ?_
    · erw [World.steps, e, expect_bind]
      refine (lies n z σ t _ (fun a => worst g sched F (next a.1.1) n { v with batches := v.batches ++ [a.1.1] } a.1.2 (z ++ a.2)) ?_).trans_eq (by simp only [expect_bind, expect_map])
      rintro ⟨_, _⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, r⟩
      exact le_iSup₂_of_le _ r le_rfl
    · erw [expect_swap, expect_bind]
      refine more fun a _ => le_of_eq_of_le ?_ (steps one (next a.1) n _ q _ _ a.2 (k + j) (b _))
      rw [List.replicate_add, draws_append, expect_bind]; simp only [expect_map]
  | .askPart i x next, n, v, q, _, _, τ, k, b => by
    obtain ⟨j, lies⟩ := g.part τ i x
    refine (expect_mono _ (G := fun z => expect (W'.part τ i x) fun a => expect (draws (List.replicate j p)) fun z' => worst g sched F (next a.1) n { v with parts := v.parts ++ [(i, x, a.1)] } a.2 (z ++ z'))
      fun z => iSup₂_le fun σ t => ?_).trans ?_
    · erw [expect_bind]
      refine (lies n z σ t _ (fun a => worst g sched F (next a.1.1) n { v with parts := v.parts ++ [(i, x, a.1.1)] } a.1.2 (z ++ a.2)) ?_).trans_eq (by simp only [expect_bind, expect_map])
      rintro ⟨_, _⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, r⟩
      exact le_iSup₂_of_le _ r le_rfl
    · erw [expect_swap, expect_bind]
      refine more fun a _ => le_of_eq_of_le ?_ (steps one (next a.1) n _ q _ _ a.2 (k + j) (b.2.2 _))
      rw [List.replicate_add, draws_append, expect_bind]; simp only [expect_map]
include g
theorem near {D q r} (b : ∀ c u, Adversary.Bounded (D c u) q r 0) : statisticalDistance (eventProbability (W.experiment sched D count)) (eventProbability (W'.experiment sched D count)) ≤ q * (all * δ) := by
  have le E : pr (W.experiment sched D count) E ≤ pr (W'.experiment sched D count) E + q * (all * δ) := by
    rw [show ∀ p, pr p E = _ from (event_eq · E), show ∀ p, pr p E = _ from (event_eq · E)]
    erw [expect_bind, expect_bind, ← expect_const W'.start (q * _), ← expect_add]
    refine g.start _ _ ?_
    rintro ⟨c, u, σ⟩ ⟨_, _, τ⟩ ⟨rfl, rfl, t⟩
    refine le_trans ?_ (steps g rare sched (E.indicator 1) (fun v => Set.indicator_le_self' (fun _ _ => zero_le_one) v) _ count _ _ _ _ τ 0 (b c u))
    erw [expect_pure]; exact le_iSup₂_of_le σ t le_rfl
  refine iSup_le fun E => max_le (tsub_le_iff_left.2 (le E)) (tsub_le_iff_left.2 ((ENNReal.add_le_add_iff_right (pr_ne_top _ Eᶜ)).1 ((pr_add_compl ..).trans_le ?_)))
  rw [add_assoc, add_comm (_ * _)]
  exact (pr_add_compl _ E).symm.trans_le (add_le_add le_rfl (le _))
omit g
/-- From the whole parts to their cuts, by a simulator that is told less. -/
theorem trimmed {S : ServiceSimulator I A B} {S' : ServiceSimulator I A' B'} {s : Service I} {leak leak' limits ε} (cut) (zk : ZeroKnowledgeBy S s leak limits ε)
    (shut : ∀ n ≤ limits.batches, Shut (cutWorld cut (S.world leak n)) (S'.world leak' n) p Hit n all) (steady : S'.AnswersConsistently leak' limits) :
    ZeroKnowledgeBy S' (s.trimming cut) leak' limits (ε + limits.queries * (all * δ)) := fun run => by
  refine ⟨(Extending.triangle _ _ _).trans (add_le_add ?_ (near (shut _ run.few) rare _ run.bounded)), steady run⟩
  rw [show (s.trimming cut).world = cutWorld cut s.world from rfl, cut_experiment, cut_experiment]
  exact near_map _ (zk (cutRun cut run)).1
end FlashProve.Compiler.OwnSlot
