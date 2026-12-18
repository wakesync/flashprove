-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysToyRelabel.lean: Renaming of KL/KeysToyKit, where files are read with the commitment. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.KeysToyRun
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Kits
open Function (comp_def)
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "Batch" => VerifiableInference.Batch
structure Relabel (I J : Interface) where
  mode : J.Mode → I.Mode
  published : Commitment → I.Published → J.Published
  file : Commitment → I.BatchFile → J.BatchFile
  package : I.Package → J.Package
  ask : J.Ask → I.Ask
  part : I.Part → J.Part
namespace Relabel
variable {I J : Interface} (ρ : Relabel I J)
def shown (c : Commitment) (b : Batch J.Mode) (y : Shown I) : Shown J := (b.mode, ρ.file c y.2.1, y.2.2.map (Prod.map id ρ.package))
def world (W : World RandomizedOracleAlgorithm I) : World RandomizedOracleAlgorithm J :=
  ⟨Commitment × W.State, W.start.bind fun s => .done (s.1, ρ.published s.1 s.2.1, s.1, s.2.2), W.draw, fun σ x => (W.query σ.2 x).bind fun y => .done (y.1, σ.1, y.2),
    fun σ b => (W.batch σ.2 ⟨ρ.mode b.mode, b.members⟩).bind fun y => .done (ρ.shown σ.1 b y.1, σ.1, y.2), fun σ i a => (W.part σ.2 i (ρ.ask a)).bind fun y => .done (y.1.map ρ.part, σ.1, y.2)⟩
variable (c : Commitment) (sched : ServiceView J → Option (Batch J.Mode))
def tree : Adversary J → ℕ → ServiceView J → Posting.Tree I (ServiceView J)
  | .stop, _, v | .nextBatch _, 0, v => .stop v
  | .query x next, κ, v => .query x fun d => tree (next d) κ { v with queryLog := v.queryLog ++ [(x, d)] }
  | .sample b next, κ, v => .sample b fun d => tree (next d) κ { v with randomSamples := v.randomSamples ++ [d.val] }
  | .nextBatch next, κ + 1, v => (sched v).elim (.stop v) fun b => .nextBatch v ⟨ρ.mode b.mode, b.members⟩ fun y => tree (next (ρ.shown c b y)) κ { v with batches := v.batches ++ [ρ.shown c b y] }
  | .askPart t a next, κ, v => .askPart t (ρ.ask a) fun p => tree (next (p.map ρ.part)) κ { v with parts := v.parts ++ [(t, a, p.map ρ.part)] }
theorem tree_out (W) : ∀ (D : Adversary J) κ v s, (ρ.tree c sched D κ v).out W κ s = (ρ.world W).steps sched D κ v (c, s)
  | .stop, _, _, _ | .nextBatch _, 0, _, _ => by simp only [tree]; rfl
  | .sample _ next, κ, _, _ => by rw [tree, World.steps]; exact congrArg _ (funext fun i => tree_out W (next i) κ ..)
  | .query x next, κ, _, _ => by rw [tree, World.steps]; exact Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun y => (tree_out W (next _) κ ..).symm)))
  | .nextBatch next, κ + 1, v, s => by
    rw [tree, World.steps]
    obtain _ | x := sched v; · rfl
    exact Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun y => (tree_out W (next _) κ ..).symm)))
  | .askPart t x next, κ, v, s => by rw [tree, World.steps]; exact Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun y => (tree_out W (next _) κ ..).symm)))
theorem tree_ok {ok : Batch I.Mode → Prop} (fits : ∀ v, ∀ b ∈ sched v, ok ⟨ρ.mode b.mode, b.members⟩) : ∀ (D : Adversary J) κ v q p s, D.Bounded q p s →
    (ρ.tree c sched D κ v).Batches ok ∧ (ρ.tree c sched D κ v).erase.Bounded q p s
  | .stop, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _ => by simp only [tree]; exact ⟨trivial, trivial⟩
  | .sample _ next, κ, _, _, _, _, b => have ih d v := tree_ok fits (next d) κ v _ _ _ (b d); ⟨fun d => (ih ..).1, fun d => (ih ..).2⟩
  | .query x next, κ, _, _, _, _, b => have ih d v := tree_ok fits (next d) κ v _ _ _ (b.2 d); ⟨fun d => (ih ..).1, b.1, fun d => (ih ..).2⟩
  | .askPart t a next, κ, _, _, _, _, b => have ih d v := tree_ok fits (next d) κ v _ _ _ (b.2.2 d); ⟨fun d => (ih ..).1, b.1, b.2.1, fun d => (ih ..).2⟩
  | .nextBatch next, κ + 1, v, _, _, _, b => by
    rw [tree]
    cases e : sched v; · exact ⟨trivial, trivial⟩
    have ih d v := tree_ok fits (next d) κ v _ _ _ (b d)
    exact ⟨⟨fits v _ e, fun _ => (ih ..).1⟩, fun _ => (ih ..).2⟩
theorem near {W W' : World RandomizedOracleAlgorithm I} {admits admits' b q p ε} (near : W.Near W' ⟨admits, b, q, p⟩ ε) (fits : ∀ m l, admits' m l → admits (ρ.mode m) l) : Below (ρ.world W) (ρ.world W') ⟨admits', b, q, p⟩ ε := fun run E => by
  have out (W) : (W.start.bind fun s => (ρ.tree s.1 run.scheduler (run.adversary s.1 (ρ.published s.1 s.2.1)) run.batchCount { commitment := s.1, published := ρ.published s.1 s.2.1 }).out W run.batchCount s.2.2) =
      (ρ.world W).experiment run.scheduler run.adversary run.batchCount := (congrArg _ (funext fun s => ρ.tree_out ..)).trans (by symm; exact Ride.assoc ..)
  rw [← out, ← out]
  exact tree_near near (fun c x => ρ.tree c run.scheduler (run.adversary c (ρ.published c x)) run.batchCount { commitment := c, published := ρ.published c x }) run.few
    (fun c x => ρ.tree_ok c _ (fun v b m => fits _ _ (run.fits v b m)) _ _ _ _ _ _ (run.bounded ..)) E
end Relabel

section
variable {I J : Interface} (ρ : Relabel I J) {limits : Limits J.Mode} {X Y X' Y' : Type}
theorem services_under {s : Service J} {s' : Service I} (R : Hash → Commitment → s.State → s'.State → Prop)
    (start : ∀ h, Lift (s.start.run h) (s'.start.run h) (fun c u v => u.1 = v.1 ∧ u.2.1 = ρ.published v.1 v.2.1 ∧ R h v.1 u.2.2 v.2.2 ∧ c = 0) 0)
    (batch : ∀ h i σ σ' m l, R h i σ σ' → Lift ((s.batch σ m l).run h) ((s'.batch σ' (ρ.mode m) l).run h) (fun c u v => u.1 = ρ.file i v.1 ∧ u.2.1 = ρ.package ∘ v.2.1 ∧ R h i u.2.2 v.2.2 ∧ c = 0) 0)
    (part : ∀ h i σ σ' t a, R h i σ σ' → Lift ((s.part σ t a).run h) ((s'.part σ' t (ρ.ask a)).run h) (fun c u v => u.1 = v.1.map ρ.part ∧ R h i u.2 v.2 ∧ c = 0) 0) : Below s.world (ρ.world s'.world) limits 0 := .of_along fun h => by
  refine ⟨fun _ _ c σ σ' => R h σ'.1 σ σ'.2 ∧ c = 0, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun i le => .of (PMF.bind_pure _).symm (Ride.run_bind ..) ((start h).bind fun _ _ _ e => .pure e)⟩
  · rintro _ _ _ _ _ _ ⟨r, rfl⟩; exact .pure ⟨rfl, r, rfl⟩
  · rintro _ _ _ _ _ b - ⟨r, rfl⟩
    refine .of (Ride.run_bind ..) ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) ((batch _ _ _ _ _ _ r).bind ?_)
    rintro _ ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨⟨⟩, ⟨⟩, e⟩
    exact .pure ⟨Prod.ext rfl (Prod.ext rfl (by symm; exact List.map_map)), e⟩
  · rintro _ _ _ _ _ _ _ ⟨r, rfl⟩
    exact .of (PMF.bind_pure _).symm (Ride.run_bind ..) ((part _ _ _ _ _ _ r).bind fun _ _ _ e => .pure e)
theorem programs_under {P : Program I X Y} {P' : Program J X' Y'} {told told'} (f : X' → X) (f' : Y' → Y) (tells : ∀ b : Batch J.Mode, told ⟨ρ.mode b.mode, b.members⟩ = Prod.map f f' (told' b)) (R : Hash → Commitment → P.State → P'.State → Prop)
    (laid : ∀ h i σ σ', R h i σ σ' → P.laid σ = P'.laid σ')
    (start : ∀ h, Lift (P.start.run h) (P'.start.run h) (fun c v u => v.1 = u.1 ∧ ρ.published v.1 v.2.1 = u.2.1 ∧ R h v.1 v.2.2 u.2.2 ∧ c = 0) 0)
    (batch : ∀ h i σ σ' m l a, R h i σ σ' → Lift ((P.batch σ (ρ.mode m) l (f a)).run h) ((P'.batch σ' m l a).run h) (fun c v u => ρ.file i v.1 = u.1 ∧ ρ.package ∘ v.2.1 = u.2.1 ∧ R h i v.2.2 u.2.2 ∧ c = 0) 0)
    (part : ∀ h i σ σ' t a y, R h i σ σ' → Lift ((P.part σ t (ρ.ask a) (f' y)).run h) ((P'.part σ' t a y).run h) (fun c v u => v.1.map ρ.part = u.1 ∧ R h i v.2 u.2 ∧ c = 0) 0) :
    Below (ρ.world (P.world told)) (P'.world told') limits 0 := .of_along fun h => by
  refine ⟨fun _ _ c σ σ' => R h σ.1 σ.2.1 σ'.1 ∧ σ.2.2 = σ'.2.map f' ∧ c = 0, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun i le => .of ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) (Ride.run_bind ..)
    ((start h).bind fun _ _ _ e => .pure ⟨e.1, e.2.1, e.2.2.1, rfl, e.2.2.2⟩)⟩
  · rintro _ _ _ σ σ' y ⟨r, e, rfl⟩
    exact .of ((Ride.run_map ..).trans ((congrArg _ (run_ask ..)).trans (PMF.pure_map ..))) (run_ask ..) (.pure ⟨congrArg (fun T : VerifiableInference.Table => (T y).getD (h y)) (laid _ _ _ _ r), r, e, rfl⟩)
  · rintro _ _ _ ⟨_, _, _⟩ ⟨_, l⟩ b - ⟨r, ⟨⟩, rfl⟩
    refine .of ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) (Ride.run_bind ..) ?_
    rw [tells]
    refine (batch _ _ _ _ _ _ _ r).bind ?_
    rintro _ ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨⟨⟩, ⟨⟩, e⟩
    exact .pure ⟨Prod.ext rfl (Prod.ext rfl List.map_map), e.1, (List.map_append (l₂ := [_])).symm, e.2⟩
  · rintro _ _ _ ⟨_, σ, _⟩ ⟨σ', l⟩ t a ⟨r, ⟨⟩, rfl⟩
    simp only [World.at, Relabel.world, Layer.world, Program.layer, List.getElem?_map]
    cases l[t]?; · exact .pure ⟨rfl, r, rfl, rfl⟩
    refine .of ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) (Ride.run_bind ..) ((part _ _ _ _ _ _ _ r).bind fun _ _ _ e => .pure ⟨e.1, e.2.1, rfl, e.2.2⟩)
end
end FlashProve.Compiler.Keys
