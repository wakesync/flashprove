-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJoinHides.lean: what holds of the duo holds of the provers and the stand-in's simulator. -/
import KL.FinalJoinAcross
noncomputable section
namespace KL.Camp
open FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable {p : ℕ} [Big p] {B : Camp p}
theorem real_eq (a a' : B.Admits) (x) : (B.real a).service x = (B.real a').service x := by
  delta Yard.service Yard.Ground.turn Yard.Ground.turn.match_1 Yard.Ground.turn.match_3 Yard.Ground.turn.match_6 Yard.Ground.turn._sparseCasesOn_3; rfl
variable {O : B.Other} {x : O.Root × ∀ g, O.Safe g} {admits : B.Admits}
theorem Other.program_any (a : B.Admits) : (O.duo x admits).program (O.duo x admits).blank = (B.shade a).program (B.shade a).blank := by
  delta Yard.program; delta Keys.opening Keys.fitting; delta Drafter.fit; delta Drafter.fit.match_1 Keys.opening.match_1 Yard.program.match_1 Yard.Ground.turn Yard.Ground.turn.match_1 Yard.Ground.turn.match_3 Yard.Ground.turn.match_6 Yard.Ground.turn._sparseCasesOn_3; rfl
attribute [local irreducible] ZeroKnowledgeBy in
theorem Other.simulated {w b n start : ℕ} {g ε : ℝ≥0∞} (r : ∀ i, ((taking O).C i).Steady w b n g ε) (firm : (taking O).Firm w start ε) (lends : (taking O).Lends) (met : ∀ i m l, admits i m l → ((taking O).C i).Met (O.mix i (x.1, x.2 _)) m l) {t q a e} :
    let Y := O.duo x admits; let y : Y.Secrets := (true, fun _ => true); Star.Below (Y.service y).world ((Y.program Y.blank).world (Y.tells y)) ⟨Y.takes, t, q, a⟩ e →
    ∀ s P, s = ((taking O).real fun _ _ _ => True).service x → P = (B.shade fun _ _ _ => True).program (B.shade fun _ _ _ => True).blank →
      ZeroKnowledgeBy (I := Y.face) (ServiceSimulator.extend (I := Y.face) (Star.Program.simulator P) (Star.same _).remembering) s (fun b => PMF.pure (Y.tells y b)) ⟨Y.takes, t, q, a⟩ e := by
  intro Y y k s P u v
  obtain rfl : Y.program Y.blank = P := (O.program_any _).trans v.symm
  have same (run : Run Y.face ⟨Y.takes, t, q, a⟩) h : (s.world.experiment run.scheduler run.adversary run.batchCount).run h = ((Y.service y).world.experiment run.scheduler run.adversary run.batchCount).run h := by
    have by' {I : Interface} {l l'} {S S' T T' : Service I} (e : l = l') (c : S = S') (d : T = T') (z : ∀ run : Run I ⟨l', t, q, a⟩, (S'.world.experiment run.scheduler run.adversary run.batchCount).run h = (T'.world.experiment run.scheduler run.adversary run.batchCount).run h)
        (run : Run I ⟨l, t, q, a⟩) : (S.world.experiment run.scheduler run.adversary run.batchCount).run h = (T.world.experiment run.scheduler run.adversary run.batchCount).run h := by subst_vars; exact z run
    exact by' (I := Y.face) (O.tells_eq x admits).2 (u.trans (real_eq (B := taking O) _ admits x)) (O.service_eq x admits) (fun run => Lends.same (B := taking O) r firm lends met run h) run
  have k' : Star.Below s.world ((Y.program Y.blank).world (Y.tells y)) ⟨Y.takes, t, q, a⟩ e := fun run E => le_of_eq_of_le (congrArg (MeasureTheory.lintegral _) (funext fun h => congrArg (eventProbability · E) (same run h))) (k run E)
  exact Star.remembered fun run => Star.Program.lazy _ _ run ▸ k'.near run
end KL.Camp
namespace KL.Final.Joining.Proof
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Function
open scoped ENNReal Classical
variable {J : Joining} (others : J.Others) (standIn : J.Secrets) (x : (J.runBy others).Secrets) (tag : Bytes) (formed : J.Formed)
include formed
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidesAt {t q p ε} : let Y := duo others standIn x tag; let y : Y.Secrets := (true, fun _ => true)
    Star.Below (Y.service y).world ((Y.program Y.blank).world (Y.tells y)) ⟨Y.takes, t, q, p⟩ ε →
    ZeroKnowledgeBy (simulatorAt standIn tag) (provers (J := J.runBy others) x tag) (taggedLeak (J := J.runBy others) x) ⟨taggedTakes (J := J.runBy others) x, t, q, p⟩ ε := by
  intro Y y k
  let K := J.runBy others; have f : K.Formed := formed
  have k' := Camp.Other.simulated (O := other others standIn x tag) (x := (x.1, fun g => x.2 g.1)) (admits := fittingAt (J := K) x tag x) (fun i => (steadyAt f x tag i).1) (taking_eq others standIn x tag ▸ firmAt f x tag le_rfl) (taking_eq others standIn x tag ▸ lendsAt f x tag)
    (fun i m l y => y.met) k _ _ rfl rfl
  have a : taggedTakes (J := K) x = Y.takes := funext fun | .inl ⟨_, some _⟩ | .inl ⟨_, none⟩ | .inr _ => rfl
  have b : taggedLeak (J := K) x = fun b => PMF.pure (Y.tells y b) := funext fun | ⟨.inl ⟨_, some _⟩, _⟩ => PMF.pure_map .. | ⟨.inl ⟨_, none⟩, _⟩ | ⟨.inr _, _⟩ => rfl
  have by' {I : Interface} {A P} {X : ServiceSimulator I A P} {s l l' m m'} (c : l = l') (d : m = m') (z : ZeroKnowledgeBy X s l' ⟨m', t, q, p⟩ ε) : ZeroKnowledgeBy X s l ⟨m, t, q, p⟩ ε := by subst_vars; exact z
  exact by' (I := J.taggedFace) b a k'
end KL.Final.Joining.Proof
