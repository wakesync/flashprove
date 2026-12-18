-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SlotAskLater.lean: clients show their files at any later time, and reports are asked by slot. After KL/LaterCompiled. -/
import KL.SlotAskHand
import KL.RecastAfter
import KL.LaterRecast
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
variable {I : Interface} {A B B' N C : Type}
/-- **As ZeroKnowledgeLater, but what an ask of before tells may follow the ask.** -/
def ZeroKnowledgeLaterByAsk (simulator : ServiceSimulator I.later N (B ⊕ Option (ClientRequest × C))) (service : Service I)
    (now : Batch I.Mode → N) (bitCheck : Batch I.Mode → I.Ask → B) (own : Batch I.Mode → ClientRequest → C) (limits : Limits I.Mode) (error : ℝ≥0∞) : Prop :=
  ZeroKnowledgeBy simulator.byAsk service.later (fun batch => PMF.pure (now batch, fun
    | .inl ask => .inl (bitCheck batch ask)
    | .inr number => .inr (batch.members[number]?.map fun member => (member.1, own batch member.1)))) limits error
def Opening.perAsk {S : ServiceSimulator I A B} (O : Opening S N C) : Opening S.perAsk N C := ⟨O.Mark, O.draft, O.lay⟩
end VerifiableInference
namespace FlashProve.Compiler.Later
open VerifiableInference Prob Star OwnSlot Function
variable {I : Interface} {A B B' N C Report : Type}
theorem retold {S : ServiceSimulator I A B} (f : B' → B) {s leak limits ε} (zk : ZeroKnowledgeBy { S with part σ k a told := S.part σ k a (f told) } s leak limits ε) : ZeroKnowledgeBy S s (fun b => (leak b).map (Prod.map id f)) limits ε := fun run => by
  let X : ServiceSimulator I A B' := { S with part σ k a told := S.part σ k a (f told) }
  have alike : Drawn.Alike (X.world leak run.batchCount) (S.world (fun b => (leak b).map (Prod.map id f)) run.batchCount) (fun σ τ => τ = (σ.1, σ.2.map f)) fun _ => True := by
    refine ⟨fun U G next => (PMF.bind_map ..).trans (.trans (congrArg _ (funext fun _ => next _ _ _ _ rfl)) (PMF.bind_map ..).symm), fun _ => rfl, ?_, ?_, ?_⟩
    · rintro σ _ y U G rfl next; exact (PMF.bind_map ..).trans (.trans (congrArg _ (funext fun _ => next _ _ _ rfl)) (PMF.bind_map ..).symm)
    · rintro σ _ b U G - rfl next
      simp only [ServiceSimulator.world, bind, pure, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, comp_def]
      exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => next _ _ _ (congrArg _ (Eq.symm List.map_append))))
    · rintro σ _ i a U G rfl next
      simp only [ServiceSimulator.world, List.getElem?_map]
      cases σ.2[i]?
      exacts [(PMF.pure_bind ..).trans ((next _ _ _ rfl).trans (PMF.pure_bind ..).symm), (PMF.bind_map ..).trans (.trans (congrArg _ (funext fun _ => next _ _ _ rfl)) (PMF.bind_map ..).symm)]
  have e : (X.world leak run.batchCount).experiment run.scheduler run.adversary run.batchCount = (S.world (fun b => (leak b).map (Prod.map id f)) run.batchCount).experiment run.scheduler run.adversary run.batchCount :=
    alike.start _ _ fun _ _ _ _ r => alike.steps (fun _ _ _ => trivial) _ _ _ _ _ r
  have := zk run; dsimp only at this ⊢; exact e ▸ this
variable {S : ServiceSimulator I A B} {O : Opening S N C} {join}
def Good.perAsk (g : Good O join) : Good O.perAsk join := { g with part _ _ _ _ _ _ := g.part _ _ _ _ _ _ }
attribute [local irreducible] ZeroKnowledgeBy in
theorem laterByAsk [Lifetime] [Inhabited I.Package] (g : Good O join) {s : Service I} {leak now bitCheck own} {limits : Limits I.Mode} {ε X} (same : X = S.perAsk) (zk : ZeroKnowledgeBy X s leak limits ε)
    (fits : ∀ b : VerifiableInference.Batch I.Mode, limits.admits b.mode (b.members.map (·.1)) → b.members.length ≤ 2 ^ 32 ∧ leak (everyone b) = PMF.pure (join b.mode (now b) (b.members.map (own b ·.1)), bitCheck b))
    (few : limits.batches ≤ Lifetime.turns ∧ limits.queries ≤ 2 ^ 64) : ZeroKnowledgeLaterByAsk O.simulator s now bitCheck own limits (ε + 1 / 2 ^ 192) := by
  let f (told : I.later.Ask → (I.Ask → B) ⊕ Option (ClientRequest × C)) : I.later.Ask → B ⊕ Option (ClientRequest × C) := fun
    | .inl ask => (told (.inl ask)).elim (.inl <| · ask) .inr
    | .inr number => (told (.inr number)).getRight?.elim (.inr none) .inr
  have k := later g.perAsk (same ▸ zk) fits few
  have e : O.perAsk.simulator.byAsk = { O.simulator.byAsk with part σ k a told := O.simulator.byAsk.part σ k a (f told) } := by
    simp only [ServiceSimulator.byAsk, Opening.simulator, ServiceSimulator.extend]
    congr 1; funext σ k a told
    refine congrArg (PMF.bind · _) ?_
    obtain a | a := a <;> simp only [f, Extension.remembering, same, Option.elim] <;> rcases told _ with _ | _ | _ <;> rfl
  unfold ZeroKnowledgeLater at k; rw [e] at k
  have k' := retold f k; simp only [PMF.pure_map] at k'
  refine Eq.mp (congrArg (ZeroKnowledgeBy _ _ · _ _) (funext fun b => congrArg (PMF.pure <| Prod.mk _ ·) (funext fun a => ?_))) k'
  obtain a | a := a; · rfl
  simp only [f, Batch.toldAt, Sum.getRight?_inr, Option.elim]
end FlashProve.Compiler.Later
