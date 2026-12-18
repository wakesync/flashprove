-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/SimConsL.lean: the linking simulator never changes an answer, so its log is consistent: the second clause with links.
-/
import Hide.Twin2.Sim
import Face.HidesLinks

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace VerifiableInference
open FlashProve.Compiler

variable {I : Interface} {LinkFile AtBatch AtPart : Type}

/-- A simulator that keeps its answers, at links too, keeps them within a budget. -/
def Consistent.within {simulator : LinkingSimulator I LinkFile AtBatch AtPart} (h : Consistent simulator.toServiceSimulator)
    (link : ∀ state number, ∀ made ∈ (simulator.link state number).support, (h.known state).Within (h.known made.2)) (budget : LinkBudget) :
    Consistent (simulator.within budget) where
  known state := h.known state.2
  again state x d known := by
    show (simulator.query state.2 x).map _ = _
    rw [h.again state.2 x d known]
    exact PMF.pure_map _ _
  learns state x r mem := by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp mem
    exact h.learns state.2 x y hy
  query state x r mem := by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp mem
    exact h.query state.2 x y hy
  batch := fun (turns, state) move requests leaked made mem => by
    have linkCase : ∀ made ∈ ((simulator.link state (turns.count .link + 1)).bind fun x =>
        PMF.pure ((some (.inr x.1), fun _ => none, turns ++ [.link], x.2) : (I.withLinks LinkFile).BatchFile × (ℕ → (I.withLinks LinkFile).Package) × List Served × simulator.State)).support,
        (h.known state).Within (h.known made.2.2.2) := fun made mem => by
      obtain ⟨x, hx, mem⟩ := (PMF.mem_support_bind_iff _ _ _).mp mem
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp mem
      exact link state _ x hx
    dsimp only [LinkingSimulator.within] at mem
    split at mem
    · rcases move with _ | mode
      · exact linkCase made mem
      · rcases leaked with _ | leaked
        · exact linkCase made mem
        · obtain ⟨x, hx, mem⟩ := (PMF.mem_support_bind_iff _ _ _).mp mem
          obtain rfl := (PMF.mem_support_pure_iff _ _).mp mem
          exact h.batch state mode requests leaked x hx
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp mem
      exact .refl _
  part := fun (turns, state) turn ask leaked made mem => by
    dsimp only [LinkingSimulator.within] at mem
    split at mem
    · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp mem
      exact h.part state _ ask _ x hx
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp mem
      exact .refl _

end VerifiableInference

namespace FlashProve.Compiler.Twin2
open VerifiableInference

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape)

/-- **The second clause with links.** -/
theorem linkingSimulator_log (table : Table) (budget : LinkBudget) (leak) (count : ℕ) (scheduler adversary n) :
    eventProbability ((((honest.linkingSimulator later table).within budget).world leak count).experiment scheduler adversary n) {view | ¬ view.queryLog.Consistent} = 0 := by
  refine Consistent.log (Consistent.within (simulator := honest.linkingSimulator later table)
    (consistentAt (honest.linkingDrafter later).toDrafter table (fun mode => (protocol mode).slots) (protocol honest.first).slots)
    (fun state number made mem => ?_) budget) leak count scheduler adversary n
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp mem
  exact answeredBy_within Table.answer id Table.answer_within _ _ x hx

end FlashProve.Compiler.Twin2
