-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/SimCons.lean: the compiler's simulator over any drafter (each batch with the slots of its mode), and the second clause of zero
knowledge for it: its log of queries never holds two answers to one input. Over letters: any drafter, any table at the start, any leak.
It says nothing on the distance to a service.
-/
import Hide.Twin2.Base

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace VerifiableInference
variable {I : Interface} {Now Later : Type} {X : ServiceSimulator I Now Later}

/-- Over a simulator that never changes an answer, every entry of the log stays known. -/
theorem Consistent.steps (c : Consistent X) {leak : Batch I.Mode → PMF (Now × Later)} (count : ℕ)
    (scheduler : ServiceView I → Option (Batch I.Mode)) :
    ∀ (adversary : Adversary I) (n : ℕ) (view : ServiceView I) (s : X.State) (l : List Later),
      (∀ entry ∈ view.queryLog, c.known s entry.1 = some entry.2) →
      ∀ out ∈ ((X.world leak count).steps scheduler adversary n view (s, l)).support, out.queryLog.Consistent := by
  have stop : ∀ (view : ServiceView I) (s : X.State), (∀ entry ∈ view.queryLog, c.known s entry.1 = some entry.2) →
      view.queryLog.Consistent := fun view s h x d d' m m' => Option.some.inj ((h _ m).symm.trans (h _ m'))
  intro adversary
  induction adversary with
  | stop =>
    intro n view s l h out ho
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp ho
    exact stop _ s h
  | query x next ih =>
    intro n view s l h out ho
    unfold World.steps at ho
    obtain ⟨z, hz, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    refine ih _ _ _ _ _ (fun entry he => ?_) out ho
    rcases List.mem_append.mp he with he | he
    · exact c.query s x r hr _ _ (h entry he)
    · obtain rfl := List.mem_singleton.mp he
      exact c.learns s x r hr
  | sample b next ih =>
    intro n view s l h out ho
    unfold World.steps at ho
    obtain ⟨z, _, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
    refine ih _ _ _ _ _ ?_ out ho
    exact h
  | nextBatch next ih =>
    intro n view s l h out ho
    cases n with
    | zero =>
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp ho
      exact stop _ s h
    | succ n =>
      unfold World.steps at ho
      cases hb : scheduler view with
      | none =>
        rw [hb] at ho
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp ho
        exact stop _ s h
      | some batch =>
        rw [hb] at ho
        obtain ⟨z, hz, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
        obtain ⟨r, _, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
        obtain ⟨m, hm, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
        refine ih _ _ _ _ _ ?_ out ho
        exact fun entry he => c.batch s _ _ _ m hm _ _ (h entry he)
  | askPart i ask next ih =>
    intro n view s l h out ho
    unfold World.steps at ho
    obtain ⟨z, hz, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
    dsimp only [ServiceSimulator.world] at hz
    cases hl : l[i]? with
    | none =>
      rw [hl] at hz
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
      refine ih _ _ _ _ _ ?_ out ho
      exact h
    | some later =>
      rw [hl] at hz
      obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      refine ih _ _ _ _ _ ?_ out ho
      exact fun entry he => c.part s i ask later r hr _ _ (h entry he)

/-- **The second clause of zero knowledge**, for every simulator that never changes an answer. -/
theorem Consistent.log (c : Consistent X) (leak : Batch I.Mode → PMF (Now × Later)) (count : ℕ)
    (scheduler : ServiceView I → Option (Batch I.Mode)) (adversary : Commitment → I.Published → Adversary I) (n : ℕ) :
    eventProbability ((X.world leak count).experiment scheduler adversary n) {view | ¬ view.queryLog.Consistent} = 0 := by
  refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr (Set.disjoint_left.mpr fun out ho bad => bad ?_)
  obtain ⟨z, hz, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
  obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  exact c.steps count scheduler _ _ _ _ _ (fun entry he => absurd he (List.not_mem_nil)) out ho

end VerifiableInference

namespace FlashProve.Compiler.Twin2
open VerifiableInference

variable {Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}
  (drafter : Drafter Mode Published Outcome Verdict Report verdictOf)

/-- The core never changes an answer (FlashProve.consistentCore, for any verdicts and reports). -/
def consistentCore (slots : ℕ) : Consistent (drafter.simulator slots) where
  known s := s.1
  again := fun (t, rest) x d h => by
    show ((PMF.uniformOfFintype Digest).map _).map _ = _
    rw [PMF.map_comp]
    refine Eq.trans (congrArg (fun u => PMF.map u _) (funext fun fresh => ?_)) (PMF.map_const _ _)
    show ((t x).getD fresh, t.program (x, fresh), rest) = (d, t, rest)
    rw [Table.program_known t h, show t x = some d from h]; rfl
  learns s x r hr := by
    obtain ⟨z, hz, e⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    rw [← e]
    exact Table.answer_learns s.1 x z hz
  query s x r hr := by
    obtain ⟨z, hz, e⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    rw [← e]
    exact Table.answer_within s.1 x z hz
  batch := fun (t, kept, drafts) mode requests (passes, seats) r hr => by
    obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
    exact (answeredBy_within Table.answer id Table.answer_within _ _ z hz).trans (within_programAll _ _)
  part := fun (t, kept, drafts) i _ reports r hr => by
    dsimp only [Drafter.simulator] at hr
    split at hr
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
      exact .refl _
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
      exact .refl _
    · obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
      exact (answeredBy_within Table.answer id Table.answer_within _ _ z hz).trans (within_programAll _ _)

/-- The seats inside the slots. -/
def inside (slots : ℕ) (seats : List ℕ) : List (Fin slots) :=
  seats.filterMap fun slot => if inside : slot < slots then some ⟨slot, inside⟩ else none

/-- The form of Honest.simulator (Face/CompilerHides) over any drafter: the core from a table, each batch with the slots of its mode, bit checks
with those that the drafter reads off the outcome. -/
def simulatorAt (table : Table) (slotsOf : Mode → ℕ) (slots : ℕ) :
    ServiceSimulator (proofsOnly Mode Published Report) (List Bool × List ℕ) (List Report) :=
  let core slots := drafter.simulatorFrom table slots
  { core slots with
    batch := fun state mode requests (passes, seats) => (core (slotsOf mode)).batch state mode requests (passes, inside (slotsOf mode) seats) }

/-- It never changes an answer. -/
def consistentAt (table : Table) (slotsOf : Mode → ℕ) (slots : ℕ) : Consistent (simulatorAt drafter table slotsOf slots) where
  known s := s.1
  again := (consistentCore drafter slots).again
  learns := (consistentCore drafter slots).learns
  query := (consistentCore drafter slots).query
  batch := fun s mode requests now => (consistentCore drafter (slotsOf mode)).batch s mode requests (now.1, inside (slotsOf mode) now.2)
  part := (consistentCore drafter slots).part

theorem simulatorAt_log (table : Table) (slotsOf : Mode → ℕ) (slots : ℕ)
    (leak : Batch Mode → PMF ((List Bool × List ℕ) × List Report)) (count : ℕ)
    (scheduler : ServiceView (proofsOnly Mode Published Report) → Option (Batch Mode))
    (adversary : Commitment → Published → Adversary (proofsOnly Mode Published Report)) (n : ℕ) :
    eventProbability (((simulatorAt drafter table slotsOf slots).world leak count).experiment scheduler adversary n)
      {view | ¬ view.queryLog.Consistent} = 0 :=
  (consistentAt drafter table slotsOf slots).log leak count scheduler adversary n

end FlashProve.Compiler.Twin2
