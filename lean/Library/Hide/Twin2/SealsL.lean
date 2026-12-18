-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/SealsL.lean: a piece of the twin, with links. The drafted world of the service's cut maker (Hide/Twin2/Cut), wrapped with links (Hide/Twin2/WithLinks), has on every event at most
the probability of the kept service on a table, wrapped with the same links, plus sealError. A link is any oracle algorithm that replaces what is kept; it makes and opens no seal, its
questions that hold a salt are counted (LinksFit), and in the drafted world too it runs at the real secrets, uncut. It says nothing on how often the cut of batches aborts, nor of what links show. About definitions, not programs.
-/
import Hide.Twin2.Batch
import Hide.Twin2.SealedWfL
import Hide.Twin2.CountedL

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2.Seals
open VerifiableInference HashCore.ZK Prob FlashProve.Compiler.Twin HashCore.Hide.Twin2

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report LinkFile : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report) (link : LinkProgram T LinkFile)

/-- A link in the drafted world: its program on the table (WithLinks.linkOn); it never aborts. -/
def draftedLink (s : DraftedState (Kept × T.Randomness) (OutcomeOf protocol) Report) (number : ℕ) :
    OptionT PMF (LinkFile × DraftedState (Kept × T.Randomness) (OutcomeOf protocol) Report) :=
  OptionT.mk ((linkOn (fun kept number table => tabled (link kept number) table) s number).map some)

/-- A link of the kept service, on the table. -/
def realLink (t : RealState T Report) (number : ℕ) : PMF (LinkFile × RealState T Report) :=
  (tabled (link (t.1.1, t.1.2.1) number) t.2).map fun z => (z.1.1, (z.1.2.1, z.1.2.2, t.1.2.2), z.2)

variable (asks : ℕ) (live : Bool) (secrets : Secrets) (batches : ℕ) (values : Table) (budget : LinkBudget)

theorem label_link {slots : ℕ} (state : SealedState protocol Report) (table : Table) (number : ℕ) :
    (ranLink (sealedWorld honest asks live secrets batches slots) (sealedLink link) labelRun (state, table) number).run =
      (tabled (link state.kept number) table).map fun z => some (z.1.1, { state with kept := z.1.2 }, z.2) := by
  show (idealF (G.bind _ _) table).map _ = _
  rw [idealF_bind, idealF_emb, PMF.map_bind, ← PMF.bind_pure_comp]
  exact congrArg _ (funext fun z => PMF.pure_map _ _)

theorem real_link {slots : ℕ} (state : SealedState protocol Report) (K : Env (Ix batches slots) Salt) (table : Table) (number : ℕ) :
    (ranLink (sealedWorld honest asks live secrets batches slots) (sealedLink link) realRun (state, K, table) number).run =
      (tabled (link state.kept number) table).map fun z => some (z.1.1, { state with kept := z.1.2 }, K, z.2) := by
  show (lrealK (G.bind _ _) K table).map _ = _
  rw [lrealK_bind, lrealK_emb, PMF.bind_map, PMF.map_bind, ← PMF.bind_pure_comp]
  exact congrArg _ (funext fun z => PMF.pure_map _ _)

theorem label_link_eq {slots : ℕ} (s : DraftedState (Kept × T.Randomness) (OutcomeOf protocol) Report) (number : ℕ) :
    (draftedLink link s number).run.map (Option.map fun x => (x.1, forget x.2)) =
      (ranLink (sealedWorld honest asks live secrets batches slots) (sealedLink link) labelRun (forget s) number).run := by
  refine Eq.trans ?_ (label_link honest link asks live secrets batches (forget s).1 (forget s).2 number).symm
  show PMF.map _ (PMF.map _ (PMF.map _ (tabled (link s.1.2.1 number) s.1.1))) = PMF.map _ (tabled (link s.1.2.1 number) s.1.1)
  rw [PMF.map_comp, PMF.map_comp]
  rfl

theorem real_link_under {slots : ℕ} (s : SealedState protocol Report × Env (Ix batches slots) Salt × Ans) (t : RealState T Report) (number : ℕ)
    (seen : sealedSeen honest live batches slots s = realSeen live t) :
    Under ((ranLink (sealedWorld honest asks live secrets batches slots) (sealedLink link) realRun s number).run.map
      (Option.map fun x => (x.1, sealedSeen honest live batches slots x.2))) ((realLink link t number).map fun x => (x.1, realSeen live x.2)) := by
  obtain ⟨state, K, U⟩ := s
  obtain ⟨⟨kept, randomness, bitChecks⟩, U'⟩ := t
  simp only [sealedSeen, realSeen, Prod.mk.injEq] at seen
  obtain ⟨⟨rfl, rfl, seen⟩, rfl⟩ := seen
  erw [real_link]
  unfold realLink
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  refine under_maps_bind _ fun z _ => under_maps_pure ?_
  simp only [sealedSeen, realSeen, ← seen]
  rfl

theorem real_linked {slots n : ℕ} (s : SealedState protocol Report × Env (Ix batches slots) Salt × Ans) (number : ℕ) (x) (hs : RealInv honest live batches slots (n + 1) s)
    (hx : (ranLink (sealedWorld honest asks live secrets batches slots) (sealedLink link) realRun s number).run (some x) ≠ 0) : RealInv honest live batches slots n x.2 := by
  obtain ⟨state, K, U⟩ := s
  erw [real_link] at hx
  obtain ⟨z, -, e⟩ := of_map_ne hx
  obtain rfl := Option.some.inj e
  exact ⟨Nat.le_of_succ_le hs.room, hs.reports, hs.later, hs.drawn, hs.files⟩

variable {admits : T.Mode → List ClientRequest → Prop} {sizes : ProverSizes}
  (scheduler : ServiceView ((proofsOnly T.Mode (List ProofFiles) Report).withLinks LinkFile) → Option (Batch (Option T.Mode)))
  (adversary : Commitment → List ProofFiles → Adversary ((proofsOnly T.Mode (List ProofFiles) Report).withLinks LinkFile)) (count queries parts : ℕ)

/-- The label side, with links. -/
theorem label_sideL (form : honest.Form admits sizes) (le : count ≤ batches) (bounded : ∀ c p, (adversary c p).Bounded queries parts 0) (lv : 0 < parts → live = true) :
    UnderA (((draftedA (tailer honest) (serviceCut honest secrets asks) values (fun mode => (protocol mode).slots) (protocol honest.first).slots).withLinks
        (draftedLink link) budget).experiment scheduler adversary count).run
      (((ranWorld (sealedWorld honest asks live secrets batches sizes.slots) labelRun values).withLinks
        (ranLink (sealedWorld honest asks live secrets batches sizes.slots) (sealedLink link) labelRun) budget).experiment scheduler adversary count).run := by
  have steps := stepsUnderA_withLinks budget (link := draftedLink link) (link' := ranLink (sealedWorld honest asks live secrets batches sizes.slots) (sealedLink link) labelRun)
    (label_steps honest asks secrets batches form live values) (fun n s h => Nat.le_of_succ_le h)
    (fun n s number _ => by exact underA_of_eq (label_link_eq honest link asks live secrets batches s number)) fun n s number x hs hx => by
      obtain ⟨a, ha, e⟩ := of_map_ne hx
      obtain rfl := Option.some.inj e
      obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
      exact Nat.le_of_succ_le hs
  refine StepsUnderA.experiment steps (scheduler := scheduler) (fun _ _ _ _ _ => trivial) adversary count queries parts bounded lv ?_ ?_
  · show UnderA (PMF.map _ (OptionT.run (_ >>= fun a => pure _))) (OptionT.run (_ >>= fun a => pure _))
    rw [run_then, run_then]
    refine underA_step (ψ := fun x => (x.1, x.2.1, forget x.2.2)) (underA_of_eq ?_) _ _ _ fun _ => rfl
    show PMF.map _ (PMF.map _ (tabled (RandomizedOracleAlgorithm.bind _ _) values)) = PMF.map _ (idealF (G.bind _ _) values)
    rw [tabled_bind, idealF_bind, idealF_emb, PMF.map_bind, PMF.map_bind, PMF.map_bind]
    refine congrArg _ (funext fun randomness => ?_)
    erw [tabled_bind, idealF_bind, idealF_emb, PMF.map_bind, PMF.map_bind, PMF.bind_bind]
    refine congrArg _ (funext fun kept => ?_)
    show PMF.bind (PMF.pure _) _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_bind, PMF.pure_map]
    exact PMF.pure_map _ _
  · intro x hx
    have hx : (OptionT.run ((draftedA (tailer honest) (serviceCut honest secrets asks) values (fun mode => (protocol mode).slots) (protocol honest.first).slots).start >>=
      fun a => pure (a.1, a.2.1, ([] : List Served), a.2.2))) (some x) ≠ 0 := hx
    rw [run_then] at hx
    obtain ⟨y, hy, rfl⟩ := map_support hx
    obtain ⟨a, -, e⟩ := of_map_ne hy
    obtain rfl := Option.some.inj e
    simpa using le

/-- The real side, with links. -/
theorem real_sideL (form : honest.Form admits sizes) (le : count ≤ batches) (bounded : ∀ c p, (adversary c p).Bounded queries parts 0) (lv : 0 < parts → live = true)
    (aud : live = true → ∀ mode, (protocol mode).safeguard.isSome) :
    Under (((sealedReal honest asks live secrets batches sizes.slots values).withLinks
        (ranLink (sealedWorld honest asks live secrets batches sizes.slots) (sealedLink link) realRun) budget).experiment scheduler adversary count).run
      (((keptLazy honest secrets values).withLinks (realLink link) budget).experiment scheduler adversary count) := by
  have steps := stepsUnder_withLinks budget (link := ranLink (sealedWorld honest asks live secrets batches sizes.slots) (sealedLink link) realRun) (link' := realLink link)
    (real_steps honest (asks := asks) (secrets := secrets) (batches := batches) (values := values) form (fun mode => (form.slots mode).2) aud)
    (fun n s h => ⟨Nat.le_of_succ_le h.room, h.reports, h.later, h.drawn, h.files⟩)
    (fun n s t number _ seen => by exact real_link_under honest link asks live secrets batches s t number seen)
    fun n s number x hs hx => by exact real_linked honest link asks live secrets batches s number x hs hx
  refine StepsUnder.experiment steps (scheduler := scheduler) (fun _ _ _ _ _ => trivial) adversary count queries parts bounded lv ?_ ?_
  · show Under (PMF.map _ (OptionT.run (_ >>= fun a => pure _))) (PMF.map _ (_ >>= fun a => pure _))
    rw [run_then, pmf_then]
    refine under_both (ψ := fun x => (x.1, x.2.1, sealedSeen honest live batches sizes.slots x.2.2)) (π := fun x => (x.1, x.2.1, realSeen live x.2.2)) ?_ _ _ _ _
      (fun x => (x.1, x.2.1, ([] : List Served), x.2.2)) (fun _ => rfl) fun _ => rfl
    erw [real_start, kept_start]
    exact under_maps_bind _ fun randomness _ => under_maps_bind _ fun kept _ => under_maps_pure rfl
  · intro x hx
    have hx : (OptionT.run ((sealedReal honest asks live secrets batches sizes.slots values).start >>=
      fun a => pure (a.1, a.2.1, ([] : List Served), a.2.2))) (some x) ≠ 0 := hx
    rw [run_then] at hx
    obtain ⟨y, hy, rfl⟩ := map_support hx
    rw [real_start] at hy
    obtain ⟨randomness, mem⟩ := bind_ne_zero hy
    obtain ⟨kept, mem⟩ := bind_ne_zero mem
    obtain rfl := Option.some.inj (pure_ne_zero mem)
    exact ⟨by simpa using le, rfl, fun _ _ => rfl, fun _ batch draft hd => by simp at hd, fun batch draft files reports hd => by simp at hd⟩

/-- **The hop on seals, with links.** Premises as in cut_le_real, and LinksFit from the start on. A link counts as a turn; the questions of the release, of links (those that hold a salt) and of
first attempts are counted. -/
theorem cut_le_links (limits : Limits T.Mode) (form : honest.Form limits.admits sizes)
    (bitChecks : limits.parts = 0 ∨ (protocol honest.first).safeguard.isSome)
    (starts linkAsks : ℕ) (start : ∀ randomness ∈ (lawOf honest.sample).support, (honest.release honest.first secrets randomness).asExperimentStep.QueryBound starts)
    (Good : Kept × T.Randomness → Prop) (fit : LinksFit link Good budget.links linkAsks)
    (first : ∀ randomness ∈ (lawOf honest.sample).support, (keepAt honest honest.first secrets randomness).asExperimentStep.Always fun kept => Good (kept, randomness))
    (n : ℕ) (few : HashCore.ZK.Small sealKey values n)
    (run : Run ((proofsOnly T.Mode (List ProofFiles) Report).withLinks LinkFile) limits.withLinks)
    (event : Set (ServiceView ((proofsOnly T.Mode (List ProofFiles) Report).withLinks LinkFile))) :
    massOn (((draftedA (tailer honest) (serviceCut honest secrets sizes.batch) values (fun mode => (protocol mode).slots) (protocol honest.first).slots).withLinks
        (draftedLink link) budget).experiment run.scheduler run.adversary run.batchCount).run event ≤
      eventProbability ((((keptService honest secrets).world.lazy values).withLinks (realLink link) budget).experiment run.scheduler run.adversary run.batchCount) event +
        sealError limits.batches sizes.slots (n + (limits.queries + starts + budget.links * linkAsks + limits.batches * sizes.batch)) := by
  obtain ⟨randomness, -⟩ := (lawOf honest.sample).support_nonempty
  obtain ⟨live, aud, dead⟩ : ∃ live : Bool, (live = true → ∀ mode, (protocol mode).safeguard.isSome) ∧
      (live = false → limits.parts = 0) := by
    rcases bitChecks with none | guard
    · exact ⟨false, fun h => absurd h (by simp), fun _ => none⟩
    · exact ⟨true, fun _ mode => (safeguard_first honest form.toSmall secrets randomness mode).trans guard, fun h => absurd h (by simp)⟩
  have lv : 0 < limits.parts → live = true := fun pos => by
    cases live with
    | true => rfl
    | false => have := dead rfl; omega
  have label := massOn_mono (label_sideL honest link sizes.batch live secrets limits.batches values budget run.scheduler run.adversary run.batchCount limits.queries limits.parts
    form run.few run.bounded lv) event
  have hop := label_le_real ((sealedWorld honest sizes.batch live secrets limits.batches sizes.slots).withLinks (sealedLink link) budget) (fun _ => rfl)
    run.scheduler run.adversary run.batchCount (wfp_experimentL honest limits form live secrets starts linkAsks start aud dead link Good budget fit first run) few event
  rw [card_error, ran_withLinks runner_label, ran_withLinks runner_real] at hop
  have real := real_sideL honest link sizes.batch live secrets limits.batches values budget run.scheduler run.adversary run.batchCount limits.queries limits.parts
    form run.few run.bounded lv aud
  refine label.trans (hop.trans (add_le_add ?_ le_rfl))
  show _ ≤ PMF.toOuterMeasure _ event
  rw [PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun view => ?_
  by_cases h : view ∈ event
  · simpa [h] using real view
  · simp [h]

end FlashProve.Compiler.Twin2.Seals
