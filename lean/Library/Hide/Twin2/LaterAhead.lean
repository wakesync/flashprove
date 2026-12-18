-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LaterAhead.lean: misfits and the hidden inputs of batches cost, with the links' draws ahead, what they cost with links drawn at their turns, and what the start ahead cuts more.
About definitions, not programs.
-/
import Hide.Twin2.LooseL
import Hide.Twin2.Ahead
import Hide.Twin2.GuessI
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin

variable {α β G X LinkFile Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}

theorem fileB_draw (t : Table) (p : PMF G) (f : G → FileLaw α) : fileB t (p.bind f) = p.bind fun c => fileB t (f c) := by
  unfold fileB fileO
  rw [obind_bind, PMF.map_bind]

theorem fileB_mapFile (t : Table) (κ : α → β) (law : FileLaw α) :
    fileB t (mapFile κ law) = (fileB t law).map (Option.map fun r => ((⟨κ r.1.result, r.1.now, r.1.shut, r.1.again⟩ : Filed β), r.2)) := by
  rw [fileB, fileB, fileO, fileO, obind_mapO, obind_mapO, mapFile, obind_mapped, obind_map]
  refine congrArg (obind law) (funext fun program => ?_)
  rw [show runL (program.bind fun f => .done (⟨κ f.result, f.now, f.shut, f.again⟩ : Filed β)) t = _ from runL_map _ program t, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun r => ?_)
  simp only [Function.comp]
  split <;> rfl

theorem failing_bind (bad : α → Prop) (p : PMF G) (f : G → PMF (Option α)) : failing bad (p.bind f) = p.bind fun c => failing bad (f c) := PMF.map_bind _ _ _

theorem carries_tested {I : Interface} {W W' : World (OptionT PMF) I} {ψ : W.State → G → W'.State} (h : Carries W W' ψ) (w : Watch W.State) (w' : Watch W'.State)
    (query : ∀ s y g, w'.query (ψ s g) (ψ y g) ↔ w.query s y) (file : ∀ s y g, w'.file (ψ s g) (ψ y g) ↔ w.file s y) :
    Carries (World.tested W (w.test W)) (World.tested W' (w'.test W')) ψ where
  draw := h.draw
  query s g x := (congrArg (failing _) (h.query s g x)).trans (failing_map _ _ ((w'.test W').query (ψ s g) x) ((w.test W).query s x) fun y => query s y.2 g)
  batch s g b := (congrArg (failing _) (h.batch s g b)).trans (failing_map _ _ ((w'.test W').batch (ψ s g) b) ((w.test W).batch s b) fun y => file s y.2 g)
  part s g n a := (congrArg (failing _) (h.part s g n a)).trans (failing_map _ _ ((w'.test W').part (ψ s g) n a) ((w.test W).part s n a) fun _ => Iff.rfl)

variable (drafter : Drafter Mode Published Outcome Verdict Report verdictOf) (programmed : BitString → Prop) (M : MakerI Mode Published Outcome Report) (table : Table)
  (slotsOf : Mode → ℕ) (slots : ℕ)

theorem loose_carries (start : FileLaw (Commitment × Published × M.Kept × G)) : Carries (looseI drafter programmed M table slotsOf slots) (looseI drafter programmed (M.ahead G start) table slotsOf slots)
    fun s g => (s.1, (s.2.1, g), s.2.2) where
  draw := rfl
  query s g x := Eq.symm ((maps_one ((looseSteps drafter programmed M slotsOf slots).query s.2 s.1 x) _ _).trans rfl)
  batch s g b := Eq.symm ((maps_one ((looseSteps drafter programmed M slotsOf slots).batch s.2 s.1 b) _ _).trans rfl)
  part s g i a := by
    refine Eq.trans ?_ (maps_one ((looseSteps drafter programmed M slotsOf slots).part s.2 s.1 i a) _ _).symm
    refine congrArg (PMF.map _) ?_
    simp only [looseSteps]
    cases s.1.reports[i]? with
    | none => rfl
    | some later =>
      show (bitCheckI drafter slots (⟨s.1.table, s.2.2 ++ s.1.later, (s.2.1, g), s.1.drafts, s.1.reports⟩ : StateI (M.Kept × G) Outcome Report) i later).map _ = _
      rw [show bitCheckI drafter slots (⟨s.1.table, s.2.2 ++ s.1.later, (s.2.1, g), s.1.drafts, s.1.reports⟩ : StateI (M.Kept × G) Outcome Report) i later = _ from
        bitCheck_carried drafter slots (s.1.full s.2) g i later, PMF.map_comp]
      rfl

/-- The watched run from a law of the start's file. -/
def laterFrom (N : MakerI Mode Published Outcome Report) (link : N.Kept → ℕ → FileLaw (LinkFile × N.Kept)) (budget : LinkBudget) (scheduler)
    (adversary : Commitment → Published → Adversary ((proofsOnly Mode Published Report).withLinks LinkFile)) (n : ℕ) (law : FileLaw (Commitment × Published × N.Kept)) :=
  obind (failing (fun y => laterW.start y.2.2) ((fileB table law).map (Option.map (afterStart (Outcome := Outcome) (Report := Report) programmed)))) fun y =>
    (((World.tested (looseI drafter programmed N table slotsOf slots) (laterW.test _)).withLinks
      (fun s m => OptionT.mk (failing (fun y => laterW.file s y.2) (looseLink drafter programmed N table slotsOf slots link s m).run)) budget).steps scheduler (adversary y.1 y.2.1) n
        { commitment := y.1, published := y.2.1 } ([], y.2.2)).run

theorem laterFrom_start (N : MakerI Mode Published Outcome Report) (link : N.Kept → ℕ → FileLaw (LinkFile × N.Kept)) (budget scheduler adversary n) :
    ((watchedL drafter programmed N table slotsOf slots link budget laterW).experiment scheduler adversary n).run =
      laterFrom drafter programmed table slotsOf slots N link budget scheduler adversary n N.start := by
  unfold watchedL looseL
  rw [tested_withLinks]
  refine (Twin.run_bind _ _).trans ?_
  rw [run_start]
  refine (obind_mapped _ _ _).trans ?_
  show obind (failing _ (looseStart programmed N table)) _ = _
  rw [loose_start]
  rfl

theorem laterFrom_bind (N : MakerI Mode Published Outcome Report) (link : N.Kept → ℕ → FileLaw (LinkFile × N.Kept)) (budget scheduler adversary n) (p : PMF G) (f : G → FileLaw _) :
    laterFrom drafter programmed table slotsOf slots N link budget scheduler adversary n (p.bind f) =
      p.bind fun c => laterFrom drafter programmed table slotsOf slots N link budget scheduler adversary n (f c) := by
  unfold laterFrom
  rw [fileB_draw, PMF.map_bind, failing_bind, obind_bind]

/-- **With the draws ahead.** -/
theorem later_ahead (μ : ℕ → PMF X) (linkAt : M.Kept → ℕ → X → Option (DeterministicOracleAlgorithm (Filed (LinkFile × M.Kept)))) (budget : LinkBudget)
    {ν : PMF (ℕ → X)} (fresh : ∀ m, 1 ≤ m → m ≤ budget.links → FreshAt μ ν m) {start : FileLaw (Commitment × Published × M.Kept × (ℕ → X))} (under : UnderA start (withAhead M.start ν))
    {γ : ℝ≥0∞} (cut : start none ≤ M.start none + γ) (scheduler adversary n) :
    ((watchedL drafter programmed (M.ahead _ start) table slotsOf slots (linkAhead linkAt) budget laterW).experiment scheduler adversary n).run none ≤
      γ + ((watchedL drafter programmed M table slotsOf slots (fun k m => (μ m).map (linkAt k m)) budget laterW).experiment scheduler adversary n).run none := by
  have steps := steps_ahead (carries_tested (loose_carries drafter programmed M table slotsOf slots start) laterW laterW (fun _ _ _ => Iff.rfl) fun _ _ _ => Iff.rfl) μ
    (link := fun s m => OptionT.mk (failing (fun y => laterW.file s y.2) (looseLink drafter programmed M table slotsOf slots (fun k m => (μ m).map (linkAt k m)) s m).run))
    (link' := fun s m => OptionT.mk (failing (fun y => laterW.file s y.2) (looseLink drafter programmed (M.ahead _ start) table slotsOf slots (linkAhead linkAt) s m).run))
    (fun s m x => failing (fun y => laterW.file s y.2) ((fileB s.1.table (PMF.pure (linkAt s.2.1 m x))).map (Option.map (afterLink programmed s))))
    (fun s m => by
      show failing _ ((fileB s.1.table ((μ m).bind _)).map _) = _
      rw [fileB_draw, PMF.map_bind, failing_bind]
      rfl)
    (fun s g m => by
      show failing _ ((fileB s.1.table (mapFile _ _)).map _) = _
      rw [fileB_mapFile]
      refine Eq.trans ?_ (failing_map _ _ (fun y : LinkFile × PubL Outcome Report × (M.Kept × (ℕ → X)) × Entries => laterW.file (s.1, (s.2.1, g), s.2.2) y.2) _ fun _ => Iff.rfl)
      exact congrArg _ (maps_eq _ fun _ => rfl)) budget scheduler
  rw [laterFrom_start, laterFrom_start]
  have same : laterFrom drafter programmed table slotsOf slots (M.ahead _ start) (linkAhead linkAt) budget scheduler adversary n (withAhead M.start ν) =
      laterFrom drafter programmed table slotsOf slots M (fun k m => (μ m).map (linkAt k m)) budget scheduler adversary n M.start := by
    unfold withAhead
    refine (laterFrom_bind drafter programmed table slotsOf slots (M.ahead _ start) _ _ _ _ _ ν _).trans ?_
    have each : ∀ g, failing (fun y => laterW.start y.2.2) ((fileB table (mapFile (fun r => (r.1, r.2.1, r.2.2, g)) M.start)).map
        (Option.map (afterStart (Outcome := Outcome) (Report := Report) (Kept := M.Kept × (ℕ → X)) programmed))) =
        (failing (fun y => laterW.start y.2.2) ((fileB table M.start).map (Option.map (afterStart programmed)))).map (Option.map fun y => (y.1, y.2.1, y.2.2.1, (y.2.2.2.1, g), y.2.2.2.2)) := fun g => by
      rw [fileB_mapFile]
      refine Eq.trans ?_ (failing_map _ _ (fun y : Commitment × Published × PubL Outcome Report × (M.Kept × (ℕ → X)) × Entries => laterW.start y.2.2) _ fun _ => Iff.rfl)
      exact congrArg _ (maps_eq _ fun _ => rfl)
    refine (congrArg ν.bind (funext fun g => (congrArg (obind · _) (each g)).trans (obind_mapped _ _ _))).trans ((bind_obind _ _ _).trans (congrArg (obind _) (funext fun y => ?_)))
    exact steps (adversary y.1 y.2.1) n { commitment := y.1, published := y.2.1 } [] y.2.2 ν fun m lt le => fresh m lt le
  rw [← same]
  have lin : ∀ law, laterFrom drafter programmed table slotsOf slots (M.ahead _ start) (linkAhead linkAt) budget scheduler adversary n law none =
      ∑' o, law o * laterFrom drafter programmed table slotsOf slots (M.ahead _ start) (linkAhead linkAt) budget scheduler adversary n (PMF.pure o) none := fun law => by
    conv_lhs => rw [← PMF.bind_pure law]
    exact (congrFun (congrArg DFunLike.coe (laterFrom_bind drafter programmed table slotsOf slots (M.ahead _ start) _ _ _ _ _ law PMF.pure)) none).trans (PMF.bind_apply ..)
  have all : laterFrom drafter programmed table slotsOf slots (M.ahead _ start) (linkAhead linkAt) budget scheduler adversary n (PMF.pure none) none = 1 := by
    simp [laterFrom, fileB, fileO, obind, failing, PMF.pure_map]
  have none' : withAhead M.start ν none = M.start none := by
    unfold withAhead
    rw [PMF.bind_apply]
    simp only [mapFile, map_none, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [lin, lin (withAhead M.start ν), tsum_opt, tsum_opt, all, mul_one, mul_one, ← add_assoc, add_comm γ]
  exact add_le_add (cut.trans_eq (congrArg (· + γ) none'.symm)) (ENNReal.tsum_le_tsum fun a => mul_le_mul' (under a) le_rfl)

end FlashProve.Compiler.Twin2
