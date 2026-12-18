-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Hides.lean. -/
import KL.HidesCore
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical

theorem dominated_seeds {Ω A V : Type} {law : PMF Ω} {law' : PMF A} {kept : Ω → Prop} {view : Ω → V} {seeds : Ω → A} {sim : A → V}
    (even : law.map seeds = law') (same : ∀ t, kept t → sim (seeds t) = view t) : Dominated law kept view (law'.map sim) := fun seen => by
  rw [← even, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  exact (PMF.toOuterMeasure law).mono fun t h => (same t h.1).trans h.2
theorem dominated_copy {Ω A V L : Type} {law : PMF Ω} {law' : PMF A} {kept : Ω → Prop} {view : Ω → ℕ × V × L} {seeds : Ω → A} {sim : ℕ → A → V} {told : L}
    (even : law.map seeds = law') (same : ∀ t, kept t → (1, sim 1 (seeds t), told) = view t) : Dominated law kept view (do
      let copy ← (PMF.uniformOfFintype (Fin (1 - 1 + 1))).map (·.val + 1)
      pure (copy, ← law'.map (sim copy), ← PMF.pure told)) := by
  rw [show (fun i : Fin (1 - 1 + 1) => i.val + 1) = Function.const _ 1 from funext fun i => by have := i.2; simp only [const]; omega, PMF.map_const]
  simp only [bind, PMF.pure_bind, PMF.bind_map]
  exact dominated_seeds (sim := fun a => (1, sim 1 a, told)) even same
variable {p : ℕ} [Big p] (S : System p) (H : Plans) (W : Witness S) (T : ServiceTypes) (proof : T.Package → ProofFiles) (first : S.Mode) {ε : ℝ≥0∞}
theorem System.opened_le (tosses : Tosses) : #(S.opened tosses) ≤ asked (S.online false) given := by
  refine (List.toFinset_card_le _).trans (le_of_eq ?_)
  generalize (S.toss true tosses).leaves = π
  change _ = asked (S.firstMoves true) given
  generalize S.firstMoves true = ms
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    cases m <;> simp [asked, queried, List.filter_cons]
    split <;> simp
/-- A mask that passes its check is the one that the check gives. -/
theorem System.mask_follows (yes : S.accepts) (plans : H.accepts S.toPrograms) {mode σ ρ slot prompt output mine} {b : List ℕ → ZMod p} (input : S.input mode slot prompt output = some mine)
    (h : S.holds mode (false, σ, ρ) slot (writeLeaf S.maskShape b) prompt output) :
    writeLeaf S.maskShape (bodyVal (withOwn (S.cfg true) σ mine) ρ H.view.maskCheck.1 [] (H.view.maskCheck.2.map Term.neg)) = writeLeaf S.maskShape b := by
  obtain ⟨-, -, -, -, -, -, -, -, masked, -⟩ := of_decide_eq_true plans
  obtain ⟨-, h⟩ := of_decide_eq_true h
  rw [input, Option.any_some] at h
  exact View.mask_eq masked (S.first_final yes true) List.mem_cons_self h
theorem System.hides_once (yes : S.accepts) (plans : H.accepts S.toPrograms) (w : S.Weights) (branch : W.branch w < S.batch.rules.length) (string coins)
    (places : ℕ → ℕ → Finset ℕ) (few : ∀ i number, #(places i number) ≤ if number = 0 then H.spare else H.opens * H.serves) :
    let honest := (S.laws H W T proof first false).honest
    let cut (shown : List (Iop.Offline ℕ)) := shown.zipIdx.map fun (one, i) => one.at (places i)
    Dominated honest.sample (honest.KeptOffline honest.first w string coins) (cut ∘ honest.offline honest.first w string coins)
      ((S.simulateOnce H.viewOnce H.size (coins 0)).map cut) := by
  intro honest cut
  obtain ⟨seeds, even, core⟩ := S.once_core H W yes plans w branch (coins 0).2 (digestBytes (coins 0).1) (places 0) (few 0)
  have fixed : H.determined S.toPrograms false := by
    obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := of_decide_eq_true plans; exact (h false).1
  rw [System.simulateOnce, PMF.map_comp]
  refine dominated_seeds even fun t kept => ?_
  obtain ⟨σ, c, moves, result, answer, table⟩ := core t (kept (_, 0) List.mem_cons_self)
  have e := S.solved_eq H fixed c
  change S.solved false H.viewOnce _ _ _ _ = _ at e
  simp only [comp, e, answer]
  refine congrArg (fun x => [x]) ?_
  refine Iop.Offline.mk.injEq .. ▸ ⟨rfl, moves.symm, (congrArg Prod.fst result).symm, (congrArg (fun r => [r.2 1]) result).symm, ?_⟩
  funext number place
  dsimp only
  split
  swap; · rfl
  rename_i mem
  rcases number with _ | _ | number
  · exact ite_congr rfl (fun g => (table 0 g.1 place mem g.2).symm) fun _ => rfl
  · exact ite_congr rfl (fun g => (table 1 g.1 place mem g.2).symm) fun _ => rfl
  · rfl
theorem System.batch_view (yes : S.accepts) (plans : H.accepts S.toPrograms) (before : Iop.Before (S.honestTypes H T proof) S.Weights)
    (branch : W.branch before.secrets < S.batch.rules.length) (tosses : Tosses) :
    let honest := (S.laws H W T proof first false).honest
    let shown := (honest.offline before.batch.mode before.secrets before.string before.coins before.randomness).zipIdx.map fun (one, _) => one.at fun _ => S.opened tosses
    let texts := before.batch.members.map fun member => (member.1.prompt, member.1.output)
    ∃ seeds : S.Drawn H → Tape p H.view.items.length H.size, (PMF.uniformOfFintype _).map seeds = PMF.uniformOfFintype _ ∧ ∀ t,
      (honest.play before t tosses).kept →
      let σ := S.solved true H.view tosses (S.seenBatch before.batch.mode ((shown.map (·.data 1)).headD ([], [])).1) ((shown.map (·.table 1)).headD fun _ => []) (seeds t)
      (honest.play before t tosses).moves = movesOf σ (S.firstMoves true) ∧ (honest.play before t tosses).result = (false, σ, (S.toss true tosses).coins) ∧
      ∀ slot, ∀ text ∈ texts[slot]?, S.relation before.secrets before.batch.mode text.1 text.2 →
        S.holds before.batch.mode (false, σ, (S.toss true tosses).coins) slot (S.maskOf H W before.batch.mode before.secrets t texts slot text) text.1 text.2 := by
  intro honest shown texts
  obtain ⟨seeds, even, core⟩ := S.batch_core H W yes plans before.secrets branch tosses before.batch.mode before.randomness texts
    ((shown.map (·.data 1)).headD ([], [])).1 ((shown.map (·.table 1)).headD fun _ => []) fun place mem lt => by
      change (if place ∈ S.opened tosses then if 1 ≤ 1 ∧ place < (S.codeAt true).n then _ else [] else []) = _
      rw [if_pos mem, if_pos ⟨le_rfl, lt⟩]; rfl
  have fixed : H.determined S.toPrograms true := by
    obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := of_decide_eq_true plans; exact (h true).1
  refine ⟨seeds, even, fun t kept => ?_⟩
  intro σ
  obtain ⟨σ', c, moves, result, holds⟩ := core t kept
  have e : σ = _ := S.solved_eq H fixed c
  rw [result] at holds
  rw [e]
  exact ⟨moves, result, holds⟩
/-- The written simulators meet the library's notion. -/
def System.hides (yes : S.accepts) (plans : H.accepts S.toPrograms) (branch : ∀ w, W.branch w < S.batch.rules.length)
    (few : ∀ mode requests, W.admits mode requests → requests.length ≤ S.slots) (rare : S.Rare H W T proof first false ε) :
    (S.laws H W T proof first false).honest.Hides S.leak W.admits H.opens H.serves H.spare ε where
  offline _ coins := S.simulateOnce H.viewOnce H.size (coins 0)
  places _ _ tosses _ := S.opened tosses
  online mode _ tosses _ data tables := S.simulateBatch H.view H.size mode tosses (data.headD ([], [])).1 (tables.headD fun _ => [])
  abort _ := ε
  commitments w string coins places _ few := S.hides_once H W T proof first yes plans w (branch w) string coins places few
  batch before tosses _ := by
    obtain ⟨seeds, even, core⟩ := S.batch_view H W T proof first yes plans before (branch _) tosses
    refine dominated_copy (even := even) fun t kept => ?_
    obtain ⟨moves, result, -⟩ := core t kept
    unfold Iop.Honest.view
    simp only [moves, result]
    rfl
  few _ _ tosses _ := (S.opened_le tosses).trans (by obtain ⟨-, -, -, -, -, -, -, h, -⟩ := of_decide_eq_true plans; exact h)
  masks before tosses runs _ t _ kept := by
    obtain ⟨seeds, -, core⟩ := S.batch_view H W T proof first yes plans before (branch _) tosses
    obtain ⟨-, result, holds⟩ := core t kept
    rw [result]
    refine ⟨fun member mem => ?_, fun h => nomatch h⟩
    have found := List.mem_zipIdx_iff_getElem?.1 mem
    have lt : member.2 < S.slots := by
      have := (List.getElem?_eq_some_iff.1 found).1
      rcases runs.1 with h | h
      · have := few _ _ h.2; rw [List.length_map] at this; omega
      · simp [h.2] at this
    have text : (before.batch.members.map fun member => (member.1.prompt, member.1.output))[member.2]? = some (member.1.1.prompt, member.1.1.output) := by
      rw [List.getElem?_map, found]; rfl
    have text' : (before.batch.members.map fun member => (member.1.prompt, member.1.output)).getD member.2 ([], []) = (member.1.1.prompt, member.1.1.output) := by
      rw [List.getD_eq_getElem?_getD, text]; rfl
    refine ⟨lt, fun _ h => ne_of_lt h, fun rel => ⟨congrArg Prod.fst text', congrArg Prod.snd text', ?_⟩⟩
    obtain ⟨mine, input⟩ := Option.isSome_iff_exists.1 (rel.2.2 _ lt)
    have := S.mask_follows H yes plans input (holds _ _ text rel)
    change (S.input _ member.2 _ _).map _ = some (S.maskOf H W _ _ t _ member.2 (List.getD _ member.2 _), _)
    rw [input, text']
    exact congrArg (fun x => some (x, List.replicate 20 0)) this
  rare := by rw [Compiler.mean, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  abortOffline w _ coins _ := rare.1 w coins
  abortOnline before runs := rare.2 before (runs.1.imp And.right And.right) runs.2.2.2
/-- The view of kept first attempts has a law that knows neither weights nor branch. -/
theorem System.hides_of_rare (yes : S.accepts) (plans : H.accepts S.toPrograms) (branch : ∀ w, W.branch w < S.batch.rules.length)
    (few : ∀ mode requests, W.admits mode requests → requests.length ≤ S.slots) (rare : S.Rare H W T proof first false ε) :
    Nonempty ((S.laws H W T proof first false).honest.Hides S.leak W.admits H.opens H.serves H.spare ε) := ⟨S.hides H W T proof first yes plans branch few rare⟩
end KL
