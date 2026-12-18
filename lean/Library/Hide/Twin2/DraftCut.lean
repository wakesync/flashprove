-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. VCV-io (Copyright (c) 2024, 2025, 2026 Devon Tuma; Copyright (c) 2025, 2026 Quang Dao; Copyright (c) 2026 Oleksandr Vovkotrub; Copyright (c) 2026 VCVio Contributors; Copyright (c) 2026 James Waters; Copyright (c) 2026 Emile; Apache-2.0) for a part.
Hide/Twin2/DraftCut.lean: how often the maker of world I cuts a draft off: a dropped attempt, a search that fails, or a log that isn't clean (a letter here).
-/
import Hide.Twin2.DraftView
import Hide.Twin2.FairLabels
import Hide.Twin2.Finds
import Hide.Twin2.StartValue

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

variable {Safeguard Verdict : Type} {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {honest : Honest protocol Secrets Tape Report}

/-- The last clause of DraftOk. -/
def CleanDraft (S : T.Mode → Finset Bd) (v : BitString → Option Digest) (mode : T.Mode) (kept : Kept) (prover : (protocol mode).Prover) (drawn : ℕ → Bytes) (ω : Bd → Digest) : Prop :=
  ∀ statements, let log := (draftRun mode kept prover drawn ω statements).2
    (log.map (·.1)).Nodup ∧ (∀ e ∈ log, e.1 ∈ S mode) ∧ ∀ e ∈ log, v e.2.1 = none

variable {leak admits bounds} (hides : honest.Hides leak admits bounds) {sizes} (small : honest.Small admits sizes) {before : Before T Secrets} (runs : honest.Runs before admits)
  {value : Value protocol Tape} {shelf : Shelf} (h : Shelved honest value shelf before.secrets before.string before.coins before.randomness)
  {tape} (drawnTape : tape ∈ (lawOf (honest.seededTape before.batch.mode)).support)
include hides runs drawnTape

/-- A kept attempt names one of the copies. -/
theorem copy_inside {tosses} (kept : (honest.play before tape tosses).result.2 = true) :
    1 ≤ (honest.prover before tape).copy ∧ (honest.prover before tape).copy ≤ (protocol before.batch.mode).model.copies - 1 + 1 := by
  have under := keptLaw_under (hides.batch before tosses runs) (honest.view before tape tosses)
  have mass : keptLaw (lawOf (honest.seededTape _)) (fun tape => (honest.play before tape tosses).result.2) (honest.view before · tosses) (some (honest.view before tape tosses)) ≠ 0 :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨tape, drawnTape, if_pos kept⟩
  obtain ⟨copy, mem, mem'⟩ := (PMF.mem_support_bind_iff _ _ _).1 fun e => mass (le_antisymm (e ▸ under) zero_le)
  obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 mem
  obtain ⟨_, -, mem'⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem'
  obtain ⟨_, -, mem'⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem'
  have e : (honest.prover before tape).copy = c.val + 1 := congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).1 mem')
  have := c.2
  omega

include small h

/-- At a kept attempt whose searches find, only the log can cut the draft off. -/
theorem draftOk_of (copies : 0 < (protocol before.batch.mode).model.copies) {S v drawn ω} (kept : (honest.play before tape (tossesAt ω Bd.proof)).result.2 = true)
    (finds : HashCore.Hide.Twin2.Finds ω Bd.proof (honest.play before tape (tossesAt ω Bd.proof)).moves 0) (clean : CleanDraft S v before.batch.mode value.kept (honest.prover before tape) drawn ω) :
    DraftOk S v before.batch.mode value.kept (honest.prover before tape) drawn ω ∧
      (draftPlay (protocol before.batch.mode) value.kept (honest.prover before tape) ω).result = (honest.play before tape (tossesAt ω Bd.proof)).result := by
  obtain ⟨one, le⟩ := copy_inside hides runs drawnTape kept
  replace le : (honest.prover before tape).copy ≤ (protocol before.batch.mode).model.copies := by omega
  obtain ⟨⟨-, regular, -⟩, -⟩ := small.online before runs tape drawnTape
  have drafted : draftPlay (protocol before.batch.mode) value.kept (honest.prover before tape) ω = (honest.attempts before tape false).2.play (tossesAt ω Bd.proof) [] [] [] := by
    obtain ⟨a, b⟩ := h.data _ _ one le
    rw [draftPlay, h.drawn, a, b]
    rfl
  obtain ⟨moves, result, -⟩ := play_blind (tossesAt ω Bd.proof) [] (honest.copies before tape) (honest.attempts before tape false).2 [] [] [] rfl
  rw [← drafted] at moves result
  have openedEq (name) : FlashProve.Compiler.opened (draftPlay (protocol before.batch.mode) value.kept (honest.prover before tape) ω).moves name =
      FlashProve.Compiler.opened (honest.play before tape (tossesAt ω Bd.proof)).moves name := by
    rw [← opened_blind, moves, opened_blind]; rfl
  refine ⟨⟨one, le, result ▸ kept, (finds_blind ..).1 (moves ▸ (finds_blind ..).2 finds), fun secret place mem => ?_, clean⟩, result⟩
  have named : (honest.copies before tape).map (fun o => (o.1, o.2.1)) = copiesOf (protocol before.batch.mode) := by
    rw [Honest.copies, List.map_map]
    exact held_copies ..
  have inside (name shape) (found : (copiesOf (protocol before.batch.mode)).lookup name = some shape) :
      ∀ p ∈ FlashProve.Compiler.opened (honest.play before tape (tossesAt ω Bd.proof)).moves name, p < shape.leaves :=
    regular_inside _ _ _ _ _ [] [] regular (named ▸ found) (by simp [FlashProve.Compiler.opened])
  simp only [copyOpened, openedSecond, openedEq] at mem
  unfold copiesOf copyNames at *
  unfold copyShape
  split_ifs at mem ⊢ with zero same
  · exact inside _ _ List.lookup_cons_self place mem
  · cases mem
  · cases e : (protocol before.batch.mode).safeguard with
    | none => simp [e] at same
    | some part =>
      simp only [e, Option.map_some, Option.getD_some, Option.toList_some, List.map_cons, List.map_nil] at same mem inside ⊢
      exact inside _ _ (lookup_second (o := part.copy) rfl fun a first => by cases first; exact same) place mem

end FlashProve.Compiler.Twin2

namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

variable {Safeguard Verdict : Type} {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {honest : Honest protocol Secrets Tape Report}

/-- **How often a draft is cut off.** -/
theorem draft_cut {leak admits bounds} (hides : honest.Hides leak admits bounds) {sizes} (small : honest.Small admits sizes) {string secrets coins randomness}
    {value : Value protocol Tape} {shelf : Shelf} (h : Shelved honest value shelf secrets string coins randomness) (S v) (side : Side protocol Report) (b : Batch T.Mode) {members}
    (texts : side.texts b = members.map fun member : ClientRequest × Bool => (member.1.prompt, member.1.output))
    (runs : honest.Runs ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩ admits) (copies : 0 < (protocol b.mode).model.copies)
    (cells : ∀ k < sizes.moves, ∀ j < 2 ^ 97, Bd.proof (.cell k j) ∈ S b.mode) (tries : ∀ k < sizes.moves, ∀ n < 2 ^ 64, Bd.proof (.try k n) ∈ S b.mode)
    (follows : let before : Before T Secrets := ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩
      ∀ tape ∈ (lawOf (honest.seededTape b.mode)).support, ∀ tosses, (honest.play before tape tosses).result.2 = true →
        side.follows b (honest.prover before tape, honest.slot tape) (honest.play before tape tosses).result.1) {ε : ℝ≥0∞}
    (clean : let before : Before T Secrets := ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩
      avg (lawOf (honest.seededTape b.mode)) (fun tape => avg (lawOf (drawList (4 * (protocol b.mode).slots) 32)) fun drawn => avg (Addr.labLaw (S b.mode)) fun ω =>
        if (honest.play before tape (tossesAt ω Bd.proof)).result.2 = true ∧ HashCore.Hide.Twin2.Finds ω Bd.proof (honest.play before tape (tossesAt ω Bd.proof)).moves 0 ∧
          ¬ CleanDraft S v b.mode value.kept (honest.prover before tape) drawn ω then 1 else 0) ≤ ε) :
    draftLaw honest S v side value b none ≤ hides.abort string + sizes.states / 2 ^ 369 + ε := by
  let before : Before T Secrets := ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩
  have at_ {α β : Type} (p : PMF α) (k : α → PMF β) (y : β) : p.bind k y = avg p fun a => k a y := PMF.bind_apply ..
  have sum {α : Type} (p : PMF α) (f g : α → ℝ≥0∞) : avg p (fun a => f a + g a) = avg p f + avg p g := by simp only [avg, mul_add, ENNReal.tsum_add]
  rw [draftLaw, seatedAt, h.provers, texts, draftFrom, PMF.bind_map, at_]
  refine le_trans (avg_mono _ (g := fun tape => ((honest.attempt before tape).2.dropped + sizes.states / 2 ^ 369) +
    avg (lawOf (drawList (4 * (protocol b.mode).slots) 32)) fun drawn => avg (Addr.labLaw (S b.mode)) fun ω =>
        if (honest.play before tape (tossesAt ω Bd.proof)).result.2 = true ∧ HashCore.Hide.Twin2.Finds ω Bd.proof (honest.play before tape (tossesAt ω Bd.proof)).moves 0 ∧
          ¬ CleanDraft S v b.mode value.kept (honest.prover before tape) drawn ω then 1 else 0) fun tape mem => ?_) ?_
  · obtain ⟨⟨-, regular, few⟩, -⟩ := small.online before runs tape mem
    have dropped := (fair_batch _ cells).dropped _ [] [] _ _ regular fun t => (few t).1
    rw [PMF.tsum_coe, one_mul] at dropped
    have finds := finds_le (p := Addr.labLaw (S b.mode)) (i := Bd.proof) (fun _ _ _ e => by cases e; rfl) (g := fun _ => 1)
      (moves := fun ω => (honest.play before tape (tossesAt ω Bd.proof)).moves) (M := min sizes.moves sizes.states) (fun _ _ _ _ => rfl)
      ((blind_tosses (i := Bd.proof) fun _ _ _ _ => nofun).comp fun τ => (honest.play before tape τ).moves) (fun ω _ => ⟨by obtain ⟨new, e, r⟩ := regular_moves (tossesAt ω Bd.proof) (honest.copies before tape) _ _ _ [] [] regular; exact (show _ = new from e) ▸ r, le_min ((List.length_filterMap_le ..).trans (few _).1) ((works_le_states _ _).trans (few _).2.1)⟩)
      fun k lt n lt' => labLaw_resamples (tries k (lt.trans_le (min_le_left ..)) n lt')
    rw [Prob.expect_const, ← mul_div_assoc, mul_one] at finds
    replace finds := finds.trans (ENNReal.div_le_div_right (Nat.cast_le.2 (min_le_right sizes.moves sizes.states)) _)
    dsimp only [Function.comp]
    rw [at_]
    refine avg_le _ fun told _ => ?_
    rw [at_, add_comm, ← avg_add_const]
    refine avg_mono _ fun drawn _ => ?_
    rw [PMF.map, at_, add_comm]
    refine le_trans (avg_mono _ fun ω _ => ?_) (((sum _ _ _).trans_le (add_le_add_left ((sum _ _ _).trans_le (add_le_add dropped.le finds)) _)))
    by_cases kept : (honest.play before tape (tossesAt ω Bd.proof)).result.2 = true
    · by_cases found : HashCore.Hide.Twin2.Finds ω Bd.proof (honest.play before tape (tossesAt ω Bd.proof)).moves 0
      · by_cases neat : CleanDraft S v b.mode value.kept (honest.prover before tape) drawn ω
        · obtain ⟨ok, result⟩ := draftOk_of hides small runs h mem copies kept found neat
          refine le_trans (le_of_eq (PMF.pure_apply_of_ne _ _ ?_)) zero_le
          exact fun e => nomatch e.trans (if_pos ⟨ok, result ▸ follows tape mem _ kept⟩)
        · exact (PMF.coe_le_one _ _).trans ((if_pos ⟨kept, found, neat⟩).ge.trans le_add_self)
      · exact (PMF.coe_le_one _ _).trans ((by rw [if_neg found, mul_one] : (1 : ℝ≥0∞) * _ = 1).ge.trans (le_add_self.trans le_self_add))
    · exact (PMF.coe_le_one _ _).trans ((if_neg kept).ge.trans (le_self_add.trans le_self_add))
  · rw [sum, avg_add_const]
    exact add_le_add (add_le_add_left (hides.abortOnline before runs) _) clean

theorem mapFile_none {α β : Type} (κ : α → β) (law : FileLaw α) : mapFile κ law none = law none := by
  rw [mapFile, PMF.map_apply, tsum_eq_single none fun o ne => by cases o <;> simp_all]
  simp

/-- The cut of the start: each first attempt is regular, finds and is kept. -/
def PlayedAll {Name : Type} [DecidableEq Name] (ω : At → Digest) (helds : List (Held Name)) : Prop := ∀ entry ∈ helds.zipIdx, Played ω entry.2 entry.1

/-- **How often the start is cut off.** -/
theorem start_cut {leak admits bounds} (hides : honest.Hides leak admits bounds) {sizes} (small : honest.Small admits sizes) {string secrets} (starts : honest.Starts secrets string)
    (S S' v side) (cells : ∀ i < 2, ∀ k < sizes.moves, ∀ j < 2 ^ 97, At.proof i false (.cell k j) ∈ S) (tries : ∀ i < 2, ∀ k < sizes.moves, ∀ n < 2 ^ 64, At.proof i false (.try k n) ∈ S) :
    (makerV honest S S' v PlayedAll secrets string side).start none ≤ hides.abort string + 2 * (sizes.states / 2 ^ 369) := by
  have at_ {α β : Type} (p : PMF α) (k : α → PMF β) (y : β) : p.bind k y = avg p fun a => k a y := PMF.bind_apply ..
  have sum {α : Type} (p : PMF α) (f g : α → ℝ≥0∞) : avg p (fun a => f a + g a) = avg p f + avg p g := by simp only [avg, mul_add, ENNReal.tsum_add]
  let F : Frame honest := ⟨At → Digest, fun _ => Unit, Unit, Addr.labLaw S, fun _ => PMF.pure (), coinsAt honest, fun _ _ => default, fun _ _ => PMF.pure (default, [], ()),
    fun _ _ => PMF.pure (default, ()), fun _ b _ _ => PMF.pure ((b.mode, (⟨[], [], [], [], default, [], []⟩, [], default), []), ()), fun _ _ _ => PMF.pure (none, ())⟩
  have first := first_lost hides F small (fair_start S _ cells) starts
  let moves (r : T.Randomness) (i : ℕ) (ω : At → Digest) := ((honest.held honest.first secrets string (coinsAt honest ω) r)[i]?.map fun held => (heldPlay ω i held).moves).getD []
  let miss (r i ω) : ℝ≥0∞ := 1 * if HashCore.Hide.Twin2.Finds ω (At.proof i false) (moves r i ω) 0 then 0 else 1
  have finds (r) (mem : r ∈ (lawOf honest.sample).support) (i) (two : i < 2) : avg (Addr.labLaw S) (miss r i) ≤ sizes.states / 2 ^ 369 := by
    have := finds_le (p := Addr.labLaw S) (i := At.proof i false) (fun _ _ _ e => by cases e; rfl) (g := fun _ => 1) (moves := moves r i) (M := min sizes.moves sizes.states) (fun _ _ _ _ => rfl)
      (fun ω w n d => ?_) (fun ω _ => ?_) fun k lt n lt' => labLaw_resamples (tries i two k (lt.trans_le (min_le_left ..)) n lt')
    · rw [Prob.expect_const, ← mul_div_assoc, mul_one] at this
      exact this.trans (ENNReal.div_le_div_right (Nat.cast_le.2 (min_le_right sizes.moves sizes.states)) _)
    · have tree (s) : TL.of (Function.update ω (At.proof i false (.try w n)) d) (At.anchor s) 0 = TL.of ω (At.anchor s) 0 := by simp [TL.of]
      have coins : coinsAt honest (Function.update ω (At.proof i false (.try w n)) d) = coinsAt honest ω := funext fun s => by simp [coinsAt, coinsOf, tree]
      have tosses := blind_tosses (i := At.proof i false) (fun _ _ _ _ => nofun) ω w n d
      simp only [moves, heldPlay] at tosses ⊢
      convert congrArg₂ (fun c τ => ((honest.held honest.first secrets string c r)[i]?.map fun held => (held.play τ).moves).getD []) coins tosses
    · simp only [moves]
      cases found : (honest.held honest.first secrets string (coinsAt honest ω) r)[i]? with
      | none => exact ⟨trivial, Nat.zero_le _⟩
      | some held =>
        obtain ⟨⟨-, regular, few⟩, -⟩ := (small.offline secrets string _ starts r mem).2 held (List.mem_of_getElem? found)
        obtain ⟨new, e, r⟩ := regular_moves (tossesAt ω (At.proof i false)) [held.anchor, held.sealed] _ _ _ [] [] regular
        exact ⟨(congrArg (RegularMoves · 0) e).mpr r, le_min ((List.length_filterMap_le ..).trans (few _).1) ((works_le_states _ _).trans (few _).2.1)⟩
  simp only [keptLaw_none, avg] at first
  rw [tsum_swap] at first
  refine (at_ _ _ _).trans_le (le_trans (avg_mono _ (g := fun r => avg (Addr.labLaw S) (fun ω =>
    if honest.KeptOffline honest.first secrets string (coinsAt honest ω) r then 0 else 1) + 2 * (sizes.states / 2 ^ 369)) fun r mem => ?_)
    ((avg_add_const _ _ _).trans_le (add_le_add_left first _)))
  rw [two_mul]
  refine le_trans ((at_ _ _ _).trans_le (avg_mono _ fun ω _ => ?_)) ((sum _ _ _).trans_le (add_le_add_right ((sum _ _ _).trans_le (add_le_add (finds r mem 0 (by omega)) (finds r mem 1 (by omega)))) _))
  by_cases ok : PlayedAll ω (heldOf honest secrets string ω r).1
  · exact le_trans (le_of_eq (PMF.pure_apply_of_ne _ _ fun e => nomatch e.trans (if_pos ok))) zero_le
  refine (PMF.coe_le_one _ _).trans ?_
  by_contra low
  refine ok fun entry inside => ?_
  have found := List.mem_zipIdx_iff_getElem?.1 inside
  simp only [heldOf, List.getElem?_map, Option.map_eq_some_iff] at found
  obtain ⟨held, found, e⟩ := found
  obtain ⟨⟨-, regular, -⟩, -⟩ := (small.offline secrets string _ starts r mem).2 held (List.mem_of_getElem? found)
  have same := heldPlay_trim ω entry.2 (held := held) regular
  have kept : honest.KeptOffline honest.first secrets string (coinsAt honest ω) r := by_contra fun no => low ((if_neg no).ge.trans le_self_add)
  have two : entry.2 < 2 := lt_of_lt_of_le (List.getElem?_eq_some_iff.1 found).1 (by
    have := congrArg List.length (held_copies (protocol honest.first) (honest.committers honest.first secrets r) string (coinsAt honest ω) 0)
    rw [List.length_map] at this
    refine this.le.trans ?_
    unfold copiesOf
    cases (protocol honest.first).safeguard <;> simp)
  rw [← e]
  refine ⟨regular, ?_, same ▸ kept (held, entry.2) (List.mem_zipIdx_iff_getElem?.2 found)⟩
  rw [same]
  by_contra no
  have one : miss r entry.2 ω = 1 := by simp only [miss, moves, found, Option.map_some, Option.getD_some, if_neg no, mul_one]
  refine low (one.ge.trans (le_trans ?_ le_add_self))
  obtain e | e : entry.2 = 0 ∨ entry.2 = 1 := by omega
  · rw [e]; exact le_self_add
  · rw [e]; exact le_add_self

/-- The same at explicit salts. -/
theorem start_cut_salted {leak admits bounds} (hides : honest.Hides leak admits bounds) {sizes} (form : honest.Form admits sizes) {string secrets} (starts : honest.Starts secrets string)
    (S S' v side) {keys} (nodup : keys.Nodup) (cells : ∀ i < 2, ∀ k < sizes.moves, ∀ j < 2 ^ 97, At.proof i false (.cell k j) ∈ S)
    (tries : ∀ i < 2, ∀ k < sizes.moves, ∀ n < 2 ^ 64, At.proof i false (.try k n) ∈ S) :
    (makerS honest S S' v PlayedAll secrets string side keys).start none ≤ hides.abort string + 2 * (sizes.states / 2 ^ 369) := by
  rw [← mapFile_none (fun x => (x.1, x.2.1, x.2.2.2)), start_salted honest S S' v PlayedAll secrets string side keys form nodup]
  exact start_cut hides form.toSmall starts S S' v side cells tries

end FlashProve.Compiler.Twin2
