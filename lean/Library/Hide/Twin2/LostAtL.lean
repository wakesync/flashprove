-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LostAtL.lean: how often world I with links aborts at the salted maker ahead, with all kinds joined but the two kinds of questions at hidden inputs of the setup and the links,
which stand as letters. About definitions, not programs.
-/
import Hide.Twin2.BatchL
import Hide.Twin2.LinkClose
import Hide.Twin2.CutL
import Hide.Twin2.SumL
import Hide.Twin2.SizesL
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  {honest : Honest protocol Secrets Tape Report} {later : LinkStrategies protocol Secrets Tape}

variable {budget : LinkBudget} {leak admits bounds opens} (hides : honest.Hides leak admits bounds) {sizes} (form : honest.Form admits sizes)
  (hidesLinks : honest.HidesLinks later hides budget.links opens) (formLinks : honest.FormLinks later budget.links admits sizes) {secrets : Secrets} {string} (starts : honest.Starts secrets string)
  (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h) {keys : List HeldKey} (nodup : keys.Nodup)
  (covers : Covers keys (protocol honest.first).model.copies sizes.oracles) (side : Side (T := livesTypes later) protocol Report) (members : Batch T.Mode → List (ClientRequest × Bool))
  (texts : ∀ b, side.texts b = (members b).map fun member => (member.1.prompt, member.1.output)) (ok : Batch T.Mode → Prop)
  (may : ∀ b, ok b → honest.Valid secrets ∧ admits b.mode ((members b).map (·.1)) ∨ secrets = honest.blank ∧ members b = [])

/-- All inputs that are known or asked in a run with links. -/
def allAtL (sizes : ProverSizes) (links b q : ℕ) : ℕ := q + 2 * (links + 1) * sizes.start + b * (sizes.batch + 6 * sizes.slots + 4)

/-- The salted maker ahead at the letters of both sides. -/
abbrev makerAheadAt (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape) (links : ℕ) (sizes : ProverSizes) (secrets : Secrets) (string : List Bytes)
    (side : Side (T := livesTypes later) protocol Report) (keys : List HeldKey) :=
  makerAS honest later links unasked secrets string (box (startBound sizes (protocol honest.first).model.copies)) (fun _ => draftAddrs sizes) side keys

include hides form hidesLinks formLinks starts drawn nodup covers texts may in
/-- Misfits and the hidden inputs of batches, late. -/
theorem later_lateAt
    (follows : ∀ b coins randomness, let before : Before T Secrets := ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩
      honest.Runs before admits → ∀ tape ∈ (lawOf (honest.seededTape b.mode)).support, ∀ tosses, (honest.play before tape tosses).result.2 = true →
        (side.home later).follows b (honest.prover before tape, honest.slot tape) (honest.play before tape tosses).result.1)
    (followsAfter : ∀ n ∈ Set.Icc 1 budget.links, ∀ b coins randomness, let before : Before (linkTypes later) Secrets := ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩
      (honest.atLink later n).Runs before admits → ∀ tape ∈ (lawOf (honest.seededTape b.mode)).support, ∀ tosses, ((honest.atLink later n).play before tape tosses).result.2 = true →
        (side.after later).follows b ((honest.atLink later n).prover before tape, honest.slot tape) ((honest.atLink later n).play before tape tosses).result.1)
    (told' : Batch T.Mode → Told Report → PMF (Told Report))
    (tells : ∀ b coins randomness tape, side.told b (honest.slot tape) = told' b (honest.told ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩ tape))
    (tellsAfter : ∀ n b coins randomness tape, side.told b (honest.slot tape) = told' b ((honest.atLink later n).told ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩ tape))
    (values : List (BitString × Digest)) {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, okWithLinks ok b)
    {adversary : Commitment → List ProofFiles → Adversary ((proofsOnly T.Mode (List ProofFiles) Report).withLinks (List ProofFiles))} {q parts n : ℕ}
    (bounded : ∀ c p, (adversary c p).Bounded q parts 0) :
    ((watchedL (drafterL honest later budget.links) (HasUse [6, 23, 24, 26])
      (makerLateAt honest later budget.links sizes secrets string (box (startBound sizes (protocol honest.first).model.copies)) side keys)
      (fun input => (stringValues (protocol honest.first).randomString string input).orElse fun _ => values.lookup input) (fun mode => (protocol mode).slots) (protocol honest.first).slots
      (fun k m => (linkDrawsS later (box (startBound sizes (protocol honest.first).model.copies)) keys).map (linkAtS' honest later unasked secrets string keys k m)) budget laterW).experiment
        scheduler adversary n).run none ≤
      hides.abort string + startError bounds.guess sizes (protocol honest.first).model.copies (values.length + sizes.start) +
        (n * (hides.abort string + sizes.states / 2 ^ 369 + draftApart sizes.states sizes.oracles sizes.slots (2 * sizes.slots + sizes.batch) bounds.guess) +
          n * (allAtL sizes budget.links n (q + values.length) * draftNew sizes.states sizes.oracles sizes.slots (2 * sizes.slots + sizes.batch) bounds.guess) +
          budget.links * (linkOnce bounds.guess sizes (protocol honest.first).model.copies +
            allAtL sizes budget.links n (q + values.length) * linkEach bounds.guess sizes (protocol honest.first).model.copies)) := by
  have rows := rows_makerSL honest later budget.links unasked secrets string (box (startBound sizes (protocol honest.first).model.copies)) (fun _ => draftAddrs sizes) side keys
  have sizes₁ := fileSizes_late formLinks starts drawn unasked keys form covers (box (startBound sizes (protocol honest.first).model.copies)) (fun _ => draftAddrs sizes) side members texts ok may
    fun input => (stringValues (protocol honest.first).randomString string input).orElse fun _ => values.lookup input
  have sizes₂ := linkSizes_late formLinks starts drawn unasked keys covers (box (startBound sizes (protocol honest.first).model.copies)) (fun _ => draftAddrs sizes) side
    fun input => (stringValues (protocol honest.first).randomString string input).orElse fun _ => values.lookup input
  have names := (names_le form starts).1
  refine later_late (fun _ => rfl) rows sizes₁ sizes₂ (sparse_values (protocol honest.first).randomString string values) (start_abortL hides form starts drawn nodup covers values _ side _ _ rows)
    (fun t s b knows functional okb => ?_) (fun s b g okb guess => ?_) (fun t s m knows functional one le => ?_) fits bounded ?_
  · exact batch_abortL hides form hidesLinks formLinks starts side members texts ok may _ keys _ _ follows followsAfter rows knows.1 knows.1.1.2.2 (GoodSL.shelvedIn _ _ _ knows.1.1.1) functional okb
  · exact batch_guessL hides form hidesLinks formLinks starts side members texts ok may _ keys _ _ told' tells tellsAfter s (GoodSL.shelvedIn _ _ _ g.1) okb guess
  · refine (link_abort formLinks one le starts nodup hidesLinks form covers drawn knows.1 functional knows.1.1.2.1 knows.1.1.1.2.1 knows.2.2 fun r hr => ?_).trans (add_le_add le_add_self le_rfl)
    obtain ⟨program, a, b⟩ := fileO_some hr
    exact (((atRows_late honest later budget.links unasked secrets string _ (fun _ => draftAddrs sizes) side keys).late default budget.links
      fun _ => linkDrawsS later (box (startBound sizes (protocol honest.first).model.copies)) keys).link s.2.1 m s.1.table [] program _ knows.2.1 one le a
      (runI_of_runL b)).1
  · have a : 4 + (2 * sizes.slots + sizes.batch) + 4 * sizes.slots = sizes.batch + 6 * sizes.slots + 4 := by omega
    have b : budget.links * (sizes.start - (protocol honest.first).randomString.length + sizes.start) ≤ budget.links * (2 * sizes.start) := Nat.mul_le_mul_left _ (by omega)
    have d : 2 * (budget.links + 1) * sizes.start = budget.links * (2 * sizes.start) + 2 * sizes.start := by ring
    simp only [allAtL, a]
    omega

include hides form hidesLinks formLinks starts drawn nodup covers texts may in
/-- **World I's abort with links on one side.** -/
theorem lost_atL
    (follows : ∀ b coins randomness, let before : Before T Secrets := ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩
      honest.Runs before admits → ∀ tape ∈ (lawOf (honest.seededTape b.mode)).support, ∀ tosses, (honest.play before tape tosses).result.2 = true →
        (side.home later).follows b (honest.prover before tape, honest.slot tape) (honest.play before tape tosses).result.1)
    (followsAfter : ∀ n ∈ Set.Icc 1 budget.links, ∀ b coins randomness, let before : Before (linkTypes later) Secrets := ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩
      (honest.atLink later n).Runs before admits → ∀ tape ∈ (lawOf (honest.seededTape b.mode)).support, ∀ tosses, ((honest.atLink later n).play before tape tosses).result.2 = true →
        (side.after later).follows b ((honest.atLink later n).prover before tape, honest.slot tape) ((honest.atLink later n).play before tape tosses).result.1)
    (told' : Batch T.Mode → Told Report → PMF (Told Report))
    (tells : ∀ b coins randomness tape, side.told b (honest.slot tape) = told' b (honest.told ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩ tape))
    (tellsAfter : ∀ n b coins randomness tape, side.told b (honest.slot tape) = told' b ((honest.atLink later n).told ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩ tape))
    (values : List (BitString × Digest)) {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, okWithLinks ok b)
    {adversary : Commitment → List ProofFiles → Adversary ((proofsOnly T.Mode (List ProofFiles) Report).withLinks (List ProofFiles))} {q parts n most : ℕ}
    (bounded : ∀ c p, (adversary c p).Bounded q parts 0) (few : n ≤ most) {c₁ c₂} (cover : ∀ g x, c₁ g x ∨ c₂ g x) {e₁ e₂ crowd : ℝ≥0∞} :
    let table : Table := fun input => (stringValues (protocol honest.first).randomString string input).orElse fun _ => values.lookup input
    let M := makerAheadAt honest later budget.links sizes secrets string side keys
    let D := drafterL honest later budget.links
    let link := linkAhead (linkAtS honest later unasked secrets string keys)
    let all := allAtL sizes budget.links n (q + values.length)
    let c := (protocol honest.first).model.copies
    ((watchedL D (HasUse [6, 23, 24, 26]) M table (fun mode => (protocol mode).slots) (protocol honest.first).slots link budget (firstW c₁)).experiment scheduler adversary n).run none ≤
      ((looseL D (HasUse [6, 23, 24, 26]) M table (fun mode => (protocol mode).slots) (protocol honest.first).slots link budget).experiment scheduler adversary n).run none + e₁ →
    ((watchedL D (HasUse [6, 23, 24, 26]) M table (fun mode => (protocol mode).slots) (protocol honest.first).slots link budget (firstW c₂)).experiment scheduler adversary n).run none ≤
      ((looseL D (HasUse [6, 23, 24, 26]) M table (fun mode => (protocol mode).slots) (protocol honest.first).slots link budget).experiment scheduler adversary n).run none + (e₂ + crowd) →
    e₁ ≤ (q + 4 * n : ℕ) * rowErrorL sizes c + budget.links * (all * rowErrorL sizes c) →
    e₂ ≤ (budget.links + 1) * (all * (2 * (sizes.oracles + 2) / 2 ^ 256 + sizes.start / 2 ^ 512 + 6 * sizes.oracles * sizes.start * bounds.guess)) →
    (((draftedI D (HasUse [6, 23, 24, 26]) M table (fun mode => (protocol mode).slots) (protocol honest.first).slots).withLinks (linkI (HasUse [6, 23, 24, 26]) link) budget).experiment
      scheduler adversary n).run none ≤ lostL (hides.abort string) bounds sizes c budget.links most (q + values.length) + crowd := by
  intro table M D link all c h₁ h₂ b₁ b₂
  have under := startAS_under honest later budget.links secrets string side keys unasked (box (startBound sizes c)) fun _ => draftAddrs sizes
  have rows := rows_makerSL honest later budget.links unasked secrets string (box (startBound sizes c)) (fun _ => draftAddrs sizes) side keys
  have late := later_lateAt hides form hidesLinks formLinks starts drawn nodup covers side members texts ok may follows followsAfter told' tells tellsAfter values fits bounded (n := n)
  have cut := startAS_cut (S := box (startBound sizes c)) hidesLinks formLinks starts
    (fun i two k lt j lt' => mem_box ⟨by unfold startBound; omega, by unfold startBound; omega, by unfold startBound; omega⟩) unasked (fun _ => draftAddrs sizes) side keys
  have ahead := later_ahead D (HasUse [6, 23, 24, 26]) (makerLateAt honest later budget.links sizes secrets string (box (startBound sizes c)) side keys) table (fun mode => (protocol mode).slots)
    (protocol honest.first).slots (fun _ => linkDrawsS later (box (startBound sizes c)) keys) (linkAtS' honest later unasked secrets string keys) budget
    (fun _ one le => aheadS_fresh later budget.links keys _ one le) under cut scheduler adversary n
  have swap := ahead_swap honest later unasked secrets string (box (startBound sizes c)) (fun _ => draftAddrs sizes) side keys D (HasUse [6, 23, 24, 26]) budget table
    (fun mode => (protocol mode).slots) (protocol honest.first).slots laterW scheduler adversary n
  have links := (atRows_makerSL honest later budget.links unasked secrets string (box (startBound sizes c)) (fun _ => draftAddrs sizes) side keys).ahead table budget.links under
  have sum := lost_kinds_le (abort := hides.abort string) (all := all) (γ := crowd) (t := values.length) few (le_of_eq (by simp only [all, allAtL]; omega)) le_rfl le_rfl le_rfl
    (add_le_add le_rfl (link_sum bounds.guess sizes c all)) b₁ b₂
  refine (lost_kindsL (rows.ahead under) links cover (swap.trans (ahead.trans (add_le_add le_rfl late))) h₁ h₂).trans (le_trans (le_of_eq ?_) sum)
  ring

end FlashProve.Compiler.Twin2
