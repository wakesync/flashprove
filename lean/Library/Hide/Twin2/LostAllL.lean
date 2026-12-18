-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LostAllL.lean: world I's abort with links on one side is at most lostLC (Hide/Twin2/SumL). About definitions, not programs.
-/
import Hide.Twin2.LostAtL
import Hide.Twin2.RowsL
import Hide.Twin2.RowsRoomL
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

theorem rows_share {sizes : ProverSizes} {c links card q n all : ℕ} (few : card ≤ 2 * (c + 2) + links * (2 * c)) (le : q ≤ all) :
    (q : ℝ≥0∞) * (card / 2 ^ 256 + ((links + 1) * sizes.start : ℕ) / 2 ^ 512) ≤ (q + 4 * n : ℕ) * rowErrorL sizes c + links * (all * rowErrorL sizes c) := by
  have a : (card : ℝ≥0∞) ≤ 2 * (c + 2) + links * (2 * (c + 2)) := by
    exact_mod_cast few.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  have b : (q : ℝ≥0∞) ≤ all := by exact_mod_cast le
  calc (q : ℝ≥0∞) * (card / 2 ^ 256 + ((links + 1) * sizes.start : ℕ) / 2 ^ 512) ≤ q * ((2 * (c + 2) + links * (2 * (c + 2))) / 2 ^ 256 + ((links + 1) * sizes.start : ℕ) / 2 ^ 512) := by gcongr
    _ = q * rowErrorL sizes c + links * (q * rowErrorL sizes c) := by simp only [rowErrorL, div_eq_mul_inv]; push_cast; ring
    _ ≤ _ := by gcongr; exact Nat.le_add_right _ _

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  {honest : Honest protocol Secrets Tape Report} {later : LinkStrategies protocol Secrets Tape}

variable {budget : LinkBudget} {leak admits bounds opens} (hides : honest.Hides leak admits bounds) {sizes} (form : honest.Form admits sizes)
  (hidesLinks : honest.HidesLinks later hides budget.links opens) (formLinks : honest.FormLinks later budget.links admits sizes) {secrets : Secrets} {string} (starts : honest.Starts secrets string)
  (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h) {keys : List HeldKey} (nodup : keys.Nodup)
  (covers : Covers keys (protocol honest.first).model.copies sizes.oracles) (side : Side (T := livesTypes later) protocol Report) (members : Batch T.Mode → List (ClientRequest × Bool))
  (texts : ∀ b, side.texts b = (members b).map fun member => (member.1.prompt, member.1.output)) (ok : Batch T.Mode → Prop)
  (may : ∀ b, ok b → honest.Valid secrets ∧ admits b.mode ((members b).map (·.1)) ∨ secrets = honest.blank ∧ members b = [])

include hides form hidesLinks formLinks starts drawn nodup covers texts may in
/-- **World I's abort with links on one side**, given the questions at hidden inputs that are no rows. -/
theorem lost_allL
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
    (bounded : ∀ c p, (adversary c p).Bounded q parts 0) (few : n ≤ most) {crowd : ℝ≥0∞} :
    let table : Table := fun input => (stringValues (protocol honest.first).randomString string input).orElse fun _ => values.lookup input
    let M := makerAheadAt honest later budget.links sizes secrets string side keys
    let D := drafterL honest later budget.links
    let link := linkAhead (linkAtS honest later unasked secrets string keys)
    ((watchedL D (HasUse [6, 23, 24, 26]) M table (fun mode => (protocol mode).slots) (protocol honest.first).slots link budget
        (firstW fun g x => ¬ isRowL honest later budget.links secrets string g x)).experiment scheduler adversary n).run none ≤
      ((looseL D (HasUse [6, 23, 24, 26]) M table (fun mode => (protocol mode).slots) (protocol honest.first).slots link budget).experiment scheduler adversary n).run none +
        ((budget.links + 1) * (allAtL sizes budget.links n (q + values.length) * guessError bounds sizes sizes.start) + crowd) →
    (((draftedI D (HasUse [6, 23, 24, 26]) M table (fun mode => (protocol mode).slots) (protocol honest.first).slots).withLinks (linkI (HasUse [6, 23, 24, 26]) link) budget).experiment
      scheduler adversary n).run none ≤ lostL (hides.abort string) bounds sizes (protocol honest.first).model.copies budget.links most (q + values.length) + crowd := by
  intro table M D link h₂
  obtain ⟨r, hr⟩ := (lawOf honest.sample).support_nonempty
  exact lost_atL hides form hidesLinks formLinks starts drawn nodup covers side members texts ok may follows followsAfter told' tells tellsAfter values fits bounded few
    (fun g x => em (isRowL honest later budget.links secrets string g x))
    (rows_kindL form.toSmall starts covers unasked table _ side budget (rowsL_inside form.toSmall starts drawn hr _) (rowsL_few form.toSmall starts drawn hr _) formLinks D _ _ _ scheduler bounded n)
    h₂ (rows_share (rowsL_card _) (by unfold allAtL; omega)) le_rfl

end FlashProve.Compiler.Twin2
