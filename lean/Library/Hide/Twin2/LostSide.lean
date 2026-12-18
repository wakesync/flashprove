-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LostSide.lean: world I's abort on one side, with all kinds joined but two, which stand as letters: the start's misfit and the questions at rows.
About definitions, not programs.
-/
import Hide.Twin2.LostAt
import Hide.Twin2.Aborts
import Hide.Twin2.StartKind
import Hide.Twin2.StringKnown
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  {honest : Honest protocol Secrets Tape Report} {leak admits bounds} (hides : honest.Hides leak admits bounds) {sizes} (form : honest.Form admits sizes) {secrets : Secrets} {string}
  (starts : honest.Starts secrets string) (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h) {keys : List HeldKey} (nodup : keys.Nodup)
  (covers : Covers keys (protocol honest.first).model.copies sizes.oracles) (side : Side protocol Report) (members : Batch T.Mode → List (ClientRequest × Bool))
  (texts : ∀ b, side.texts b = (members b).map fun member => (member.1.prompt, member.1.output)) (ok : Batch T.Mode → Prop)
  (may : ∀ b, ok b → honest.Valid secrets ∧ admits b.mode ((members b).map (·.1)) ∨ secrets = honest.blank ∧ members b = [])

/-- The maker of both sides. -/
abbrev makerAt (honest : Honest protocol Secrets Tape Report) (sizes : ProverSizes) (secrets : Secrets) (string : List Bytes) (side : Side protocol Report) (keys : List HeldKey) :=
  makerS honest (box (startBound sizes (protocol honest.first).model.copies)) (fun _ => draftAddrs sizes) unasked (startOk honest) secrets string side keys

/-- All inputs that are known or asked in a run with q questions, m prescribed values beside the string, and b batches. -/
def allAt (sizes : ProverSizes) (b q : ℕ) : ℕ := q + 2 * sizes.start + b * (sizes.batch + 6 * sizes.slots + 4)

include hides form starts drawn nodup covers texts may in
/-- **World I's abort on one side.** -/
theorem lost_side (told' : Batch T.Mode → Told Report → PMF (Told Report))
    (tells : ∀ b coins randomness tape, side.told b (honest.slot tape) = told' b (honest.told ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩ tape))
    (follows : ∀ b coins randomness, let before : Before T Secrets := ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩
      honest.Runs before admits → ∀ tape ∈ (lawOf (honest.seededTape b.mode)).support, ∀ tosses, (honest.play before tape tosses).result.2 = true →
        side.follows b (honest.prover before tape, honest.slot tape) (honest.play before tape tosses).result.1)
    (told) (under : ∀ coins, ∀ randomness ∈ (lawOf honest.sample).support, honest.KeptOffline honest.first secrets string coins randomness → ∀ b, ok b → ∀ tosses,
      Under (seenBy honest string secrets members side.told coins randomness b tosses) (online hides string told (honest.offline honest.first secrets string coins randomness) b tosses))
    (values : List (BitString × Digest)) {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, ok b)
    {adversary : Commitment → List ProofFiles → Adversary (proofsOnly T.Mode (List ProofFiles) Report)} {q parts n : ℕ} (bounded : ∀ c p, (adversary c p).Bounded q parts 0) {εs e₁ : ℝ≥0∞} :
    let table : Table := fun input => (stringValues (protocol honest.first).randomString string input).orElse fun _ => values.lookup input
    let all := allAt sizes n (q + values.length)
    eventProbability (fileO table (makerAt honest sizes secrets string side keys).start) (Misfit (HasUse [6, 23, 24, 26]) []) ≤ εs →
    ((World.tested _ (firstTest honest.drafter (HasUse [6, 23, 24, 26]) (makerAt honest sizes secrets string side keys) table (fun mode => (protocol mode).slots)
        (protocol honest.first).slots fun k x => IsRow (protocol honest.first).model.copies k.2.log x)).experiment scheduler adversary n).run none ≤
      ((looseI honest.drafter (HasUse [6, 23, 24, 26]) (makerAt honest sizes secrets string side keys) table (fun mode => (protocol mode).slots)
        (protocol honest.first).slots).experiment scheduler adversary n).run none + e₁ →
    ((draftedI honest.drafter (HasUse [6, 23, 24, 26])
      (honest.makerI (startLetters honest (box (startBound sizes (protocol honest.first).model.copies)) (fun _ => draftAddrs sizes) unasked (startOk honest) secrets string) secrets string side) table
      (fun mode => (protocol mode).slots) (protocol honest.first).slots).experiment scheduler adversary n).run none ≤
      hides.abort string + 2 * (sizes.states / 2 ^ 369) + εs +
        (n * (hides.abort string + sizes.states / 2 ^ 369 + draftApart sizes.states sizes.oracles sizes.slots (2 * sizes.slots + sizes.batch) bounds.guess) +
          n * (all * draftNew sizes.states sizes.oracles sizes.slots (2 * sizes.slots + sizes.batch) bounds.guess)) + e₁ + all * guessError bounds sizes sizes.start := by
  intro table all misfit rows
  have r := rows_makerS honest (box (startBound sizes (protocol honest.first).model.copies)) (fun _ => draftAddrs sizes) unasked (startOk honest) secrets string side keys
  have counts := fileSizes_at unasked (box (startBound sizes (protocol honest.first).model.copies)) (fun _ => draftAddrs sizes) side form starts drawn covers nodup members texts ok may table
  have few := sparse_values (protocol honest.first).randomString string values
  have names := (names_le form starts).1
  have room : (protocol honest.first).randomString.length + values.length + (sizes.start - (protocol honest.first).randomString.length + sizes.start) + q +
      n * (4 + (2 * sizes.slots + sizes.batch) + 4 * sizes.slots) ≤ all := by
    have : 4 + (2 * sizes.slots + sizes.batch) + 4 * sizes.slots = sizes.batch + 6 * sizes.slots + 4 := by omega
    simp only [all, allAt, this]
    omega
  refine lost_at _ _ _ side form starts members texts ok may hides nodup told' tells (fun _ h => h.1) table _ counts few
    (start_abort hides form starts side nodup table _ _ _ r misfit) (fun t s b knows functional okb => ?_) ?_ fits bounded room _ rows
    (start_kind hides form starts covers _ _ _ table side _ (start_neat form starts _ table nodup drawn unasked_quiet) members texts ok may told under _ fits adversary n
      fun y hy z hz => (loose_count r counts few fits bounded y hy z hz).mono room)
  · exact batch_abort_at hides form starts unasked_quiet side table _ _ _ members texts ok may follows (fun x m => by simp [unasked, m]) r t s b knows functional okb
  · unfold draftNew
    push_cast
    gcongr
    exact le_add_right (le_add_right le_add_self)

end FlashProve.Compiler.Twin2
