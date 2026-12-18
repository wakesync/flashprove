-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LostAll.lean: world I's abort on one side is at most lostAll (Hide/Twin2/Sum). About definitions, not programs.
-/
import Hide.Twin2.LostSide
import Hide.Twin2.Rows
import Hide.Twin2.RowsRoom
import Hide.Twin2.Sum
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

include hides form starts drawn nodup covers texts may in
/-- **World I's abort on one side.** -/
theorem lost_all (told' : Batch T.Mode → Told Report → PMF (Told Report))
    (tells : ∀ b coins randomness tape, side.told b (honest.slot tape) = told' b (honest.told ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩ tape))
    (follows : ∀ b coins randomness, let before : Before T Secrets := ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩
      honest.Runs before admits → ∀ tape ∈ (lawOf (honest.seededTape b.mode)).support, ∀ tosses, (honest.play before tape tosses).result.2 = true →
        side.follows b (honest.prover before tape, honest.slot tape) (honest.play before tape tosses).result.1)
    (told) (under : ∀ coins, ∀ randomness ∈ (lawOf honest.sample).support, honest.KeptOffline honest.first secrets string coins randomness → ∀ b, ok b → ∀ tosses,
      Under (seenBy honest string secrets members side.told coins randomness b tosses) (online hides string told (honest.offline honest.first secrets string coins randomness) b tosses))
    (values : List (BitString × Digest)) {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, ok b)
    {adversary : Commitment → List ProofFiles → Adversary (proofsOnly T.Mode (List ProofFiles) Report)} {q parts n most : ℕ} (bounded : ∀ c p, (adversary c p).Bounded q parts 0) (few : n ≤ most)
    {εs : ℝ≥0∞} (misfit : eventProbability (fileO (fun input => (stringValues (protocol honest.first).randomString string input).orElse fun _ => values.lookup input)
      (makerAt honest sizes secrets string side keys).start) (Misfit (HasUse [6, 23, 24, 26]) []) ≤ εs)
    (small : 2 * ((sizes.states : ℝ≥0∞) / 2 ^ 369) + εs ≤ startError bounds.guess sizes (protocol honest.first).model.copies (values.length + sizes.start)) :
    ((draftedI honest.drafter (HasUse [6, 23, 24, 26])
      (honest.makerI (startLetters honest (box (startBound sizes (protocol honest.first).model.copies)) (fun _ => draftAddrs sizes) unasked (startOk honest) secrets string) secrets string side)
      (fun input => (stringValues (protocol honest.first).randomString string input).orElse fun _ => values.lookup input)
      (fun mode => (protocol mode).slots) (protocol honest.first).slots).experiment scheduler adversary n).run none ≤
      lostAll (hides.abort string) bounds sizes (protocol honest.first).model.copies most (q + values.length) := by
  obtain ⟨r, hr⟩ := (lawOf honest.sample).support_nonempty
  have trees : (rowTrees honest).card ≤ 2 * (protocol honest.first).model.copies := rows_card _
  refine (lost_side hides form starts drawn nodup covers side members texts ok may told' tells follows told under values fits bounded misfit
    (rows_kind form.toSmall starts covers unasked _ _ side (rows_inside form.toSmall starts drawn hr) (rows_few form.toSmall starts drawn hr) _ _ _ _ scheduler bounded n)).trans
    (lost_le few (le_of_eq (by simp only [allAt]; omega)) (by rw [add_assoc]; exact add_le_add le_rfl small) le_rfl le_rfl ?_ le_rfl)
  unfold rowError
  have : ((rowTrees honest).card : ℝ≥0∞) ≤ 2 * (protocol honest.first).model.copies := by exact_mod_cast trees
  push_cast
  gcongr
  exact le_self_add

end FlashProve.Compiler.Twin2
