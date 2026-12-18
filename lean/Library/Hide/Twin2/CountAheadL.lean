-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/CountAheadL.lean: the public table of the loose world at the salted maker ahead has at most allAtL entries at the end of every run.
-/
import Hide.Twin2.LostAtL
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  {honest : Honest protocol Secrets Tape Report} {later : LinkStrategies protocol Secrets Tape}

variable {budget : LinkBudget} {admits sizes} (form : honest.Form admits sizes) (formLinks : honest.FormLinks later budget.links admits sizes) {secrets : Secrets} {string} (starts : honest.Starts secrets string)
  (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h) {keys : List HeldKey}
  (covers : Covers keys (protocol honest.first).model.copies sizes.oracles) (side : Side (T := livesTypes later) protocol Report) (members : Batch T.Mode → List (ClientRequest × Bool))
  (texts : ∀ b, side.texts b = (members b).map fun member => (member.1.prompt, member.1.output)) (ok : Batch T.Mode → Prop)
  (may : ∀ b, ok b → honest.Valid secrets ∧ admits b.mode ((members b).map (·.1)) ∨ secrets = honest.blank ∧ members b = [])

include form formLinks starts drawn covers texts may in
theorem count_ahead (values : List (BitString × Digest)) {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, okWithLinks ok b)
    {adversary : Commitment → List ProofFiles → Adversary ((proofsOnly T.Mode (List ProofFiles) Report).withLinks (List ProofFiles))} {q parts n : ℕ}
    (bounded : ∀ c p, (adversary c p).Bounded q parts 0) :
    let table : Table := fun input => (stringValues (protocol honest.first).randomString string input).orElse fun _ => values.lookup input
    let M := makerAheadAt honest later budget.links sizes secrets string side keys
    let D := drafterL honest later budget.links
    let link := linkAhead (linkAtS honest later unasked secrets string keys)
    ∀ z, (tracedExperiment (looseL D (HasUse [6, 23, 24, 26]) M table (fun mode => (protocol mode).slots) (protocol honest.first).slots link budget) scheduler adversary n).run (some z) ≠ 0 →
      Sparse (allAtL sizes budget.links n (q + values.length)) z.2.2.1.table := by
  intro table M D link z hz
  let S := box (startBound sizes (protocol honest.first).model.copies)
  have under := startAS_under honest later budget.links secrets string side keys unasked S fun _ => draftAddrs sizes
  have rows := (rows_makerSL honest later budget.links unasked secrets string S (fun _ => draftAddrs sizes) side keys).ahead under
  have links := (atRows_makerSL honest later budget.links unasked secrets string S (fun _ => draftAddrs sizes) side keys).ahead table budget.links under
  have sizes₁ := fileSizes_ahead formLinks starts drawn unasked keys form covers S (fun _ => draftAddrs sizes) side members texts ok may table
  have sizes₂ := LinkSizes.of_rows links fun k m t r good _ one le ho => size_ahead formLinks starts drawn unasked keys covers S (.inl rfl) k m t r good one le ho
  have names := (names_le form starts).1
  rw [tracedExperiment, Twin.run_bind] at hz
  obtain ⟨x, hx, hz⟩ := obind_support hz
  obtain ⟨y, hy, rfl⟩ := some_of_map ((run_then _ _ : (looseL D (HasUse [6, 23, 24, 26]) M table (fun mode => (protocol mode).slots) (protocol honest.first).slots link budget).start.run = _) ▸ hx)
  refine (looseL_count rows sizes₁ sizes₂ (sparse_values (protocol honest.first).randomString string values) fits bounded y hy z hz).sparse.mono ?_
  have a : 4 + (2 * sizes.slots + sizes.batch) + 4 * sizes.slots = sizes.batch + 6 * sizes.slots + 4 := by omega
  have b : budget.links * (sizes.start - (protocol honest.first).randomString.length + sizes.start) ≤ budget.links * (2 * sizes.start) := Nat.mul_le_mul_left _ (by omega)
  have d : 2 * (budget.links + 1) * sizes.start = budget.links * (2 * sizes.start) + 2 * sizes.start := by ring
  simp only [allAtL, a]
  omega

end FlashProve.Compiler.Twin2
