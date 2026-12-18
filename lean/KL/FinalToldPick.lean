-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalToldPick.lean: statement 6 where the prover picks ahead between a first program and a total one, with the pick told; stand-ins for kits with first rooms. -/
import KL.FinalWholeCheck
import KL.FinalLinks
import KL.WholeAsked
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open scoped ENNReal Classical
/-- The last bit of a request's number says whether the tried places serve it; the rest is the client's own number. -/
def either {α : Type} (seat tried : ℕ → α) (number : ℕ) : α := if number % 2 = 1 then tried (number / 2) else seat (number / 2)
/-- The request with this bit set by a rule on the client's number and the text. -/
def marked (rule : ℕ → List Token × List Token → Prop) (request : ClientRequest) : ClientRequest :=
  { request with nonce := 2 * (request.nonce / 2) + if rule (request.nonce / 2) (request.prompt, request.output) then 1 else 0 }
/-- Each request has a form that tells the pick, with the same number and text. -/
theorem marked_isTold (rule request) : marked rule (marked rule request) = marked rule request ∧ (marked rule request).nonce / 2 = request.nonce / 2 ∧
    ∀ {α : Type} (seat tried : ℕ → α), either seat tried (marked rule request).nonce = if rule (request.nonce / 2) (request.prompt, request.output) then tried (request.nonce / 2) else seat (request.nonce / 2) := by
  have e : (marked rule request).nonce / 2 = request.nonce / 2 := by simp only [marked]; split <;> omega
  refine ⟨by rw [marked, e]; rfl, e, fun _ _ => ?_⟩
  rw [either, e]; simp only [marked]; by_cases c : rule (request.nonce / 2) (request.prompt, request.output) <;> simp [c]
namespace Rooms
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (staff : rooms.Staff)
/-- The room takes the text, and its program has tables for it at these secrets. -/
def Staff.Proves (secrets : rooms.Weights × rooms.Safeguard) (places : rooms.Places) (text : List Token × List Token) : Prop := (rooms.setup places.1).WellFormed text.1 text.2 ∧ staff.troupe.Fits secrets places [⟨0, text.1, text.2⟩]
variable (seat tried : ℕ → List Token × List Token → rooms.Places) (choice : rooms.Weights × rooms.Safeguard → ℕ → List Token × List Token → Prop) (budget : LinkBudget) (safeguard : rooms.Safeguard)
namespace Staff
/-- **The pick**: the tried places, if the provider so chooses and they can prove the text. -/
def ran (secrets : rooms.Weights × rooms.Safeguard) : ClientRequest → ClientRequest := marked fun number text => choice secrets number text ∧ staff.Proves secrets (tried number text) text
end Staff
end Rooms
end KL.Final
