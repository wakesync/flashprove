-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/ShutAtL.lean: lost_allL's premise on the questions at hidden inputs that are no rows.
-/
import Hide.Twin2.GuessL
import Hide.Twin2.TiedL
import Hide.Twin2.CountAheadL
import Hide.Twin2.LostAllL

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  {honest : Honest protocol Secrets Tape Report} {later : LinkStrategies protocol Secrets Tape}
  {budget : LinkBudget} {leak admits bounds opens} {hides : honest.Hides leak admits bounds} {sizes} (form : honest.Form admits sizes)
  (hidesLinks : honest.HidesLinks later hides budget.links opens) (formLinks : honest.FormLinks later budget.links admits sizes) {secrets : Secrets} {string} (starts : honest.Starts secrets string)
  (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h) {keys : List HeldKey} (nodup : keys.Nodup)
  (covers : Covers keys (protocol honest.first).model.copies sizes.oracles) (side : Side (T := livesTypes later) protocol Report) (members : Batch T.Mode → List (ClientRequest × Bool))
  (texts : ∀ b, side.texts b = (members b).map fun member => (member.1.prompt, member.1.output)) (ok : Batch T.Mode → Prop)
  (may : ∀ b, ok b → honest.Valid secrets ∧ admits b.mode ((members b).map (·.1)) ∨ secrets = honest.blank ∧ members b = [])

include form hidesLinks formLinks starts drawn nodup covers texts may in
theorem shut_atL (told : Batch T.Mode → PMF (BatchLeak Report))
    (under : ∀ coins x, keptLaw (aheadLaw honest later budget.links) (KeptAll honest later budget.links secrets string coins) id (some x) ≠ 0 → ∀ life ≤ budget.links, ∀ b, ok b → ∀ tosses,
      Under (seenL honest later string secrets members side.told coins x life b tosses) ((livesOf hidesLinks string).online told life (familyOf honest later budget.links secrets string coins x life) b tosses))
    (values : List (BitString × Digest)) {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, okWithLinks ok b)
    {adversary : Commitment → List ProofFiles → Adversary ((proofsOnly T.Mode (List ProofFiles) Report).withLinks (List ProofFiles))} {q parts n most : ℕ}
    (bounded : ∀ c p, (adversary c p).Bounded q parts 0) (few : n ≤ most) :
    let table : Table := fun input => (stringValues (protocol honest.first).randomString string input).orElse fun _ => values.lookup input
    let M := makerAheadAt honest later budget.links sizes secrets string side keys
    let D := drafterL honest later budget.links
    let link := linkAhead (linkAtS honest later unasked secrets string keys)
    ((watchedL D (HasUse [6, 23, 24, 26]) M table (fun mode => (protocol mode).slots) (protocol honest.first).slots link budget
        (firstW fun g x => ¬ isRowL honest later budget.links secrets string g x)).experiment scheduler adversary n).run none ≤
      ((looseL D (HasUse [6, 23, 24, 26]) M table (fun mode => (protocol mode).slots) (protocol honest.first).slots link budget).experiment scheduler adversary n).run none +
        ((budget.links + 1) * (allAtL sizes budget.links n (q + values.length) * guessError bounds sizes sizes.start) +
          budget.links * overload (protocol honest.first).model.copies bounds.serves (min most budget.batches)) := by
  intro table M D link
  have rows := rowLetter form formLinks starts covers
  refine (shut_kindL hidesLinks form formLinks starts covers unasked _ _ table sizes.start D (protocol honest.first).slots told n (allAtL sizes budget.links n (q + values.length)) side members texts ok may under
    (HasUse [6, 23, 24, 26]) (fun _ => rfl) (fun k => isRowL honest later budget.links secrets string (k, [])) (fun _ mass => tied_start form starts nodup drawn unasked_quiet rows mass)
    (fun _ _ _ _ good tied one le mass => tied_link formLinks starts nodup drawn unasked_quiet rows good tied one le mass) fits adversary few
    (count_ahead form formLinks starts drawn covers side members texts ok may values fits bounded)).trans (add_le_add_right (add_le_add_left ?_ _) _)
  rw [Nat.cast_succ]
  unfold shutError guessError
  gcongr
  exact le_self_add

end FlashProve.Compiler.Twin2
