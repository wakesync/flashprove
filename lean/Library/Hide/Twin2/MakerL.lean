-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/MakerL.lean: THE maker of world I with links. It is the maker of world I at Honest.lives, with all links' draws made at the start (Hide/Twin2/Ahead) and the
start cut unless the first attempts of all links are kept (makerAR of Hide/Twin2/LinkValue); a link is linkAt at the draw of its number. worldL is world I with links over it, and
worldL_late: it lies under the world that draws each link at its turn.
-/
import Hide.Twin2.Top
import Hide.Twin2.LinkValue

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape)
  (links : ℕ) (sizes : ProverSizes) (secrets : Secrets) (string : List Bytes) (side : Side (T := livesTypes later) protocol Report)

/-- The listed addresses of a release. -/
abbrev releaseBox : Finset At := box (startBound sizes (protocol honest.first).model.copies)

/-- The maker that draws each link at its turn. -/
abbrev makerLate : MakerI T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Report :=
  (honest.lives later links).makerI (lettersAt (honest.lives later links) sizes secrets string) secrets string side

/-- The link at a draw. -/
abbrev linkOf := linkAt honest later unasked (linkLetters honest later secrets string) secrets string

/-- **The maker of world I with links**: makerAR at the letters of the top. -/
abbrev makerL : MakerI T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Report :=
  makerAR honest later links unasked secrets string (releaseBox honest sizes) (batchBox sizes) side

/-- Its links. -/
abbrev linkL : (makerL honest later links sizes secrets string side).Kept → ℕ → FileLaw (List ProofFiles × (makerL honest later links sizes secrets string side).Kept) :=
  linkAhead (linkOf honest later secrets string)

variable (budget : LinkBudget) (table : Table)

/-- World I over a maker and its links, with the tail of the honest side in lives. -/
abbrev worldOver (M : MakerI T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Report) (link : M.Kept → ℕ → FileLaw (List ProofFiles × M.Kept)) :
    World (OptionT PMF) ((proofsOnly T.Mode (List ProofFiles) Report).withLinks (List ProofFiles)) :=
  (draftedI ((honest.lives later budget.links).drafter) (HasUse [6, 23, 24, 26]) M table
    (fun mode => (protocol mode).slots) (protocol honest.first).slots).withLinks (linkI (HasUse [6, 23, 24, 26]) link) budget

variable (side : Side (T := livesTypes later) protocol Report)

/-- **World I with links.** -/
def worldL := worldOver honest later budget table (makerL honest later budget.links sizes secrets string side) (linkL honest later budget.links sizes secrets string side)

/-- World I that draws each link at its turn. -/
def worldLate := worldOver honest later budget table (makerLate honest later budget.links sizes secrets string side)
  (linkLaw honest later unasked (linkLetters honest later secrets string) secrets string (releaseBox honest sizes))

/-- **Drawn ahead and cut, world I with links lies under the world that draws at the turn.** -/
theorem worldL_late (scheduler adversary n) : UnderA ((worldL honest later sizes secrets string budget table side).experiment scheduler adversary n).run
    ((worldLate honest later sizes secrets string budget table side).experiment scheduler adversary n).run :=
  ahead_underA _ _ (makerLate honest later budget.links sizes secrets string side) (fun _ => linkDraws later (releaseBox honest sizes)) (linkOf honest later secrets string) budget
    (fun _ one le => ahead_fresh later budget.links (releaseBox honest sizes) one le)
    (startAR_under honest later budget.links unasked secrets string (releaseBox honest sizes) (batchBox sizes) side) table _ _ scheduler adversary n

end FlashProve.Compiler.Twin2
