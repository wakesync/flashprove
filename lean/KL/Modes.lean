-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Modes.lean: the kernel's price of one file of each kind, and bounds for it. -/
import KL.Compile
import KL.ModesKit
import Face.Final.IopChargesOnce
import Face.Final.BareCompiled
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
open VerifiableInference
variable {p : ℕ} [Big p] (S : System p) (T : ServiceTypes) (proof : T.Package → ProofFiles) {Secrets : Type} {Tape : S.Mode → Type}
  (provers : Iop.Provers (T := S.types T proof) S.family Secrets Tape) (draws : Iop.Draws (S.types T proof) Tape)
  (nextToken : S.Mode → S.Weights → List Token → Option Token) (claims : ServiceClaims (S.types T proof))
  (other : OtherFiles (Iop.laidOut (T := S.types T proof) S.family S.layout provers draws) Tape) (provider : T.Provider) (mode : S.Mode) {round total : ℚ≥0}
  {variants : List Token → List (List Token)} {n : ℕ}

/-- The kernel's price of one file of each kind, work credited: the dearer of the two attempts. There is no safeguard. -/
def Programs.price (S : Programs) : FileKind → ℚ≥0 :=
  let most (batch : Bool) (ms : Bool → List Move) := max (S.credited batch (ms false)).sum (S.credited batch (ms true)).sum
  fun | .offline => most false (S.offline · |>.moves) | .link => most false (S.link · |>.moves) | .online => most true S.online
      | .sample => errSample S.rows S.code | _ => 0

theorem le_most (f : Bool → ℚ≥0) (b) : up (f b) ≤ up (max (f false) (f true)) := by
  cases b
  exacts [up_mono (le_max_left _ _), up_mono (le_max_right _ _)]

def System.spell (mode : S.Mode) (prompt : List Token) : List Token := (S.describe mode).length :: ((S.describe mode).map (·.toNat) ++ prompt)

/-! ## No credit for work -/

def Programs.bare (S : Programs) (batch : Bool) (ms : List Move) : List ℚ≥0 := (S.tossesOf batch ms).map (·.2)
/-- The kernel's count with no work credited and no link. -/
def Programs.withinBare (S : Programs) (round total : ℚ≥0) : Bool := let sample := errSample S.rows S.code
  ∀ a b c : Bool, (∀ e ∈ sample :: S.bare false (S.offline a).moves ++ S.bare false (S.link b).moves ++ S.bare true (S.online c), e ≤ round) ∧
    2 * sample + ((S.bare false (S.offline a).moves).sum + (S.bare true (S.online c)).sum) ≤ total

theorem credit_idle (layout : Iop.Layout) (l : List (ℕ × ℚ≥0)) : (idle layout).credit (l.map (up ·.2)) = (l.map (·.2)).map up :=
  List.ext_getElem (by simp [Iop.Layout.credit]) fun i _ _ => by simp [Iop.Layout.credit, idle]

theorem System.bare_once (linking options) :
    (idleScheme S.schemeLayout).credit S.errors.model linking options = (S.bare false (S.tie linking (Iop.isSecond options)).moves).map up := credit_idle ..
end KL
