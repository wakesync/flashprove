-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardOf.lean: troupes by name on the first stack of one of them, and on the second stack of their safeguard's keeper. After KL/KeysLend. -/
import KL.YardFleet
import KL.KeysLinkLend
set_option autoImplicit false
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 KL.Final
variable {I : Type} (C : Troupe p128 I) (L : PairLinks) {Safe : Type} (kept : Safe → C.S.Bare) (blank : Safe)
def Troupe.wardStack : Stack p128 := ⟨Safe, (C.S.at []).safe, C.S.plansOf C.H true, C.W.safe [], fun s => (C.W.load [] (C.W.model.blank, kept s)).2, blank, true⟩
def Troupe.wardLink : (C.wardStack kept blank).Link := ⟨((Spun.atLink C.S).at []).safe.toPrograms, (Spun.atLink C.S).plansOf (C.S.after C.H L) true, (C.W.atLink C.S).safe []⟩
def Camp.of {Site Guard : Type} {I : Site → Type} (C : ∀ i, Troupe p128 (I i)) (L : Site → PairLinks) (ward : Site → Guard) (first : Site) (keeper : Guard → Site) {Root : Type} (root : ∀ i, Root → (C i).S.model.Weights) (blank : Root)
    {Safe : Guard → Type} (safe : ∀ i, Safe (ward i) → (C i).S.Bare) (kept : ∀ g, Safe g → (C (keeper g)).S.Bare) (blanks : ∀ g, Safe g) (budget : Site → LinkBudget) (firsts links : Option Guard → ℕ) (masters copies size : ℕ) : Camp p128 :=
  { Site, Guard, I, C, ward, budget, firsts, links, masters, copies, size, trees := 2 ^ 26
    model := (C first).modelStack (root first) blank, guard g := (C (keeper g)).wardStack (kept g) (blanks g)
    link := (C first).modelLink (L first) (root first) blank, relink g := (C (keeper g)).wardLink (L (keeper g)) (kept g) (blanks g)
    mix i x := (root i x.1, safe i x.2)
    join i d := let M := (C first).S.model; let G := (C (keeper (ward i))).S.safe; (Tied.retape [M.tail - 1, M.rows - 1] d.1, Tied.retape [G.tail - 1, G.rows - 1] d.2) }
end KL
