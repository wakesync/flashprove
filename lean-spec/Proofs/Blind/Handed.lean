-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Life
import Proofs.Blind.Nodes

set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
set_option linter.ambiguousOpen false
set_option linter.auxLemma false
set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Blind
open KL FlashProve FlashProve.Compiler VerifiableInference
attribute [local irreducible] FlashProve.Compiler.withSalts

abbrev PartsAt (B : Star.Node ℕ) := Star.Parts B.T.Mode B.Secrets B.T.Randomness ℕ

/-- The parts are those of `B` with other hands, of which `Q` holds. -/
def Handed (B : Star.Node ℕ) (P : PartsAt B) (Q : (B.Secrets → Hand B) → Prop) : Prop := ∃ h V b, P = (handed B h V b fun _ _ => True).parts ∧ Q h

variable {p : ℕ} [Big p] {I : Type} (C : Troupe p I) (f : C.Filling) (L : PairLinks) (first : C.Mode) (blank₀ blank : C.Secrets) (trees : ℕ) (budget : LinkBudget)

theorem troupe_handed {Q : ((C.node L first blank₀ trees budget).Secrets → Hand (C.node L first blank₀ trees budget)) → Prop}
    (q : Q fun x => { handOf ((C.refilled f).node L first blank trees budget) x with }) :
    Handed (C.node L first blank₀ trees budget) ((C.refilled f).node L first blank trees budget).parts Q :=
  ⟨fun x => { handOf ((C.refilled f).node L first blank trees budget) x with }, fun _ => True, blank, rfl, q⟩

/-- What a court asks of a node with other hands. -/
def Sits (B : Star.Node ℕ) (P : PartsAt B) (y : B.Secrets) (fits : B.T.Mode → List ClientRequest → Prop) : Prop := Handed B P fun h =>
  ∃ a b o, Nonempty ((joined B h (· = y) fits).Good ⟨a, B.budget.batches, b, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ o (2 ^ 54))

variable {C f L first blank₀ blank trees budget}

theorem troupe_sits {K} {y : C.Secrets} {fits : C.Mode → List ClientRequest → Prop} (r₀ : (C.Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧ (C.atLink L K).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180)) ∧
      L.passes C.S.toPair C.H ∧ C.S.toPair.sizes.start ≤ 2 ^ 48 ∧ (Spun.atLink C.S).toPair.sizes.start ≤ 2 ^ 48)
    (r : (C.refilled f).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧ ((C.refilled f).atLink L K).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180))
    (idle₀ : ∀ m, C.Met blank₀ m []) (idle : ∀ m, (C.refilled f).Met blank m []) (met : ∀ m l, fits m l → (C.refilled f).Met y m l) (big : 2 ^ 24 + 2 ^ 24 + 2 ≤ trees)
    (facts : Nonempty C.S.Mode ∧ (budget.batches ≤ C.H.serves ∧ budget.links * L.opens ≤ C.H.spare) ∧
      ∀ i, 37 * (C.room i).slots + effort ((C.room i).online false) + effort ((C.room i).online true) + C.S.index.counts.sum + 9 ≤ 2 ^ 53) :
    Sits (C.node L first blank₀ trees budget) ((C.refilled f).node L first blank trees budget).parts y fits :=
  troupe_handed C f L first blank₀ blank trees budget ⟨C.H.opens, C.H.spare, L.opens,
    troupe_joined C f.W f.tables f.verdict (trees := trees) (budget := budget) (serves := budget.batches) (e := 2 ^ 53) first blank₀ blank (· = y) fits r₀.1.1 r₀.1.2 r.1 r.2 r₀.2.1 idle₀
      (by rintro x m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [met m l a, idle m]) big facts.1.some facts.2.2 (show 2 ^ 48 + 2 ^ 53 ≤ 2 ^ 54 by norm_num) r₀.2.2
      ⟨le_rfl, Nat.mul_le_mul_left _ facts.2.1.1⟩ facts.2.1.2⟩
end Proofs.Blind
