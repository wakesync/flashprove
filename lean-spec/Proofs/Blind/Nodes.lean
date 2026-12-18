-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Hands
import Proofs.Blind.Links

set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Blind
open KL FlashProve FlashProve.Compiler VerifiableInference
attribute [local irreducible] FlashProve.Compiler.withSalts

theorem joinLater_congr {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {Tape : T.Mode → Type}
    (B : Honest protocol Secrets Tape Report) {L L' : LinkStrategies protocol Secrets Tape} {P Q P' Q'} (a : L = L') (b : akinLater L P Q = akinLater L' P' Q') :
    joinLater B L P Q = joinLater B L' P' Q' := by
  subst a
  obtain ⟨-, -, -, u, v⟩ := LinkStrategies.mk.inj b
  rw [eq_of_heq u, eq_of_heq v]

set_option maxHeartbeats 3200000 in
theorem troupe_joined {p} [Big p] {I : Type} (C₀ : Troupe p I) (W tables verdict) {L K trees budget} {w b n asks wide serves start e : ℕ} {g ε}
    (first : C₀.Mode) (blank₀ blank : C₀.Secrets) (V : C₀.Secrets → Prop) (admits : C₀.Mode → List ClientRequest → Prop) :
    let C : Troupe p I := { C₀ with W, tables, verdict }
    C₀.Steady w b n g ε → (C₀.atLink L K).Steady w b n g ε → C.Steady w b n g ε → (C.atLink L K).Steady w b n g ε → L.passes C₀.S.toPair C₀.H →
    (∀ m, C₀.Met blank₀ m []) → (∀ x m l, V x ∧ admits m l ∨ x = blank ∧ l = [] → C.Met x m l) → w + n + 2 ≤ trees → C₀.S.Mode →
    (∀ i, 37 * (C₀.room i).slots + effort ((C₀.room i).online false) + effort ((C₀.room i).online true) + C₀.S.index.counts.sum + 9 ≤ e) → start + e ≤ asks →
    C₀.S.toPair.sizes.start ≤ start ∧ (Spun.atLink C₀.S).toPair.sizes.start ≤ start → C₀.H.opens ≤ wide ∧ wide * serves ≤ C₀.H.opens * C₀.H.serves →
    LinkBudget.links budget * L.opens ≤ C₀.H.spare →
    Nonempty ((joined (C₀.node L first blank₀ trees budget) (fun x => { handOf (C.node L first blank trees budget) x with }) V admits).Good
      ⟨wide, serves, C₀.H.spare, ε, g⟩ ⟨2 * w + 1, 4 * w + 2, w, n, start, b⟩ L.opens asks) := by
  intro C r₀ r₀' r r' links idle met room one few most le more spare
  obtain ⟨g₀⟩ := r₀.nodeGood (first := first) (blank := blank₀) (V := fun _ => False) (admits := admits) r₀' links
    (by rintro y m l (⟨⟨⟩, -⟩ | ⟨rfl, rfl⟩); exact idle m) room one few most le more spare
  obtain ⟨g₁⟩ := r.nodeGood (C := C) (first := first) (blank := blank) (V := V) (admits := admits) r' links met room one few most le more spare
  refine joined_good (B := C₀.node L first blank₀ trees budget) (blank := blank) g₀ (by exact g₁) ?_
  have k := troupe_linked C₀ W tables verdict first blank₀ blank (fun _ => True) V r₀ r₀' r r' links idle met room le
  rw [← joinLater_congr (C₀.dressed first blank₀ (fun _ => True) trees) (L := C₀.later L first blank₀ (fun _ => True) trees) (L' := C₀.later' L first blank₀ (fun _ => True) trees)
    (P := (C.later L first blank V trees).provers) (Q := (C.later L first blank V trees).strategy)
    (P' := (C.later' L first blank V trees).provers) (Q' := (C.later' L first blank V trees).strategy)
    (C₀.later_eq L first blank₀ (fun _ => True) trees) (C.later_eq L first blank V trees)] at k
  obtain ⟨k, -, -, l⟩ := k
  have ease : HidingBounds.Eases ⟨C₀.H.opens, C₀.H.serves, C₀.H.spare, ε, g⟩ ⟨wide, serves, C₀.H.spare, ε, g⟩ := ⟨more.1, more.2, le_rfl, le_rfl, le_rfl⟩
  exact ⟨k.eased ease, ⟨(l budget.links).1.some.eased ease⟩⟩
end Proofs.Blind
