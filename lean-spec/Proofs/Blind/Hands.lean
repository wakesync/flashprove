-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Join

/-! Nodes whose blank is that of a node with other tables. -/

set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
set_option linter.auxLemma false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Blind
open KL HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Star VerifiableInference Counted
attribute [local irreducible] FlashProve.Compiler.withSalts

/-- What a node does at one secret. -/
structure Hand (B : Node ℕ) where
  committers : ∀ m, B.T.Randomness → (B.protocol m).Committers
  strategy : ∀ m, B.T.Randomness → B.Tape m → List (List Token × List Token) → (B.protocol m).Prover
  relation : B.T.Mode → List Token → List Token → Prop
  reports : B.T.Mode → List ClientRequest → (ℕ → ℕ) → List ℕ
  linkers : ∀ m, B.T.Randomness → ℕ → B.later.Fresh → LinkProver (B.protocol m).Name × LinkProver (B.protocol m).Name
  later : ∀ m, B.T.Randomness → B.later.Fresh → B.Tape m → List (List Token × List Token) → (B.protocol m).Prover
  told : VerifiableInference.Batch B.T.Mode → BatchLeak ℕ

abbrev handOf (B : Node ℕ) (x : B.Secrets) : Hand B :=
  ⟨(B.honest.committers · x), (B.honest.strategy · x), B.honest.relation x, B.honest.reports x, (B.later.provers · x), (B.later.strategy · x), B.told x⟩

/-- The node with the protocols and tapes of `B`, and other secrets. -/
abbrev handed (B : Node ℕ) {X : Type} (h : X → Hand B) (Valid : X → Prop) (blank : X) (admits : B.T.Mode → List ClientRequest → Prop) : Node ℕ :=
  { B with
    Secrets := X
    honest := ⟨⟨fun m x => (h x).committers m, fun m x => (h x).strategy m, B.honest.slot, B.honest.seededTape⟩, B.honest.sample, B.honest.first,
      fun x => (h x).relation, fun x => (h x).reports, B.honest.verdictOf, Valid, blank, B.honest.masks, B.honest.verdictMasks⟩
    later := ⟨B.later.links, B.later.Fresh, B.later.draw, fun m x => (h x).linkers m, fun m x => (h x).later m⟩
    told x := (h x).told
    admits }

/-- The node with real hands, and `B` at its blank as the blank. -/
abbrev joined (B : Node ℕ) (h : B.Secrets → Hand B) (V : B.Secrets → Prop) (admits : B.T.Mode → List ClientRequest → Prop) : Node ℕ :=
  { B with
    Secrets := Option B.Secrets
    honest := join B.honest (handed B h V B.honest.blank admits).honest
    later := joinLater B.honest B.later (fun m x => (h x).linkers m) fun m x => (h x).later m
    told x := x.elim (B.told B.honest.blank) fun x => (h x).told
    admits }

set_option maxHeartbeats 1000000 in
theorem joined_good {B : Node ℕ} {h : B.Secrets → Hand B} {V₀ admits₀ V blank admits bounds sizes opens asks}
    (b : (B.narrow V₀ admits₀).Good bounds sizes opens asks) (a : (handed B h V blank admits).Good bounds sizes opens asks)
    (joint : ∃ k : (joined B h V admits).honest.Hides (fun x => x.elim (fun b => PMF.pure (B.told B.honest.blank b)) fun x b => PMF.pure ((h x).told b)) admits bounds,
      Nonempty ((joined B h V admits).honest.HidesLinks (joined B h V admits).later k B.budget.links opens)) :
    Nonempty ((joined B h V admits).Good bounds sizes opens asks) := by
  rw [show (fun x : Option B.Secrets => x.elim (fun b => PMF.pure (B.told B.honest.blank b)) fun x b => PMF.pure ((h x).told b)) =
    fun x b => PMF.pure ((joined B h V admits).told x b) from funext fun | none | some _ => rfl] at joint
  obtain ⟨k, ⟨l⟩⟩ := joint
  refine ⟨k, join_form (B := (B.narrow V₀ admits₀).honest) (A := (handed B h V blank admits).honest) b.form a.form, l,
    join_formLinks (B := (B.narrow V₀ admits₀).honest) (A := (handed B h V blank admits).honest) b.formLinks a.formLinks, b.room, b.plain, b.draw, ?_, ?_, ⟨b.turn.1, ?_⟩, ?_, ?_, ?_⟩
  · rintro m (_ | x)
    exacts [b.even m B.honest.blank, a.even m x]
  · rintro m (_ | x)
    exacts [b.evenLater m B.honest.blank, a.evenLater m x]
  · rintro (_ | x)
    exacts [b.turn.2 B.honest.blank, a.turn.2 x]
  · rintro (_ | x)
    exacts [b.turnLater B.honest.blank, a.turnLater x]
  · rintro m (_ | x)
    exacts [b.seats m B.honest.blank, a.seats m x]
  · rintro (_ | x)
    exacts [b.long B.honest.blank, a.long x]

end Proofs.Blind
