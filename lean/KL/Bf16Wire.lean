-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Wire.lean: what the exact function's program owes. -/
import KL.Bf16PackedTotal
namespace KL.Bf16.Whole
open Spec Ends
variable {X : Whole}
theorem late_tabs : ∀ t ∈ X.late.tabs, ∀ D, t.One D X.Format := fun t m _ => tabs_one t m
theorem late_plates (D) : ∀ t ∈ X.late.plates, t.WideOn D X.late.longData := fun t m => (plates_wide t m).on
/-- **What it owes for soundness**, on any data that give its own. -/
theorem late_forced (ok : X.ok) (flat : X.B.packed = false) : let b := X.late; let Z := X.ends.toTerms
    ((∀ W n prompt reply, n < X.B.cards * X.B.slots → (request prompt reply).Valid Z → Spec.Owns Z W ((request prompt reply).own Z n) → Based b.data W → b.Format W.weights → b.rules.Hold W → b.exact.Met b.longData W → b.claim W.weights prompt reply) ∧
    ∀ W W' n prompt reply verdict, n < X.B.cards * X.B.slots → verdict < 2 ^ X.ends.flags → (request prompt reply).Valid Z → Spec.Owns Z W ((request prompt reply).own Z n) → Spec.Owns Z W' (unveilOwn n verdict) →
      (∀ n, n.kind ≠ .own → W' n = W n) → Based b.data W → Based b.data W' → b.Format W.weights → b.rules.Hold W → b.rules.Hold W' → b.exact.Met b.longData W → b.IsRight W.weights W.guard prompt reply verdict) ∧
    (∀ D, (∀ W, Based D W → Based b.data W) → ∀ t ∈ b.plates, t.WideOn D b.longData) ∧ b.bounds = [] :=
  have f := forced_of ok flat
  ⟨⟨fun W n x y a b c d e g k => f.1 W n x y a b c d e g (met ok k), fun W W' n x y v a b c d e g i j k l m o => f.2 W W' n x y v a b c d e g i j k l m (met ok o)⟩, fun _ _ t m => (plates_wide t m).on, rfl⟩
/-- **The same under any layout.** -/
theorem late_packs (ok : X.ok) (p : X.B.packed) : let b := X.late; let Z := X.ends.toTerms
    (∀ P W n prompt reply, X.B.admits P → n < X.B.cards * X.B.slots * X.B.spans → (request prompt reply).Valid Z → Spec.Owns Z W ((request prompt reply).ownAt Z X.B.spans n) → Based (b.data ++ X.B.layout P) W → b.Format W.weights → b.rules.Hold W →
      b.exact.Met b.longData W → b.claim W.weights prompt reply) ∧
    ∀ P W W' n prompt reply verdict, X.B.admits P → n < X.B.cards * X.B.slots * X.B.spans → verdict < 2 ^ X.ends.flags → (request prompt reply).Valid Z → Spec.Owns Z W ((request prompt reply).ownAt Z X.B.spans n) → Spec.Owns Z W' (unveilOwn n verdict) →
      (∀ n, n.kind ≠ .own → W' n = W n) → Based (b.data ++ X.B.layout P) W → Based (b.data ++ X.B.layout P) W' → b.Format W.weights → b.rules.Hold W → b.rules.Hold W' → b.exact.Met b.longData W → b.IsRight W.weights W.guard prompt reply verdict :=
  have f := packs_of ok p
  ⟨fun P W n x y u a b c d e g k => f.1 P W n x y u a b c d e g (met ok k), fun P W W' n x y v u a b c d e g i j k l m o => f.2 P W W' n x y v u a b c d e g i j k l m (met ok o)⟩
end KL.Bf16.Whole
