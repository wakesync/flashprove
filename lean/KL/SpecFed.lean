-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecFed.lean: what a body owes if it takes only some rows as embedded. -/
import KL.SpecTotal
namespace KL.Spec
open Finset
/-- **Forced**, for embedded rows of this kind. -/
structure Body.ForcedOn (M : Body) (B : Batch) (Fed : Tensors → (ℕ → ℤ) → Prop) : Prop where
  format : ∀ W, Based M.onceData W → M.once.Hold W → M.Format W.weights
  one : ∀ t ∈ M.tabs B, t.One (M.data B) M.Format
  forces : ∀ W (u : ℕ → ℕ → ℤ) e n, (∀ t, Fed W.weights (u t)) → Ok e → Based (M.data B) W → M.Format W.weights → (M.rules B).Hold W → n ≤ 32 * B.spans →
    (∀ t < n, ∀ c ≤ M.channel.top, W embedded [e B.card, e B.slot, t, c] = u t c ∧ |u t c| ≤ (M.most : ℤ)) →
    let t := (radix [B.span, pos]).val e; t < n → (∀ c ≤ M.inputs.top, W M.outName [e B.card, e B.slot, t, c] = M.out W.weights u t c ∧ |M.out W.weights u t c| ≤ 2 ^ 15 + 7) ∧
      ∀ c ≤ M.channel.top, ∀ i < M.probes, W (M.probedName i) [e B.card, e B.slot, t, c] = M.probed W.weights u i t c ∧ |M.probed W.weights u i t c| ≤ 2 ^ 15 + 7 ∧
        (M.cappedEx B i).val W e = M.capped W.weights u i t ∧ 0 ≤ M.capped W.weights u i t ∧ M.capped W.weights u i t < 2 ^ 7
/-- **Total**, for the same. -/
structure Body.TotalOn (M : Body) (H : Body.Honest) (B : Batch) (Fed : Tensors → (ℕ → ℤ) → Prop) : Prop where
  format : ∀ w, H.Valid w → M.Format w
  once : ∀ w, H.Valid w → Fills (Keyed H.onceKeys) fun W => Based M.onceData W → W.weights = w → M.once.Hold W
  batch : ∀ w (u : ℕ → ℕ → ℕ → ℕ → ℤ), (∀ a s t, Fed w (u a s t)) → H.Valid w → (∀ a s t c, |u a s t c| ≤ (M.most : ℤ)) → Fills (Keyed H.keys) fun W => Based (M.data B) W → W.weights = w →
    (∀ a < B.cards, ∀ s < B.slots, ∀ t < 32 * B.spans, ∀ c ≤ M.channel.top, W embedded [a, s, t, c] = u a s t c) → (M.rules B).Hold W ∧ (H.promised B).Hold W
  short : ∀ w u t, (∀ t, Fed w (u t)) → H.Valid w → (∀ t c, |u t c| ≤ (M.most : ℤ)) → t < 32 * B.spans → ∑ c ∈ range (M.inputs.top + 1), M.out w u t c ^ 2 ≤ (H.length : ℤ) ^ 2
theorem Body.Forced.on {M : Body} {B} (h : M.Forced B) (Fed) : M.ForcedOn B Fed := ⟨h.format, h.one, fun W u e n _ => h.forces W u e n⟩
theorem Body.Total.on {M : Body} {H B} (h : M.Total H B) (Fed) : M.TotalOn H B Fed := ⟨h.format, h.once, fun w u _ => h.batch w u, fun w u t _ => h.short w u t⟩
end KL.Spec
