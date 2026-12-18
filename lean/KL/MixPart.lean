-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixPart.lean: a further kind of mixer or second half, and what it owes. -/
import KL.Bf16FillAttend
import KL.Bf16FillExperts
import KL.MixSites
import KL.Bf16Once
import KL.ModelBlankOk
namespace KL.Bf16.Mix
open Finset Spec Ends Nemotron Dy
open Ints (Here)

/-- It reads the stream x of a layer with its norm, and adds an update to the sum that is stored next. -/
structure Part where
  /-- From the rows of the request, at a position and channel. -/
  update : Layer → (ℕ → ℕ → ℚ) → ℕ → ℕ → ℚ
  shapes : List (String × List Ix)
  /-- Least, most and unit of a weight's numbers. -/
  range : String → ℤ × ℤ × ℕ := fun _ => (1 - 2 ^ 128, 2 ^ 128 - 1, 133)
  once : ℕ → Rules := fun _ => {}
  onceKeys : List String := []
  /-- The matrices that add to the stream. -/
  adding : List (String × List Ix)
  /-- What the format gives. -/
  Fit : Layer → Prop := fun _ => True
  (data long : Batch → Data := fun _ => [])
  updateEx : Batch → ℕ → Dy → Dy
  (rules more : Batch → ℕ → Dy → Both)
  (tabs : List Tab) (plates : List Plate) (tags : Tags) (longKeys : List String)
  blank : ℕ → Blank
  naming : Batch → Naming
namespace Part
variable (P : Part) (Z : Frame) (B : Batch) (norm given : String) (grid : ℕ)
def sets (i : ℕ) : List Among := P.shapes.map fun q => let r := P.range q.1; ⟨i, q.1, q.2, r.1, r.2.1, r.2.2⟩
/-- The worlds have its data and the numbers w, and the norm's rules hold. -/
structure Ground [Reach] (S : Starts) (W L : World) (i : ℕ) (w : Layer) (x : Dy) : Prop extends Set Z B S W L i w where
  (own : Based (P.data B) W) (longs : Beside (P.long B) W L) (fit : P.Fit w)
  mine : ∀ q ∈ P.shapes, ∀ e, Ok e → (Bf16.weights i q.1 q.2).val L e = w q.1 (vals e q.2)
  normed : (normRules Z B i norm given x).Hold L
/-- **For soundness.** A request begins at row o. -/
structure Forced : Prop where
  fits : ∀ T i (w : Layer), (∀ q ∈ P.sets i, q.Holds T) → (P.once i).Passes [] T → (∀ q ∈ P.shapes, ∀ e, Ok e → w q.1 (vals e q.2) = numbers T i q.1 (vals e q.2)) → P.Fit w
  tabs : ∀ D F, ∀ t ∈ P.tabs, t.One D F
  plates : ∀ t ∈ P.plates, t.Wide
  forces : ∀ [Reach] S W L i w x a s o τ (X : ℕ → ℕ → ℚ), P.Ground Z B norm given S W L i w x → (P.rules B i x).Hold L → B.start S a s (o + τ) = o →
    (∀ r ≤ τ, ∀ e, Here B a s (o + r) e → x.val L e = X r (e Z.d)) → ∀ e, Here B a s (o + τ) e → (P.updateEx B i x).val L e = P.update w X τ (e Z.d)
/-- **For completeness.** X has the stream by card, slot, row and channel. -/
structure Total : Prop where
  small : ∀ q ∈ P.shapes, q.1 ∉ ["turn_q", "turn_k"] ∧ -2 ^ 128 ≤ (P.range q.1).1 ∧ (P.range q.1).2.1 ≤ 2 ^ 128
  fill : ∀ [Reach] S w i (X : ℕ → ℕ → ℕ → ℕ → ℚ), Plain Z w → P.Fit w → (∀ a s t d, Short (X a s t d)) → FillAt i P.tags fun L => ∀ W x, x.point = 133 → P.Ground Z B norm given S W L i w x →
    (∀ a s t e, Here B a s t e → x.val L e = X a s t (e Z.d)) → (P.rules B i x).Hold L ∧ (P.more B i x).Hold L
  size : ∀ w X t d, Plain Z w → P.Fit w → |P.update w X t d| ≤ 2 ^ 272
  point : ∀ i x, x.point = 133 → (P.updateEx B i x).point ≤ grid
  keys : ∀ q ∈ P.long B, q.1.key ∈ P.longKeys
  blank : ∀ W i, Lies (P.blank i) W → (∀ q ∈ P.sets i, q.Holds W.weights) ∧ Fills (KeyedAt i P.onceKeys) fun V => V.weights = W.weights → (P.once i).Hold V
end Part
end KL.Bf16.Mix
