-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the link's weights mean. -/
import Prover.ChainLink
noncomputable section
open scoped Classical
namespace Readable.Chain
open Finset Direct
open Model hiding heads
open Bfloat (heads source coordinates)
local notation "𝔽" => Direct.F
variable [Setting] [M : Far]
theorem pairsIn_congr {rs θ θ'} (h : ∀ q ∈ rs, q.bits θ = q.bits θ') : pairsIn rs θ = pairsIn rs θ' := by rw [pairsIn, List.map_congr_left h, pairsIn]
/-- A table on these axes, with so many planes. -/
def Laid (t : Grid.V) (A : Axes) (width : ℕ) : Prop := (Grid.axes.V t).Perm A ∧ (∀ m ∈ t.masks, m = []) ∧ t.table.width = width
structure Region.V.Fine (r : Region.V) : Prop where
  (q : Laid r.q (tokens ++ heads ++ coordinates) code.width) (k : Laid r.k (tokens ++ source :: coordinates) code.width)
  (rows : Laid r.rows (tokens ++ heads) (if isTotal then 258 else 128)) (picked : r.picked.Good ∧ r.picked.axes ⊆ card :: source :: heads)
  (far : r.far.Good ∧ r.far.axes ⊆ [card])
  live : r.live.axes ⊆ card :: heads ∧ ∀ θ, Has r.live θ (sumOn [source] (r.picked.val θ))
/-- The term on e. -/
def OnEnds.V.term (e : OnEnds.V) (T : Tiling) (P : Pairs) : 𝔽 := ∑ place ∈ range page, e.onPlace place * e.byPlace T P place
/-- eq on rank and mantissa. -/
def eqCode (eq : List ArrV) (a d h l : ℕ) : 𝔽 :=
  if isTotal then eq[0]! [a] * eq[1]! [d] * eq[2]! [h] * eq[3]! [l] else eq[0]! [a] * eq[1]! [h] * eq[2]! [l]
def topsOf (r : ℕ → 𝔽) : List 𝔽 := if !isTotal then [numberOn r 0 7 - numberOn r 7 7] else (List.range' 2 63).map fun l =>
  numberOn r (4 * l - 11) ((if l < 64 then 4 * l - 7 else 258) - (4 * l - 11)) * (2 ^ (11 - 4 * l) : ℕ)
namespace OnPairs.V
variable (w : OnPairs.V) (B : Bits) (layer : ℕ)
local notation "len" => stripLength
def base (head row : ℕ) : 𝔽 := (w.onTops.zipWith (· [row % len] * ·) (topsOf (B.rows head row))).sum + w.onRow [row % len]
def allPairs (f : Pair → 𝔽) : 𝔽 := ∑ head ∈ range M.frame.heads, ∑ row ∈ range (volume tokens), ∑ key ∈ range (volume tokens),
  w.onHead layer head * w.onStrip [row / len] * w.keyWeight key * f ⟨layer, head, row, key⟩
def scores : 𝔽 := w.allPairs layer fun x => B.sees x (cardOf x.key) * B.score x (w.onRank (x.row % len))
def others : 𝔽 := w.allPairs layer (fun x => B.gate x * w.base B x.head x.row) +
  ∑ head ∈ range M.frame.heads, w.onLater [] * B.live 0 head * w.onHead layer head
/-- **A layer's term.** -/
def term : 𝔽 := w.scores B layer + w.others B layer
end OnPairs.V
twin toSquares onPairs link reading Tensor.only byPosition states stepped readStates productsAt tableAt rankAt looked
twin Region.tops seen overRows overKeys Region.join joinFew joinLayers
omit M in
/-- Floor.move, with the point. -/
def Moves [Walk] (I : Order) : Prop := ∀ {w K} {r : Rider} {ss : List Summand.V} {y : ℕ → Operands}, (∀ s ∈ ss, s.veilsAll = false) →
  I K w (fun θ => r θ + totals ss y θ) → go (fromP (V.operands y)) w fun _ w₁ => go (fromO (move.V ss none false 1)) w₁ fun x w' =>
    Sumcheck.Moved ss x.point x.left ∧ I K w' fun θ => r θ + rests ss x.left y θ
end Readable.Chain
