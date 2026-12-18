-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Telling, with the own arrays of a batch. -/
import Chain.Told
import Direct.Batch
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Chain
open Direct Model Finset
variable [Setting] [Unclassed] [M : Far] {Q : Seating.V} {y : Output.V} {x : Told.V} {θ : Tabs Direct.F} {a o : Arrays} {all : List Holder}
  (z : Sizes) (seat : Q.names = [Model.card] ∧ Q.apart = [] ∧ Q.parts = parts) (asks : M.terms.question ≠ 0)
include z seat asks
theorem tellers : Tellers Q (named Q) := ⟨z, seat, by
  simp [clientNames, clientParts, named, ownArrays.V, KL.Ends.Terms.keys, Outline.terms, asks, List.lookup]⟩
variable (rows : Q.rows = axis "part" parts :: position)
include rows
/-- Only entries of the arrays count. -/
theorem Said.boxed (h : Said y θ o) (G : Sayable y) (e : ∀ k, 0 < (named Q k).number → ∀ l, InBox l (named Q k).shape → a k l = o k l) :
    Said y θ a := fun p m η r => by
  have own : (∀ k ∈ ["number", "reveal"], 0 < (named Q k).number ∧ (named Q k).shape = [clients]) ∧ ∀ q ∈ ("verdict", 0) :: clientParts,
      0 < (named Q q.1).number ∧ (named Q q.1).shape = [parts * positions, Readable.volume embeddingLines].take q.2 := by
    simp [clientParts, named, ownArrays.V, KL.Ends.Terms.keys, Outline.terms, asks, List.lookup, rows, (tellers z seat asks).requests, axis, positions]
  have m' := List.mem_map_of_mem (f := fun p => (p.1, p.2.1)) m
  obtain ⟨u, v⟩ := own.1 y.holder (by obtain k | k := G.1 <;> simp [k.1])
  obtain ⟨u', v'⟩ := own.2 _ (G.1.elim (fun k => List.mem_singleton.1 (k.2.2 ▸ m') ▸ .head _) fun k => .tail _ (k.2.1 _ m'))
  have hold r (b : r ∈ range clients) : a y.holder [r] = o y.holder [r] := e _ u _ (v ▸ .cons (mem_range.1 b) .nil)
  have held c s f g (k : ∀ i < parts, f i = g i) : heldAt (a y.holder) c s f = heldAt (o y.holder) c s g :=
    sum_congr rfl fun r b => sum_congr rfl fun i d => by rw [hold r b, k i (mem_range.1 d)]
  rw [← h p m η r]; unfold lack; split
  · simp only [held _ _ _ _ fun _ _ => rfl, sum_congr rfl hold, e _ u' [] (by simp [v', InBox, *])]
  refine held _ _ _ _ fun i lt => congrArg _ (e _ u' _ (v' ▸ List.forall₂_take _ (.cons ?_ (.cons (index_lt r ?_) .nil))))
  · obtain ⟨⟨n, b⟩, c, d⟩ := z.piece; have s : steps = n := by rw [steps, b, Nat.mul_div_cancel_left _ d]
    have vol : Readable.volume [pieceSpan, Model.pos] = M.piece := by simpa [pieceSpan, Model.pos, axis] using Nat.div_mul_cancel c
    have := index_lt r (vol ▸ d); have pos : 0 < positions := volume_pos fun v k => (proper_piece z).2.2.2 v (by simp [k])
    have := Nat.mod_lt y.first (Nat.pos_of_mul_pos_left (b ▸ pos)); rw [s]; nlinarith
  · exact volume_pos fun v k => (proper_piece z).1.2.2 v (by simp [k])
/-- **Who accepts was told all.** -/
theorem Told.V.Gives.accepting {μ} {l : List Output.V} (h : x.Gives (named Q) all μ fun h => ∀ y ∈ l, Said y θ (h.arrays (named Q)))
    (G : ∀ y ∈ l, Sayable y) (done : x.masks = []) (k : Accepting all (named Q) (fun h => ∀ c ∈ x.checks, Passes (named Q "verdict") c h) a) :
    ∀ y ∈ l, Said y θ a := fun y m => let ⟨u, b, u', pass, ⟨s, t⟩, e⟩ := k
  (h u b u' s t pass (absurd done) y m).boxed z seat asks rows (G y m) e
end Readable.Chain
