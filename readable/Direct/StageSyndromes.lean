-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 6 of a stage: the check of the syndromes, in S. -/
import Direct.StageHalfSpec
import Direct.StageReduce
import Direct.StageLaid
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Stand
variable [Setting] {γ : Ghost} {w : All} {r : F} {x : Stage.V} {f : Folded.V} {y : OneRow.V} {out : Outcome.V}
local notation "c" => cardCount
theorem Ghost.Step.recast {γ' w' a b a' b' P P'} (h : γ.Step w a γ' w' b P) (e : a' = a) (e' : b' = b) (p : P → P') : γ.Step w a' γ' w' b' P' :=
  e ▸ e' ▸ ⟨h.1, h.2, fun k => (h.3 k).imp_right p⟩
theorem onWords_sum {a b : ArrV} {n} (h : a.shape = [n]) (g : ℕ → F) : ∑ j ∈ range (n * 32), onWords.V a b [j] * g j =
    ∑ lane ∈ range 32, ∑ row ∈ range n, b [lane] * (a [row] * g (32 * row + lane)) := by
  rw [mul_comm, sum_blocks, sum_comm]
  refine sum_congr rfl fun lane u => sum_congr rfl fun row v => ?_
  simp only [onWords.V, Arr.size.V, h, List.prod_cons, List.prod_nil, mul_one, onFirst_cons, onNone_nil, mul_assoc,
    sum_split (Run.below (mem_range.1 v) (mem_range.1 u)) fun i j => a [i] * b [j], Run.split_at (mem_range.1 u)]
  ring
theorem wp_checkSyndromes (fine : γ.Fine w) (h : Within x γ w) (closed : w.1.onU = none) (sides : f.sides = x.sides) (rows : f.lambda.shape = [x.rows])
    (cards : f.onCard.shape = [x.layout.half]) (total : ∑ i ∈ range x.layout.half, f.onCard [i] = 1 ∧ ∑ i ∈ range 32, f.onLane [i] = 1)
    (masked : y.Masked w.2.s) (u : Row F) : wp (Stage.checkSyndromes.V x f y out) w fun q w' =>
      let C := x.checks γ w; let v := C.of x.layout u (∑ i ∈ range x.rows, f.lambda [i])
      ∃ γ', γ.Step w r γ' w' (r + q.worth x.layout C u) ((C.Under C.committed fun o => v o =
          x.layout.fold (f.lambda [·]) (f.onCard [·]) (f.onLane [·]) (x.sums γ) o) ∧ ∀ j < y.weights.shape.head!, y.take x.A j v = y.claimed out γ.μ j) ∧
        q.A = x.A ∧ w'.1.onU = none ∧ ∀ id z, w'.1.Has id z → id = x.Y.id ∧ x.plain = none ∨ w.1.Has id z := by
  obtain ⟨laid, ok, all, one⟩ := h.laid
  obtain ⟨-, room, le⟩ := wellLaid_ok laid ok.sides
  obtain ⟨-, listed, fits, -⟩ := h.matrix
  let Z : Wide F := fun card row lane => x.plain.elim (x.layout.spelled x.Y.slab x.A.width γ.θ card row lane)
    fun words _ q => γ.μ words.key [card, q, 32 * row + lane]
  refine wp_bind (wp_fromP (wp_mono (wp_weighSyndromes (L := x.layout) (C := x.checks γ w) fits (sides ▸ ok.sides) (sides ▸ le)
    (x.A.listed_sizes listed).2.2.2.2.1.le fine.low.o.state.1 (lin_picks masked.1) (lin_picks masked.2.1) rows cards total ⟨rfl, rfl⟩ γ.μ
    (w.2.o.worth γ.μ + γ.rider w r) u Z) ?_))
  rintro ⟨ζ, a, q⟩ s ⟨same, -, -, size, shape, ⟨_, g⟩, back⟩
  simp only [sides] at back size
  generalize hT : ∑ t ∈ range x.sides, a t * _ = T at back
  have first := fine.stepP (r := r) (a := 0) (b := q.worth x.layout (x.checks γ w) u - T) g (g.toKeeps _) (fun _ _ => rfl) fun e =>
    (back (by linear_combination e)).imp_left fun e => by linear_combination e
  have Y := h.Y.2.2.2.2.2
  refine wp_elim (fun plain => ?_) fun words plain => ?_ <;> simp only [Z, plain, Option.elim] at hT Y one
  · refine wp_then (wp_rowValues first.fine) fun z w₂ ⟨γ₂, step, id, _, means, on, has, _⟩ => wp_bind (wp_fromP (wp_mono (wp_minusSpelled (L := x.layout)
      (step 0).fine.low.o.state.1 rows cards (id ▸ Lin.id) sides room.ge (Nat.mul_pos ok.rows (Nat.succ_pos _))) fun _ _ ⟨δ, g, e⟩ => wp_pure
        ⟨γ₂, ((first.trans (step _)).trans (((step 0).fine.gains g _).recast ?_ rfl fun a => a)).recast (add_zero r).symm rfl (·.1.1), same,
          on.trans closed, fun i z m => (has i z m).imp_left (⟨·, plain⟩)⟩))
    rw [e _ γ.θ (ζ [·]) (by rw [all, ← means, SecretV.at, id]; simp), sides, hT]; ring
  · have one := one.2 rfl
    have half : x.layout.half = c := by rw [← all, Layout.cards, show x.layout.sides = 1 from one, one_mul]
    refine wp_then (first.fine.spec (spec_claimWords (by simp) (by simpa [half] using cards) rfl) (r + q.worth x.layout (x.checks γ w) u)) ?_
    rintro _ _ ⟨_, _, _, rfl, -, second⟩
    refine wp_then (second.fine.spec spec_closeWords (r + q.worth x.layout (x.checks γ w) u)) ?_
    rintro _ _ ⟨_, _, _, rfl, -, third⟩
    refine wp_pure ⟨_, ((first.trans (second.recast ?_ rfl fun a => a)).trans third).recast (add_zero r).symm (add_zero _).symm (·.1.1), same, closed,
      fun _ _ => .inr⟩
    simp only [← hT, one, sum_range_one, Y.2.1, mul_assoc, ← mul_sum, onWords_sum (a := ⟨[x.rows], _⟩) rfl, Layout.fold, Layout.onRows, half]
    simp [mul_sum, CoinV.entry, mul_assoc, mul_left_comm, sum_comm (s := range x.Y.A), sub_eq_add_neg, add_assoc, Stage.V.layout, layoutOf]
end Readable.Direct
