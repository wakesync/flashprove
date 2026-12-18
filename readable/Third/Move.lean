-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The move over G. -/
import Prover.Third.Move
import Third.Sumcheck
import Third.MoreLists
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Thd.Sumcheck
open KL Finset Readable.Chain Chain
twinT moveG
attribute [local irreducible] prime
variable [Setting] {ss : List Summand.V} {x : Summand.V} {n least : ℕ}

def roundsOf (ss : List Summand.V) (least : ℕ) : ℕ := (ss.map Summand.rounds.V).foldl max least
/-- The summands with their axes in the rounds that bind them. -/
def placed (ss : List Summand.V) (least : ℕ) : List Summand.V := ss.map (Summand.placed.V · (roundsOf ss least))
def degreesOf (ss : List Summand.V) : Degrees := let D := (degrees.V (roundsOf ss 1) (placed ss 1) false).last; ⟨roundsOf ss 1, D, D, D⟩
theorem placed_same : let y := Summand.placed.V x n
    y.unknown = x.unknown ∧ y.lanes = x.lanes ∧ y.veilsAll = x.veilsAll ∧ Summand.masked.V y = Summand.masked.V x := by
  unfold Summand.placed.V; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
/-- A product of numbers gains an axis. -/
theorem placed_cases : let y := Summand.placed.V x n
    y.known = x.known ∧ y.dims.map (·.size) = x.dims.map (·.size) ∨ Summand.masked.V x ∧
    y.known = ([x.dims.length], fun i => if i.head! = 0 then 1 else 0) :: x.known ∧ y.dims.map (·.size) = x.dims.map (·.size) ++ [2] := by
  unfold Summand.placed.V; split_ifs with _ h
  · left; cases x.dims <;> simp
  · simp
  · right; simpa using h
  refine .inl ⟨rfl, List.ext_getElem (by simp) fun i _ _ => ?_⟩
  simp only [List.getElem_map, List.getElem_mapIdx]; split <;> rfl
theorem placed_size {a : ℕ} (h : a < x.dims.length) : (Summand.placed.V x n).dims[a]!.size = x.dims[a]!.size := by
  have (l : List Dim) : l[a]!.size = (l.map (·.size))[a]! := by by_cases h : a < l.length <;> simp [h]; rfl
  rw [this, this]; rcases placed_cases (x := x) (n := n) with e | e
  exacts [by rw [e.2], by rw [e.2.2, snoc_old (by simpa)]]
theorem overAll_snoc (f : Values) : ∀ ns, overAll (ns ++ [n]) f = overAll ns fun is => ∑ j ∈ range n, f (is ++ [j])
  | [] => rfl
  | _ :: ns => sum_congr rfl fun _ _ => overAll_snoc _ ns
def Axes (x : Summand.V) : Prop := ∀ q ∈ Summand.operands.V x, ∀ a ∈ q.1, a < x.dims.length
theorem Axes.unknown (h : Axes x) {i} (m : i ∈ range x.unknown.length) : ∀ a ∈ x.unknown[i]!.1, a < x.dims.length :=
  h _ (List.mem_append_right _ (by simp [mem_range.1 m]))
theorem value_placed (h : Axes x) (Y) : (Summand.placed.V x n).value Y = x.value Y := by
  rcases placed_cases (x := x) (n := n) with e | ⟨-, e⟩ <;> simp only [Summand.V.value, placed_same, e]
  refine (overAll_snoc ..).trans (overAll_length _ fun is len => ?_)
  rw [List.length_map] at len
  simp only [← len, List.map_cons, List.map_nil, snoc_new, sum_range_succ, sum_range_zero, List.prod_cons, List.head!_cons, if_true, one_ne_zero,
    if_false, zero_mul, one_mul, zero_add, add_zero]
  exact congrArg₂ _ (congrArg _ (List.map_congr_left fun q m => congrArg _ (List.map_congr_left fun a k =>
    snoc_old (len ▸ h (q.1, 1) (List.mem_append_left _ (List.mem_map_of_mem m)) a k) _)))
    (prod_congr rfl fun i m => by rw [List.map_congr_left fun a k => snoc_old (len ▸ h.unknown m a k) _])
theorem owed_placed (h : Axes x) (y : Reduced.V) (Y) : y.owed (Summand.placed.V x n) Y = y.owed x Y := by
  simp only [Reduced.V.owed, Summand.V.under, Summand.V.sizes, placed_same]
  exact sum_congr rfl fun i m => by rw [List.map_congr_left fun a k => placed_size (h.unknown m a k)]
theorem placed_at {i} (h : i < ss.length) : (placed ss least)[i]! = Summand.placed.V ss[i]! (roundsOf ss least) := by simp [placed, h]
/-- What move requires. -/
def Fits (ss : List Summand.V) : Prop := (∀ x ∈ ss, Axes x) ∧ ∀ x ∈ placed ss 1, Summand.fits.V x (degreesOf ss) true
/-- What a move at the point r leaves of these summands. -/
structure Moved (ss : List Summand.V) (r : List CoinV) (left : List Reduced.V) : Prop where
  drawn : ∀ k ∈ r, k.size = 1 ∧ k.Drawn
  left : List.Forall₂ (fun x y => let z := Summand.placed.V x r.length
    IsReduced z r y ∧ z.Within r.length ∧ Summand.rounds.V x ≤ r.length ∧
      ∃ g padded, Degrees.rounds g = r.length ∧ Summand.fits.V z g padded) ss left
/-- Y n i are the values of unknown operand i of summand n. -/
def valueAll (ss : List Summand.V) (Y : ℕ → ℕ → Values) : F := ∑ n ∈ range ss.length, ss[n]!.value (Y n)
def owedAll (ss : List Summand.V) (Y : ℕ → ℕ → Values) (left : List Reduced.V) : F := ∑ n ∈ range ss.length, left[n]!.owed ss[n]! (Y n)
variable {s : State} {G : Third.V}
theorem Ended.moved {out} (fits : Fits ss) (h : Ended (degreesOf ss) (placed ss 1) 0 out) : Moved ss out.point out.left := by
  have len : out.point.length = roundsOf ss 1 := h.point.1
  refine ⟨h.point.2, List.forall₂_iff_zip.2 (len ▸ (List.forall₂_iff_zip.1 (List.forall₂_map_left_iff.1 h.left)).imp_right fun a x y m => ?_)⟩
  have m' := (List.of_mem_zip m).1
  refine ⟨a m, fits_within (fits.2 _ (List.mem_map_of_mem m')), ?_, _, _, rfl, (fits.2 _ (List.mem_map_of_mem m'))⟩
  rw [roundsOf, List.foldl_max]; exact le_max_of_le_right (List.le_max?_getD_of_mem (List.mem_map_of_mem m'))
theorem Fits.sums (fits : Fits ss) (Y left) : owedAll (placed ss 1) Y left = owedAll ss Y left ∧ valueAll (placed ss 1) Y = valueAll ss Y := by
  have len : (placed ss 1).length = ss.length := List.length_map _
  have axis n (h : n ∈ range ss.length) := fits.1 ss[n]! (by simp [mem_range.1 h])
  constructor <;> refine sum_congr (congrArg _ len) fun n k => ?_ <;> rw [placed_at (mem_range.1 k)]
  exacts [owed_placed (axis n k) .., value_placed (axis n k) _]
/-- **The move.** -/
theorem wp_moveG (fine : s.Fine) (μ r) (Y : ℕ → ℕ → Values) : wp (moveG.V ss) (G, s) fun out p => (∃ used, p.1 = { G with used }) ∧
    Moved ss out.point out.left ∧ (∃ δ, Gains s p.2 δ) ∧ (p.2.worth μ + r + owedAll ss Y out.left = 0 → s.worth μ + r + valueAll ss Y = 0) := by
  refine wp_bind (wp_lift (wp_require fun axes => wp_bind (wp_modifyGet (wp_bind (wp_lift (wp_require fun _ =>
    wp_bind (wp_lift (wp_require fun fits => ?_))))))))
  replace fits : Fits ss := ⟨by simpa only [Axes, List.all_eq_true, decide_eq_true_eq] using axes, List.all_eq_true.1 fits⟩
  with_reducible refine wp_bind (wp_lift (wp_ghost (wp_bind (wp_lift (wp_ghost ?_)))))
  refine wp_lift (wp_mono (wp_sumcheck_dense (g := degreesOf ss) (ss := placed ss 1) (masks := some _) fine
    (by rintro _ ⟨⟩; exact Lin.part Lin.id) fits.2 μ r Y (L := fun _ _ _ => True) fun _ _ _ => luck_sure) ?_)
  rintro out _ ⟨ended, -, -, g, sound⟩
  refine ⟨⟨_, rfl⟩, ended.moved fits, g, ?_⟩
  rw [← (fits.sums Y out.left).1, ← (fits.sums Y out.left).2]; exact sound
end Readable.Direct.Thd.Sumcheck
