-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The early terms of a hurried table. -/
import Floats.CloseTwins
import Direct.StackMath
import Direct.StageWeigh
import Direct.HonestMove
import Direct.BinaryClaimHonest
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset
variable [Setting]
local notation "c" => cardCount
open Sumcheck
variable {f : Folded.V} {t : Placed.V} {w : LeftOnU.V} {o : Oracles.V} {s : State} {L : Layout}
def earlyOn (t : Placed.V) (e : Values) : ArrV := ⟨[c, Table.blocks.V t.toTable, block / c], onFirst fun card => onFirst fun b => onFirst fun i =>
  onNone (∑ a ∈ range t.toTable.A, (if a = block * b + block / c * card + i then 1 else 0) * e [a])⟩
def unmasking (f : Folded.V) (t : Placed.V) (w : LeftOnU.V) (r : Reduced.V) (u : Values) : F := ∑ side ∈ range f.sides, ∑ j1 ∈ range t.toTable.J1,
  ∑ j2 ∈ range t.toTable.J2, ∑ card ∈ range c, ∑ b ∈ range (Table.blocks.V t.toTable), ∑ i ∈ range (block / c), Reduced.coef.V r 0 *
    Reduced.eq.V r 0 card * Reduced.eq.V r 1 b * Reduced.eq.V r 2 i * w.onChunk side j1 j2 * u [card, side, Placed.blockAt.V t j1 j2 b, i]
theorem sum_swap_three (a b d e g k : ℕ) (x : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → F) :
    ∑ i ∈ range a, ∑ j ∈ range b, ∑ l ∈ range d, ∑ m ∈ range e, ∑ n ∈ range g, ∑ p ∈ range k, x i j l m n p =
    ∑ m ∈ range e, ∑ n ∈ range g, ∑ p ∈ range k, ∑ i ∈ range a, ∑ j ∈ range b, ∑ l ∈ range d, x i j l m n p := by
  have two (y : ℕ → ℕ → ℕ → ℕ → F) (a) : ∑ i ∈ range a, ∑ m ∈ range e, ∑ n ∈ range g, ∑ p ∈ range k, y i m n p =
      ∑ m ∈ range e, ∑ n ∈ range g, ∑ p ∈ range k, ∑ i ∈ range a, y i m n p :=
    sum_comm.trans (sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_comm))
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => two (x i j) d, sum_congr rfl fun i _ => two _ b, two]
theorem owed_early {r e u Y} (h : ∀ card < c, ∀ b < Table.blocks.V t.toTable, ∀ i < block / c, Y 0 0 [card, b, i] = hurried f t w u [card, b, i]) :
    owedAll [Summand.dense.V (earlyOn t e) 1] Y [r] = unmasking f t w r u := by
  rw [owedAll, List.length_singleton, sum_range_one, List.getElem!_cons_zero, List.getElem!_cons_zero, owed_dense rfl, unmasking, sum_swap_three]
  simp only [mul_sum]
  refine sum_congr rfl fun _ a => sum_congr rfl fun _ b => sum_congr rfl fun _ d => ?_
  simp only [h _ (mem_range.1 a) _ (mem_range.1 b) _ (mem_range.1 d), hurried, sum_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp; ring
variable (lies : Lies L f) (m : t ∈ f.tables) (cards : L.cards = c) (shape : w.early.shape = [t.slab.A])
include lies m cards shape
theorem value_early {u Y} (h : ∀ card < c, ∀ b < Table.blocks.V t.toTable, ∀ i < block / c, Y 0 0 [card, b, i] = hurried f t w u [card, b, i]) :
    valueAll [Summand.dense.V (earlyOn t (clip (tops w.early.shape) w.early)) 1] Y = w.due L t.slab (L.row u) := by
  rw [valueAll, List.length_singleton, sum_range_one, List.getElem!_cons_zero, value_dense rfl, sum_congr rfl fun _ a => sum_congr rfl fun _ b =>
    sum_congr rfl fun _ d => by rw [h _ (mem_range.1 a) _ (mem_range.1 b) _ (mem_range.1 d)]]
  simp only [hurried, mul_sum]
  rw [sum_comm, sum_swap_three, LeftOnU.V.due, Layout.places, lies.sides, ← cards]
  refine sum_congr rfl fun side _ => sum_congr rfl fun j1 _ => sum_congr rfl fun j2 _ => ?_
  let e := clip (tops w.early.shape) w.early
  refine .trans ?_ ((Layout.sum_chunk (u := u) lies.ok (lies.tables ▸ List.mem_map_of_mem m) side j1 j2 fun a v =>
    (∑ i ∈ range t.slab.A, (if i = a then 1 else 0) * e [i]) * (w.onChunk side j1 j2 * v)).trans ?_)
  · simp only [earlyOn, ← cards, blockAt_eq]; rfl
  refine (sum_subset (range_mono (show t.slab.A ≤ _ by unfold Slab.blocks ceilDiv; omega)) fun a _ k => by simp at k; simp [k.not_gt]).symm.trans
    (sum_congr rfl fun a k => ?_)
  rw [sum_tied (mem_range.1 k)]; simp only [e, shape]; rw [clip_inside (.cons (mem_range.1 k) .nil)]; ring
theorem spec_hurry {μ} (fixed : s.Fixed f.u.key) :
    Spec (hurry.V f t w) μ o s (w.due L t.slab (L.row (f.u.at μ))) 0 fun _ _ o' _ => Still o o' := fun r fine => by
  unfold hurry.V V.define; wp_steps
  refine (spec_move fun _ _ => hurried f t w (f.u.at μ)).use r fine fun out μ' o' s' l g ⟨still, _, moved⟩ back => ?_
  obtain ⟨y, e⟩ := List.length_eq_one_iff.1 moved.left.length_eq.symm
  beta_reduce at back; rw [e] at back ⊢
  refine wp_lift (wp_mono (lies.claim g.state.1) fun _ _ k => ⟨μ', later_trans l (fine_gains g k).2, (fine_gains g k).1, still, fun a => ?_⟩)
  rw [← value_early (Y := fun _ _ => hurried f t w (f.u.at μ)) lies m cards shape fun _ _ _ _ _ _ => rfl]
  refine back ?_
  rw [Pi.zero_apply, Pi.zero_apply, add_zero, holds_gains g k, l.keeps.at fixed] at a
  erw [owed_early (f := f) (w := w) fun _ _ _ _ _ _ => rfl]; exact a
attribute [-instance] decoded in
theorem serves_hurry {A M v} (has : Ledger.Has M f.u v) (settled : M.Settled v) : Serves A (hurry.V f t w) o s M
    (fun _ μ => w.due L t.slab (L.row (f.u.at μ))) 0 fun _ o' s' M' => Still o o' ∧ o.Light s M o' s' M' := serves_of fun sure => by
  let _ := A.judge
  have same {u u' : Values} (e : ∀ i, InBox i f.u.shape → u i = u' i) : ∀ card < c, ∀ b < Table.blocks.V t.toTable, ∀ i < block / c,
      hurried f t w u [card, b, i] = hurried f t w u' [card, b, i] := fun _ a b lt _ d => sum_congr rfl fun _ x => sum_congr rfl fun j1 y =>
    sum_congr rfl fun j2 z => congrArg _ (e _ (by
      obtain ⟨⟨n, k⟩, le, -⟩ := lies.ok.each _ (lies.mem m); have := lies.ok.room
      have lt := digits_lt (digits_lt (mem_range.1 y) (mem_range.1 z)) lt
      rw [lies.shape, cards, ← lies.sides, blockAt_eq]
      refine .cons a (.cons (mem_range.1 x) (.cons ?_ (.cons d .nil)))
      change t.slab.first / 512 + (Table.blocks.V t.toTable * (t.toTable.J2 * j1 + j2) + b) < _
      change _ + t.toTable.J1 * t.toTable.J2 * Table.blocks.V t.toTable * 512 ≤ _ at le; omega))
  obtain ⟨a, b, d, light⟩ := sure_keeps (f := fun m => m.operands fun _ _ h => hurried f t w (m.of f.u h)) sure (M.mind.keeps_operands _)
  unfold hurry.V V.define; hp_step
  refine (serves_move fun h h' e n lt i lt' l box => ?_).use a fun out o' s' M' went ⟨still, gentle, _, moved⟩ => ?_
  · obtain rfl : n = 0 := by simpa using lt
    obtain rfl : i = 0 := by simpa [Summand.dense.V] using lt'
    simp only [Ledger.think, Mind.operand_operands]
    simp only [List.getElem!_cons_zero, Summand.V.sizes, dense_dims (w := ⟨_, _⟩) rfl] at box
    obtain _ | ⟨x, _ | ⟨y, _ | ⟨z, ⟨⟩⟩⟩⟩ := (box : InBox l [c, Table.blocks.V t.toTable, block / c])
    exact same (fun _ k => (has.settled settled k).mono b.le h h' e) _ x _ y _ z
  obtain ⟨y, e⟩ := List.length_eq_one_iff.1 moved.left.length_eq.symm
  rw [e] at went ⊢
  obtain ⟨_, _, fine⟩ := went.sure.shape
  refine hp_lift (hp_of (lies.claim fine.state.1) fun _ _ k => ?_)
  have last := went_gains went.sure k
  refine ⟨⟨last.sure, after_trans b (after_trans went.after last.after), frame_trans b (after_trans went.after last.after) d
    (frame_trans went.after last.after went.frame last.frame), fun h D μ p q r u => last.holds h D μ p q r ?_⟩, still,
    light_trans light (light_trans gentle.light (sure_gains went.sure k).2.2.2)⟩
  have p' := (b.allows _ _ _ (went.after.allows _ _ _ p).1).1
  have at' := same fun i k => (has.of p'.path k).trans (has h D μ p' i k).symm
  have := went.holds h D μ p q r; simp only [Ledger.think, Mind.operand_operands] at this
  erw [owed_early (by exact at'), value_early lies m cards shape (by exact at')] at this; exact this u
end Readable.Direct
