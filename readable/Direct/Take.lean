-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Claims on a committed tensor, by the numbers of its entries. -/
import Direct.Stack
import Direct.Twins.Layout
import Direct.Limbs
import Direct.Twins.Descent
import Direct.TensorAlgebra
noncomputable section
namespace Readable.Direct
open Finset
attribute [local irreducible] prime
variable [Setting] {o : Oracles.V} {s : State}
local notation "c" => cardCount
theorem read_cell [Decoding] (z : Stack.V) (k : Kept) (part card l e) : let run := z.oracle.code.length / c
    z.read (Kept.place.V k.plain) part card l e = stackRows z ((cellOf k.first k.rows k.parts c run part card e).modifyHead (· + run / z.limbs * l)) := by
  simp only [Stack.V.read, Stack.V.entry, stackRows, cellOf, List.modifyHead, List.headD, List.tail, add_assoc, add_comm (_ % _)]; rfl
/-- The limbs of the oracle's tensors. -/
def stackLimbs [Decoding] (z : Stack.V) (k : Kept) (shapes : List Model.Shape) := limbsIn k shapes c (z.oracle.code.length / c) (stackRows z)
theorem stackLimbs_congr [Decoding] {z z' : Stack.V} (h : z.oracle = z'.oracle) : stackLimbs z = stackLimbs z' := by unfold stackLimbs stackRows; rw [h]
variable [Judge] {k : Kept} {shapes : List Model.Shape} {number n m : ℕ} {a b : ArrV} {w : Option ArrV}
  (ha : a.shape = [c, n]) (hb : b.shape = [m]) (limbs : 0 < o.stack[k.stack]!.limbs)
include ha hb limbs
theorem exact_take : let z := o.stack[k.stack]!
    Exact (Kept.take.V k.plain shapes number a b w) o s (fun _ => ∑ card ∈ range c, ∑ i ∈ range n, ∑ j ∈ range m, a [card, i] * b [j] *
      let x := stackLimbs z k shapes number (m * (n * card + i) + j); w.elim (x 0) fun w => ∑ l ∈ range 4, w [l] * x l) 0
    fun _ o' s' => (number < k.tensors.length ∧ (w.isSome → z.limbs = 4)) ∧ o' = { o with rowClaims := o'.rowClaims } ∧ s' = s := by
  intro z _ μ₀ h₀
  refine wp_bind (wp_lift (wp_require fun h => wp_bind (wp_get (wp_bind (wp_lift (wp_require fun four =>
    wp_mono (exact_claimKept (by simp [ha]) (by simp [hb]) μ₀ h₀) fun _ _ q _ μ fine => ?_))))))
  simp only [ha, hb, Arr.size.V, List.getElem!_cons_succ, List.getElem!_cons_zero, List.prod_singleton, decide_eq_true_eq] at h q four
  obtain ⟨l, f, y, e⟩ := q μ fine
  replace four (u : w.isSome) : z.limbs = 4 := four.resolve_left (by cases w; exacts [(nomatch u), nofun])
  refine ⟨l, f, ⟨⟨y.1, four⟩, y.2.1, y.2.2.1⟩, fun r => (e r).trans (iff_of_eq (congrArg (o.Holds μ s <| r + ·)
    (sum_congr rfl fun card _ => sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_)))⟩
  have hi := mem_range.1 hi
  have := entry_line (first := k.first) (rows := k.rows) (parts := k.parts) (cards := c) (run := z.oracle.code.length / c) (card := card) h.1
    (h.2.elim (fun e => ⟨⟨_, by rw [e]⟩, .inr e⟩) fun e => by
      rw [e, ← h.1, Nat.mul_div_cancel_left _ (by omega)]; exact ⟨⟨_, rfl⟩, .inl rfl⟩) hi (mem_range.1 hj)
  simp only [read_cell, stackLimbs, limbsIn, Kept.entry]; erw [this]
  cases w
  · simp [show 0 < o.stack[k.plain.stack]!.limbs from limbs]; exact .inl rfl
  · simp only [show o.stack[k.plain.stack]!.limbs = 4 from four rfl, Option.elim, mul_sum, mul_assoc]; rfl
/-- **A claim on a tensor.** -/
theorem exact_takeRows (some : shapes ≠ []) : let z := o.stack[k.stack]!
    Exact (takeRows.V (.inl (k.plain, shapes)) number a b w) o s (fun _ => ∑ card ∈ range c, ∑ i ∈ range n, ∑ j ∈ range m,
      a [card, i] * b [j] * limbed w (held shapes.length (stackLimbs z k shapes)) number (m * (n * card + i) + j)) 0
    fun _ o' s' => (z.limbs = 4 ∨ w = none ∧ number < k.tensors.length ∧ number < shapes.length) ∧ o' = { o with rowClaims := o'.rowClaims } ∧ s' = s := by
  intro z _ μ₀ h₀
  simp only [takeRows.V, Sum.elim_inl, List.isEmpty_iff, some, if_false]
  split <;> rename_i u
  · refine wp_mono (exact_take ha hb limbs μ₀ h₀) fun _ _ q _ μ fine => ?_
    obtain ⟨l, f, y, e⟩ := q μ fine
    cases w
    · have u := u.resolve_right nofun
      exact ⟨l, f, ⟨.inr ⟨rfl, y.1.1, u⟩, y.2⟩, by simp only [limbed_none, held_first u]; exact e⟩
    · exact ⟨l, f, ⟨.inl (y.1.2 rfl), y.2⟩, e⟩
  obtain ⟨le, rfl⟩ : shapes.length ≤ number ∧ w = none := by simpa using u
  refine wp_bind (wp_lift (wp_given fun y _ v => wp_mono (exact_take ha hb limbs μ₀ h₀) fun _ _ q _ μ fine => ?_))
  obtain ⟨l, f, x, e⟩ := q μ fine
  have worth l (g : l ∈ range 4) : y [l] = (fraction (2 ^ (64 * l + (number / 2 ^ 32 - 1))) (2 ^ 133) : ℤ) := by
    have g := mem_range.1 g; have : KL.In [l] (tops [4]) := .cons (Nat.le_of_lt_succ g) .nil
    simp only [v, listed, datumOf, KL.Bridge.Datum.val, this, if_true]; simp [KL.flat, KL.volume, tops, limbWorth, g, cast_signed, -Int.reducePow]
  exact ⟨l, f, ⟨.inl (x.1.2 rfl), x.2⟩, by
    simp only [limbed_none, held_units.2 _ le, inUnitsOf, fun x : ℕ → F => sum_congr rfl fun l g => congrArg (· * x l) (worth l g).symm]; exact e⟩
end Readable.Direct
