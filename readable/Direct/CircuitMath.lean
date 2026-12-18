-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The circuit on plain values. -/
import Direct.IndexBits
import Direct.Wires
import KL.KindPlanes
namespace Readable
open Finset
variable {R : Type} [CommRing R]
namespace Circuit
variable (x : Circuit) (address : ℕ → ℕ) (input wire : ℕ → R)
theorem sum_rule (w : ℕ → R) (card) : ∑ j ∈ range x.wires, w j * x.rule address input wire card j =
    (∑ r ∈ range x.sixteens, ∑ f ∈ range 16, w r * x.gate address wire card (16 * r + f)) +
    (∑ r ∈ range x.twos, ∑ f ∈ range 2, w (x.sixteens + r) * x.gate address wire card (16 * x.sixteens + 2 * r + f)) +
    (∑ r ∈ range x.ones, w (x.sixteens + x.twos + r) * x.gate address wire card (16 * x.sixteens + 2 * x.twos + r)) +
    ∑ r ∈ range x.fed, w (x.sixteens + x.twos + x.ones + r) * input (x.cards * r + card) := by
  simp only [wires, sum_range_add, ← mul_sum]
  congr 1; congr 1; congr 1
  all_goals refine sum_congr rfl fun r m => congrArg _ ?_
  all_goals have := mem_range.1 m; unfold rule; split_ifs <;> first | omega | simp
/-- Without a circuit, a wire is an output, an input or 0. -/
def want (direct : Bool) (outputs : List ℕ → R) (card j : ℕ) : R := if direct then
  x.rule address input 0 card j + if j < x.handed then outputs [card, j] else 0 else x.rule address input wire card j
/-- The wires on (card, j) are right. -/
def Right (direct : Bool) (outputs W : List ℕ → R) : Prop :=
  ∀ card < x.cards, ∀ j < x.wires, W [card, j] = x.want address input (x.byAddress W) direct outputs card j
variable {x address input} {direct : Bool} {outputs W : List ℕ → R} (le : x.wires ≤ x.cells)
theorem Right.congr {V} (h : x.Right address input direct outputs W) (lt : ∀ i, address i < x.cells * x.cards)
    (same : ∀ card < x.cards, ∀ j < x.wires, V [card, j] = W [card, j]) : x.Right address input direct outputs V := fun k a j b => by
  have : x.read address (x.byAddress V) = x.read address (x.byAddress W) := by
    funext _ _ _; unfold read byAddress; split; exacts [same _ (Nat.div_lt_of_lt_mul (lt _)) _ ‹_›, rfl]
  rw [same k a j b, h k a j b]; simp only [want, rule, gate, this]
include le
theorem byAddress_at (card) {j} (h : j < x.wires) : x.byAddress W (x.cells * card + j) = W [card, j] := by
  simp [byAddress, KL.Run.div_add (h.trans_le le), h]
variable (law : direct ∨ x.Law address input outputs)
include law
theorem Right.computes (h : x.Right address input direct outputs W) (fit : x.handed ≤ x.sixteens) {card i} (hc : card < x.cards)
    (hi : i < x.handed) : W [card, i] = outputs [card, i] := by
  have lt : i < x.wires := by unfold wires; omega
  cases direct
  · exact (byAddress_at le card lt).symm.trans
      ((law.resolve_left nofun).computes _ (fun k a j b => (byAddress_at le k b).trans (h k a j b)) card hc i hi)
  · simpa [want, rule, gate, read, hi, hi.trans_le fit] using h card hc i lt
theorem exists_right : ∃ W, x.Right address input direct outputs W := by
  cases direct
  · exact (law.resolve_left nofun).solved.imp fun W h k a j b => (byAddress_at le k b).symm.trans (h k a j b)
  · exact ⟨fun l => x.want address input 0 true outputs l[0]! l[1]!, fun _ _ _ _ => rfl⟩
end Circuit
/-- Weights that ties lay on a run of gates. -/
theorem sum_fanned {G n fan first : ℕ} (le : first + fan * n ≤ G) (w g : ℕ → R) :
    ∑ i ∈ range G, (∑ r ∈ range n, ∑ f ∈ range fan, (if i = first + fan * r + f then 1 else 0) * w r) * g i =
      ∑ r ∈ range n, ∑ f ∈ range fan, w r * g (first + fan * r + f) := by
  simp only [sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun r a => sum_comm.trans (sum_congr rfl fun f b => ?_)
  have := KL.Run.below (mem_range.1 a) (mem_range.1 b)
  simp [show first + fan * r + f < G by rw [mul_comm n] at this; omega]
/-- Weights that are scattered to addresses, times f, read f at these addresses. -/
theorem sum_scattered {ι : Type} (s : Finset ι) (w : ι → R) (a : ι → ℕ) {c H : ℕ} (lt : ∀ i ∈ s, a i < H * c) (f : ℕ → ℕ → R) :
    ∑ k ∈ range c, ∑ j ∈ range H, (∑ i ∈ s, if a i = H * k + j then w i else 0) * f k j = ∑ i ∈ s, w i * f (a i / H) (a i % H) := by
  simp only [sum_mul]
  rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
  refine sum_congr rfl fun i m => ?_
  have pos : 0 < H := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt (lt i m))
  have (k j) (m : j ∈ range H) : a i = H * k + j ↔ a i % H = j ∧ a i / H = k := by
    rw [← Nat.div_add_mod (a i) H, KL.digit_eq (Nat.mod_lt _ pos) (mem_range.1 m), Nat.div_add_mod, and_comm]
  rw [sum_congr rfl fun k _ => sum_congr rfl fun j m => by rw [if_congr (this k j m) rfl rfl]]
  simp [ite_and, Nat.mod_lt _ pos, Nat.div_lt_of_lt_mul (lt i m)]
end Readable
