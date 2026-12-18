-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LlamaPass.lean: weights that pass the one-time proof of llama-5120 are valid. -/
import KL.LlamaValid
import KL.IntsBoundsOk
namespace KL.Llama
open Finset Function Spec Ints
variable {W : World} {i : ℕ} [R : Reach]
def known : Known := fun n => match n.kind with
  | .weight => if n.layer < 49 then ((ranges n.layer).find? (·.key = n.key)).map fun r => (tops r.axes, max r.least.natAbs r.most.natAbs) else none
  | .data => (boundData.find? (·.1 = n)).map fun q => (q.2.1, 1)
  | .cell => if n.layer < 49 then ((heads n.layer).findSome? fun Q => if n.key = Q.key ++ "/root" then some (tops (Nemotron.Axis.limb 6 :: (Q.hs ++ [pA, cA, pB, cB])), 127)
      else if n.key = Q.key ++ "/ints_gauge" then some (tops (Q.hs ++ [pA, cA, three, channel]), 960 * 128) else none) else none
  | _ => none
theorem ends_bits : ∀ s ∈ List.range 2, ∀ n ∈ List.range 19, ∀ u ∈ List.range 2, ∀ k ∈ List.range 42, |cellEnd s n u k| ≤ 1 := by decide +kernel
theorem data_le {q} (m : q ∈ boundData) {l} (hl : List.Forall₂ (· ≤ ·) l q.2.1) : |q.2.2 l| ≤ 1 := by
  simp only [boundData, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl <;> dsimp only <;> split_ifs <;> try simp
  match l, hl with
  | [a, b, c, d], .cons _ (.cons _ (.cons _ (.cons _ .nil))) => exact ends_bits _ (by simp; omega) _ (by simp; omega) _ (by simp; omega) _ (by simp; omega)
def capOf (Q : Heads) : Cap := ⟨Q.key, Q.hs ++ [pA, cA], gaugeFinest, channel, 270252750611⟩
variable [Dial]
def onceKeys : List String := (ranges 2).flatMap (·.keys) ++ (caps 2).flatMap (·.keys) ++ ["q/root", "k/root"] ++ (bounds 2).map (·.key)
def tameAt (keys : List String) (l : List Room) : Prop := (∀ q ∈ l, q.tame known) ∧ (l.map (·.key)).Nodup ∧ l.map (·.key) ⊆ keys ∧ ∀ q ∈ l, q.a.free ⊆ q.axes ∧ ∀ x ∈ q.a.names, ¬(x.kind = .cell ∧ x.key ∈ keys)
set_option synthInstance.maxSize 1000 in
instance (keys l) : Decidable (tameAt keys l) := by unfold tameAt; infer_instance
/-- The one-time rules read what they may, and the rooms don't wrap. -/
def tame : Bool := let keys := (bounds 2).map Room.key; once.reads onceKeys boundData && (List.range 49).all fun i => decide (tameAt keys (bounds i))
class Dial.Tame : Prop where
  out : tame
end KL.Llama
