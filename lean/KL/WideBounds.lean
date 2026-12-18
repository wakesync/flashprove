-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WideBounds.lean: what the wide format gives, and the sizes of sums. -/
import KL.WideRules
import KL.LlamaForced
import KL.IntsRange
import KL.IntsOnce
namespace KL.Wide
open Finset Function Spec Ints
open Nemotron hiding Layer Row cell
open Llama (gA pA cA member position single Short)
variable {w : Layer} {i : ℕ}

def Upto (w : Layer) (key : String) (axes : List Var) (A : ℤ) : Prop := ∀ l, List.Forall₂ (· ≤ ·) l (tops axes) → |w key l| ≤ A
macro "inside" : term => `(by simp; omega)
abbrev Brief := Capped gaugeFine 5376 274609442660

structure Facts (w : Layer) : Prop where
  qkv : ∀ key ∈ ["q", "k", "v"], Upto w key (Q ++ [three, channel]) 128 ∧ (key ≠ "q" → Upto w ("first_" ++ key) Q (2 ^ 22))
  o : ∀ key ∈ ["o", "second_o"], Upto w key (channel :: Q) 512
  lines : ∀ key ∈ ["gate", "up"], Upto w key (N ++ [two, channel]) 128
  down : Upto w "down" (channel :: N) 512
  second : Upto w "second_down" (channel :: N) 128
  router : Upto w "router" [expert, channel] (2 ^ 15)
  cos : Upto w "words/cos" [position, yA, cA] (2 ^ 13)
  sin : Upto w "words/sin" [position, yA, cA] (2 ^ 13)
  times : ∀ g ≤ 143, 0 ≤ w ("words/" ++ "" ++ "times") [g] ∧ w ("words/" ++ "" ++ "times") [g] ≤ 127
  norms : Upto w "words/norms" [eight, normed] (2 ^ 90)
  heads : ∀ key ∈ ["q", "k"], Upto w ("words/" ++ key ++ "_weights") Q (2 ^ 22) ∧ Upto w ("words/" ++ key ++ "_together") [gA, hA, yA, normed] 2 ∧ Upto w ("words/" ++ key) [gA, hA, yA, cA] (2 ^ 16)
  far : Upto w "words/far" [apart 32, keysApart] (2 ^ 38)
  join : Upto w "words/join" [hA, yA, partner] (2 ^ 22)
  scale : Upto w "words/o" [gA, hA, yA] (2 ^ 44)
  bias : Upto w "words/bias" [expert] (2 ^ 46)
  bonus : Upto w "words/bonus" [expert] (2 ^ 22)
  rule : Upto w "words/rule" [eight, rank] (2 ^ 38)
  addresses : Upto w "words/addresses" [block, rank, expert] (2 ^ 14)
  serves : Upto w "words/serves" [eight, block, rank] 1
  loudness : Upto w "words/loudness" [groups] (2 ^ 11)
  inner : inner.Words w
  lift : |word w "words/lift"| ≤ 2 ^ 49
  bySigmoid : |word w "words/by_sigmoid"| ≤ 2 ^ 25
  keep : |word w "words/keep"| ≤ 2 ^ 25
  aside : |word w "words/aside"| ≤ 2 ^ 25
  short : Short w "" 143
  capped : ∀ l, List.Forall₂ (· ≤ ·) l (tops N) → Brief fun k => w "up" (l ++ k)
structure Pool (w : Layer) : Prop where
  lines : ∀ key ∈ ["gate", "up"], Upto w ("routed_" ++ key) [shelf, spot, group, member, two, channel] 128
  down : Upto w "routed_down" [shelf, channel, spot, group, member] 512
  capped : ∀ l, List.Forall₂ (· ≤ ·) l (tops [shelf, spot, group, member]) → Brief fun k => w ("routed_" ++ "up") (l ++ k)
/-- The most that a layer's last norm may be given. -/
def most (i : ℕ) : ℤ := if i = 0 then 2 ^ 22 else 2 ^ 88 - 2 ^ 80

abbrev Head (g h y p c : ℕ) : Prop := g < 5 ∧ h < 4 ∧ y < 2 ∧ p < 2 ∧ c < 64
end KL.Wide
