-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CondWide.lean: the family wide's format, as plain conditions. From an earlier text of ../lean-spec. -/
import KL.CondDense
noncomputable section
open Finset
open scoped Classical
namespace Conditions
def Wide.LayerInRange (m : ℕ) (w : String → List ℕ → ℤ) : Prop :=
  (∀ x ∈ [("still", 1), ("keep", 22), ("aside", 22), ("inner_eps", 90),
      ("inner_floor", 34), ("lift", 46), ("by_sigmoid", 22),
      ("root", 14), ("peak", 22), ("middle", 56), ("end", 56),
      ("cap", 44), ("inner_cap", 44), ("often", 16), ("head_sum", 24),
      ("far_most", 38), ("flat", 1), ("h_length", 31), ("loudest", 40),
      ("heads_root", 8), ("dense_root", 8), ("o_line", 16),
      ("second_o_line", 16), ("down_line", 28),
      ("routed_down_line", 28)] ++
    ["q", "k", "o", "down"].flatMap fun k => [("plain_" ++ k, 20),
      (k ++ "_eps", 90), (k ++ "_target", 60), (k ++ "_root", 46),
      (k ++ "_factor", 20)], IsSingle w x.1 x.2) ∧
  (∀ x ∈ [("q", 8, [64, 2, 2, 64, 3, 8192]),
    ("k", 8, [64, 2, 2, 64, 3, 8192]), ("v", 8, [64, 2, 2, 64, 3, 8192]),
    ("o", 10, [8192, 64, 2, 2, 64]), ("router", 16, [256, 8192]),
    ("second_o", 10, [8192, 64, 2, 2, 64]),
    ("second_down", 8, [8192, 256, 128])], HasBits x.2.1 x.2.2 (w x.1)) ∧
  (∀ x ∈ [("pick", 1, [2]), ("far", 38, [m / 32, 64]),
      ("join", 22, [64, 2, 2]), ("o", 44, [64, 2]), ("bias", 46, [256]),
      ("bonus", 22, [256]), ("rule", 38, [8, 8]), ("largest", 16, [8])] ++
    ["q", "k"].flatMap fun k => [(k, 16, [64, 2, 64]),
      (k ++ "_weights", 22, [64, 2, 2, 64]),
      (k ++ "_together", 1, [64, 2, 64, 2]),
      (k ++ "_least", 19, [64, 2, 2, 64]), (k ++ "_squared", 1, [64, 2]),
      (k ++ "_most", 44, [64, 2]), (k ++ "_reach", 40, [64, 2]),
      (k ++ "_length", 22, [64, 2])],
    Unsigned x.2.1 x.2.2 (w ("words/" ++ x.1))) ∧
  NeuronsInRange w "" [] 256 [("loudness", 11), ("peaks", 24)] ∧
  NeuronsInRange w "routed_" [256] 64 [("loudness", 11), ("peaks", 24)]
structure Wide.Layer where
  w : String → List ℕ → ℤ
  switch : String → ℤ
  (n pairs experts groups : ℕ)
  own : Finset ℕ
  (ω h : ℤ)
  turn : ℕ → ℤ
  long : Bool
def Wide.Layer.words (L : Wide.Layer) (name : String) : List ℕ → ℤ :=
  L.w ("words/" ++ name)
def Wide.Layer.number (L : Wide.Layer) (name : String) : ℤ :=
  L.words name [0]
def Wide.Layer.FactorFits (L : Wide.Layer) (name : String) : Prop :=
  let a := L.number ("plain_" ++ name)
  let F := L.number (name ++ "_factor")
  let r := L.number (name ++ "_root")
  a ≤ F ∧ (L.switch name = 1 → a = 0 ∧
    r ^ 2 ≤ L.number (name ++ "_eps") ∧
    L.number (name ++ "_target") < (F + 1) * (r + 1))
def Wide.Layer.HeadFits (L : Wide.Layer) (name : String) (h y : ℕ)
    (f : List ℕ → ℤ) : Prop :=
  let own (suffix : String) := L.words (name ++ suffix)
  let u (x : ℕ × ℕ) := [h, y, x.1, x.2]
  let s (x : ℕ × ℕ) := L.words name [h, y, x.2]
  let b := own "_squared" [h, y]
  let M := own "_most" [h, y]
  let r := own "_reach" [h, y]
  let T := L.number (name ++ "_target")
  let ρ := L.number "root"
  (∀ x ∈ range 2 ×ˢ range 64,
    let least := own "_least" (u x)
    least ^ 2 ≤
      2 ^ 16 * own "_together" [h, y, h, y] * own "_weights" (u x) ∧
    1449 * s x * M * ρ ≤ 32637 * 2 ^ 41 ∧
    if b = 1 then
      L.switch name = 1 ∧ 256 * T ≤ M * least ∧ s x * T ≤ r * least
    else s x ≠ 0 → L.number (name ++ "_factor") ≤ 256 ∧
      256 * L.number "head_sum" ≤ M) ∧
  HasRadius (fun x z => (1 - b) * s x * s z * (L.number "often" *
    innerOver .finest L.n (L.w name) (u x) (u z) + f (u x) * f (u z))) r ∧
  r * ρ < 2 ^ 23 * (own "_length" [h, y] - 10)
def Wide.Layer.AttentionFits (L : Wide.Layer) : Prop :=
  let S := (L.h + 13826) ^ 2 + 9770 * L.n
  let κ := L.number "cap"
  let σ := L.number "head_sum"
  (κ * S ≤ (1024 * productBound) ^ 2 ∧
    S + 2 ^ 23 ≤ 2 ^ 20 * L.number "often" ∧
    κ * (S + 2 ^ 23) ≤ 2 ^ 20 * σ ^ 2 ∧ 2 ^ 22 ≤ σ ∧ σ ≤ 8257120 ∧
    L.number "peak" < 2 ^ 15) ∧
  (∑ a ∈ range 2, L.words "pick" [a] + L.number "still" = 1 ∧
    ∑ a ∈ range 2, L.words "pick" [a] * L.turn a + L.number "still" ≤
      L.number "root" ∧
    ∀ a < hiddenPositions L.long / 32, ∀ b < 64,
      L.words "far" [a, b] ≤ L.number "far_most") ∧
  ∀ h < L.pairs, ∀ y < 2,
    L.HeadFits "q" h y 0 ∧ L.HeadFits "k" h y (L.w "first_k") ∧
    (∀ name ∈ ["first_k", "first_v"],
      HasBits 23 [2, 64] (L.w name <| h :: y :: ·)) ∧
    (∀ name ∈ ["q", "k", "v"], ∀ p < 2, ∀ k < 64,
      innerOver .finest L.n (L.w name) [h, y, p, k] [h, y, p, k] ≤ κ) ∧
    ∑ z ∈ range 2, L.words "join" [h, y, z] *
        (L.words "q_length" [h, z] * L.words "k_length" [h, z]) +
      L.number "far_most" ≤ 2 ^ 34 - 256 ∧
    L.words "o" [h, y] + 4236247040 * 2 ^ extraBits L.long <
      2 ^ (26 + extraBits L.long) * L.number "peak" ∧
    (L.long →
      18 * 8192 * KL.Ints.power 0 ≤ L.words "o" [h, y])
def Wide.Layer.GroupFits (L : Wide.Layer) (half : String)
    (expert : List ℕ) (g : ℕ) : Prop :=
  SmallCoefficients L.w half g ∧ ActivationFits L.w half g ∧
  L.words (half ++ "curve") [g] * productBound <
    2 ^ 22 * L.words (half ++ "peaks") [g] ∧
  ∀ name ∈ ["gate", "up"], ∀ j < 128,
    innerOver .fine L.n (L.w (half ++ name)) (expert ++ [g, j])
      (expert ++ [g, j]) ≤ L.number "inner_cap"
def Wide.Layer.NeuronsFit (L : Wide.Layer) : Prop :=
  L.number "inner_cap" * ((L.h + 15362) ^ 2 + 225 * L.n + 2 ^ 23) ≤
    (1024 * productBound) ^ 2 ∧
  (∀ g ∈ L.own, L.GroupFits "" [] g) ∧
  128 * ∑ g ∈ L.own, L.words "peaks" [g] ^ 2 ≤ L.number "h_length" ^ 2
def Wide.Layer.SharesFit (L : Wide.Layer) : Prop :=
  let a (k r : ℕ) := L.words "rule" [k, r]
  let μ (r : ℕ) (σ π : ℤ) := a 0 r + a 1 r * σ + a 2 r * π
  ∀ r < 8,
    μ r (2 ^ 11) (2 ^ 23) < 2 ^ 24 ∧
    a 3 r + 2 ^ 23 * (L.experts * a 4 r + 8 * a 6 r) +
      a 5 r * ∑ s ∈ range 8, μ s (2 ^ 11) (2 ^ 23) < 2 ^ 56 ∧
    1 ≤ a 3 r + a 4 r + a 5 r * μ 0 0 (L.number "flat") ∧
    ∀ σ ∈ [0, 2 ^ 11], ∀ π ∈ [0, 2 ^ 23],
      2 ^ 32 * μ r σ π ≤ L.words "largest" [r] * (a 3 r +
        (a 4 r + if r < 2 then a 6 r else 0) * π + a 5 r * μ r σ π)
def Wide.Layer.ExpertsFit (L : Wide.Layer) : Prop :=
  let b := L.number "by_sigmoid"
  L.ω ≤ 136 ∧ L.number "lift" ≤ 2 ^ 41 ∧ L.SharesFit ∧
  (L.number "flat" = 0 ∨
    b + ∑ e ∈ range L.experts, L.words "bonus" [e] = 0) ∧
  128 * ∑ g ∈ range L.groups,
      (L.words "routed_loudness" [g] * L.words "routed_peaks" [g]) ^ 2 ≤
    L.number "loudest" ^ 2 ∧
  ∀ e < L.experts, L.words "bias" [e] ≤ 2 ^ 42 ∧
    2048 * b + L.words "bonus" [e] ≤ 16382 ∧
    (∀ g < L.groups, L.GroupFits "routed_" [e] g) ∧
    ∀ c < L.n, ∑ g ∈ range L.groups, ∑ j ∈ range 128,
      L.w "routed_down" [e, c, g, j] ^ 2 ≤ L.number "routed_down_line" ^ 2
def Wide.Layer.LengthsFit (L : Wide.Layer) : Prop :=
  let N := L.number
  let α := N "heads_root" * N "peak"
  let η := N "h_length"
  let line (name : String) := ∀ c < L.n,
    ∑ h ∈ range L.pairs, ∑ y ∈ range 2, ∑ p ∈ range 2, ∑ k ∈ range 64,
      L.w name [c, h, y, p, k] ^ 2 ≤ N (name ++ "_line") ^ 2
  (256 * L.pairs ≤ N "heads_root" ^ 2 ∧
    128 * L.own.card ≤ N "dense_root" ^ 2) ∧
  (line "o" ∧ ∀ c < L.n, ∑ g ∈ L.own, ∑ j ∈ range 128,
    (L.w "down" [c, g, j] * L.words "loudness" [g]) ^ 2 ≤
      N "down_line" ^ 2) ∧
  (L.switch "o" = 1 → line "second_o") ∧
  (L.switch "down" = 1 →
    (128 * L.ω * N "dense_root" * η) ^ 2 + N "down_eps" < 2 ^ 102) ∧
  (2 ^ 24 * (221184 + L.ω) + L.ω * N "o_factor" * N "o_line" * α ≤
      N "middle" ∧
    N "keep" * N "middle" + L.ω *
      (L.switch "o" * N "aside" * N "second_o_line" * α +
        N "down_factor" * N "down_line" * η +
        L.switch "experts" * N "routed_down_line" *
          (∑ r ∈ range 8, L.words "largest" [r]) * N "loudest") ≤
      N "end" ∧
    N "middle" ≤ 140185576636287 ∧ N "end" ≤ 35887507618889599) ∧
  15360 ^ 2 ≤ N "inner_eps" ∧
  NormTakes L.w 55296 55 50 (N "end") ∧ N "outer_floor" ≤ N "longest"
def Wide.Layer.AllowedStart (L : Wide.Layer) : Prop :=
  let m := hiddenPositions L.long
  (HasBits 14 [m, 2, 2, 64] (L.words "cos") ∧
    HasBits 14 [m, 2, 2, 64] (L.words "sin") ∧
    Unsigned 14 [2] (L.words "roots") ∧
    Unsigned 1 [16] (L.words "last")) ∧
  (∀ c < 8192, L.w "live/last" [c] =
    if 480 ≤ c % 512 then L.words "last" [c / 512] else 0) ∧
  (L.switch "family" = 1 →
    ∑ run ∈ range (L.n / 512), L.words "last" [run] = 1 ∧
    (∀ t < m, ∀ a < 2, ∀ y < 2, ∀ k < 64,
      L.words "cos" [t, a, y, k] ^ 2 + L.words "sin" [t, a, y, k] ^ 2 ≤
        L.turn a ^ 2) ∧
    NormTakes L.w 1 40 50 ((2 ^ 22 + 32896) * L.ω) ∧
    L.number "outer_floor" ≤ L.number "longest")
def Wide.Layer.Allowed (L : Wide.Layer) : Prop :=
  let factors := ["q", "k", "o", "down"]
  Wide.LayerInRange (hiddenPositions L.long) L.w ∧
  (∀ name ∈ factors, L.switch name = 1 → L.switch "block" = 1) ∧
  (L.switch "block" = 1 → (∀ name ∈ factors, L.FactorFits name) ∧
    L.AttentionFits ∧ L.NeuronsFit ∧ L.LengthsFit) ∧
  (L.switch "experts" = 1 → L.ExpertsFit)
end Conditions
