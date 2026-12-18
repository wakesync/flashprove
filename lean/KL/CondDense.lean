-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CondDense.lean: the family ints' format, as plain conditions. From an earlier text of ../lean-spec. -/
import KL.CondKit
noncomputable section
open Finset
open scoped Classical
namespace Conditions
def Unsigned (b : ℕ) (sizes : List ℕ) (w : List ℕ → ℤ) : Prop :=
  Everywhere sizes fun l => 0 ≤ w l ∧ w l < 2 ^ b
def IsSingle (w : String → List ℕ → ℤ) (name : String) (b : ℕ) :
    Prop :=
  let x := w ("words/" ++ name) [0]
  (0 ≤ x ∧ x < 2 ^ b) ∧
  (∀ k ∈ Icc 1 7, w ("words/" ++ name) [k] = 0) ∧
  if b ≤ 48 then w ("ints/" ++ name) [0] = x
  else w ("ints/" ++ (name ++ "/low")) [0] = x % 2 ^ 48 ∧
    w ("ints/" ++ (name ++ "/high")) [0] = x / 2 ^ 48
def NeuronsInRange (w : String → List ℕ → ℤ) (half : String)
    (front : List ℕ) (groups : ℕ)
    (further : List (String × ℕ) := [("counts", 22)]) : Prop :=
  let words (name : String) := w ("words/" ++ half ++ name)
  (∀ name ∈ ["gate", "up"], HasBits 8
    (front ++ [groups, 128, 2, 8192]) (w (half ++ name))) ∧
  HasBits 10 (front ++ [8192, groups, 128]) (w (half ++ "down")) ∧
  HasBits 25 [groups, 3, 43] (words "silu") ∧
  HasBits 22 [groups] (words "half_silu") ∧
  ∀ x ∈ ("times", 7) :: further ++ [("gates", 7), ("grain", 22),
    ("farthest", 27), ("curve", 24)], Unsigned x.2 [groups] (words x.1)
def Dense.LayerInRange (w : String → List ℕ → ℤ) : Prop :=
  (∀ x ∈ [("turns", 1), ("boost", 22), ("weight", 22), ("keep", 22),
    ("inner_eps", 90), ("root", 14), ("peak", 22), ("middle", 56),
    ("end", 56), ("cap", 44), ("inner_cap", 44), ("often", 16)],
    IsSingle w x.1 x.2) ∧
  (∀ x ∈ [("q", 8, [16, 32, 2, 64, 3, 8192]),
    ("k", 8, [32, 2, 64, 3, 8192]), ("v", 8, [32, 2, 64, 3, 8192]),
    ("o", 10, [8192, 16, 32, 2, 64]), ("router", 16, [512, 8192])],
    HasBits x.2.1 x.2.2 (w x.1)) ∧
  ∀ x ∈ [("q", 16, [16, 32, 64]), ("k", 16, [32, 64]),
    ("o", 44, [16, 32]), ("q_reach", 40, [16, 32]),
    ("k_reach", 40, [32]), ("q_length", 22, [16, 32]),
    ("k_length", 22, [32])], Unsigned x.2.1 x.2.2 (w ("words/" ++ x.1))
abbrev productBound : ℤ := 7900000
def HasRadius (A : ℕ × ℕ → ℕ × ℕ → ℤ) (r : ℤ) : Prop :=
  let head := range 2 ×ˢ range 64
  ∃ R : ℕ × ℕ → ℕ × ℕ → ℤ, ∀ x ∈ head, ∀ y ∈ head,
    (-2 ^ 40 ≤ R x y ∧ R x y < 3 * 2 ^ 40) ∧
    |(if x = y then r ^ 2 - 2048 * r else 0) - A x y -
      ∑ z ∈ head, R x z * R y z| ≤ 16 * r
def Dense.HeadFits (w : String → List ℕ → ℤ) (n : ℕ) (matrix : String)
    (head : List ℕ) (f : List ℕ → ℤ) : Prop :=
  let u (x : ℕ × ℕ) := head ++ [x.1, x.2]
  let inner x y := innerOver .finest n (w matrix) (u x) (u y)
  let s (x : ℕ × ℕ) := w ("words/" ++ matrix) (head ++ [x.2])
  let ρ := w "words/root" [0]
  let r := w ("words/" ++ matrix ++ "_reach") head
  (∀ x ∈ range 2 ×ˢ range 64, inner x x ≤ w "words/cap" [0] ∧
    s x * (11172288 * ρ + 1) < 32638 * 2 ^ 24) ∧
  HasRadius (fun x y => s x * s y *
    (w "words/often" [0] * inner x y + f (u x) * f (u y))) r ∧
  r * ρ < 2 ^ 24 * (w ("words/" ++ matrix ++ "_length") head - 10)
def Dense.AttentionFits (C : KL.Ints.Cells) (long : Bool) (W : Tensors)
    (i : ℕ) : Prop :=
  let e := extraBits long
  let w := W i
  let n := live (W 0 "mask/d0*") 8192
  let κ := w "words/cap" [0]
  let π := w "words/peak" [0]
  κ * ((W 0 "model/half_root" [0] + 13826) ^ 2 + 9770 * n) ≤
    (1024 * productBound) ^ 2 ∧
  productBound ^ 2 ≤ w "words/often" [0] * κ ∧
  (if w "words/turns" [0] = 1 then W 0 "model/turn" [0] else 1) ≤
    w "words/root" [0] ∧
  π < 2 ^ 15 ∧
  ∀ h < live (W 0 "mask/head0*") 32,
    Dense.HeadFits w n "k" [h] (w "first_k") ∧
    (∀ name ∈ ["first_k", "first_v"],
      HasBits 23 [2, 64] (w name <| h :: ·)) ∧
    (∀ p < 2, ∀ k < 64,
      innerOver .finest n (w "v") [h, p, k] [h, p, k] ≤ κ) ∧
    ∀ q < live (W 0 "mask/query*") 16,
      Dense.HeadFits w n "q" [q, h] 0 ∧
      w "words/boost" [0] * w "words/q_length" [q, h] *
        w "words/k_length" [h] ≤ 2 ^ 34 - 256 ∧
      (∀ x ≤ 2 ^ C.cell * C.units.length, w "words/o" [q, h] +
        512 * 2 ^ e * cellsValue C (x : ℕ) < 2 ^ (26 + e) * π) ∧
      (long → 18 * 8192 * cellsValue C 0 ≤ w "words/o" [q, h])
def ActivationFits (w : String → List ℕ → ℤ) (half : String) (g : ℕ) :
    Prop :=
  let number (name : String) := w ("words/" ++ half ++ name) [g]
  let c (j k : ℕ) := w ("words/" ++ half ++ "silu") [g, j, k]
  let f (j : ℕ) := activationPart (c j)
  let φ (x : ℤ) := f 0 x * f 1 x + f 2 x
  let a := number "gates"
  let η := number "half_silu"
  let γ := number "grain"
  let F := number "farthest"
  let M := number "curve"
  let z : ℤ := 85 * 2 ^ 15
  (a * (1 + number "times") = 96 ∧ a ≤ 16 ∧
    M * productBound < 2 ^ 45) ∧
  (∀ k < 27, 0 ≤ c 0 (k + 1) ∧ c 0 (k + 1) * γ ≤ 2 ^ k ∧
    c 1 (k + 1) = 0 ∧ c 2 (k + 1) = η * c 0 (k + 1)) ∧
  (∀ s ∈ [(0 : ℤ), 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 17, 21, 29, 37, 45,
    53, 69, 85], ∀ x ∈ [2 ^ 15 * s, -2 ^ 15 * s],
    |φ x| ≤ M ∧ |φ (x - 1)| ≤ M) ∧
  (F + 1) * γ - (a * productBound - z) ∈ Set.Icc 1 (2 ^ 28) ∧
  |φ z + (f 1 z + η) * F| ≤ M ∧
  |φ (-z - 1) - (f 1 (-z - 1) + η) * F| ≤ M
def SmallCoefficients (w : String → List ℕ → ℤ) (half : String)
    (g : ℕ) : Prop :=
  ∀ j < 3, 43 * ∑ k ∈ range 43,
    w ("words/" ++ half ++ "silu") [g, j, k] ^ 2 ≤
      2 ^ [38, 20, 52].getD j 0
def Dense.NeuronsFit (W : Tensors) (i : ℕ) (own routed : Finset ℕ) :
    Prop :=
  let w := W i
  let n := live (W 0 "mask/d0*") 8192
  let κ' := w "words/inner_cap" [0]
  let short (half : String) (group : List ℕ) :=
    ∀ name ∈ ["gate", "up"], ∀ j < 128, innerOver .fine n
      (w (half ++ name)) (group ++ [j]) (group ++ [j]) ≤ κ'
  κ' * ((W 0 "model/half_root" [0] + 15362) ^ 2 + 225 * n) ≤
    (1024 * productBound) ^ 2 ∧
  (∀ g ∈ own,
    SmallCoefficients w "" g ∧ ActivationFits w "" g ∧ short "" [g]) ∧
  ∀ g ∈ routed, SmallCoefficients w "routed_" g ∧
    (w "mask/ints/experts" [0] = 1 → ActivationFits w "routed_" g ∧
      ∀ e < 512, W 0 "live/experts" [e] = 1 → short "routed_" [e, g])
def NormTakes (w : String → List ℕ → ℤ) (e : ℤ) (b c : ℕ) (ℓ : ℤ) :
    Prop :=
  let ε := w "words/outer_eps" [0]
  let L := w "words/longest" [0]
  e ^ 2 ≤ ε ∧ ℓ ^ 2 + ε < L ^ 2 ∧ L < 2 ^ b ∧
    w "words/gain" [0] * L < 2 ^ 32 * (2 ^ c - 1)
def Dense.LengthsFit (W : Tensors) (i : ℕ) (own routed : Finset ℕ) :
    Prop :=
  let w := W i
  let α := w "words/weight" [0]
  let β := w "words/keep" [0]
  let m : ℤ :=
    128 * live (W 0 "mask/query*") 16 * live (W 0 "mask/head0*") 32
  let ω := W 0 "model/wide" [0]
  let ℓ₁ := w "words/middle" [0]
  let ℓ₂ := w "words/end" [0]
  let ε := w "words/inner_eps" [0]
  let total (f : ℤ → ℤ) :=
    ∑ g ∈ own, w "words/counts" [g] * f (w "words/curve" [g]) +
    ∑ g ∈ routed,
      w "words/routed_counts" [g] * f (w "words/routed_curve" [g])
  2 ^ 46 * (β + 1) * (2 ^ 15 + m * α) +
    2 ^ 38 * (144 * productBound + 1) * total (fun _ => 1) ≤ 2 ^ 79 ∧
  2 ^ 24 * (221184 + 2 * ω) + 512 * ω * m * α * w "words/peak" [0] ≤
    ℓ₁ ∧
  64 * β * ℓ₁ + ω * total (· * productBound + 2 ^ 22) ≤ 64 * ℓ₂ ∧
  (245760 ^ 2 ≤ ε ∧ ℓ₁ ^ 2 + ε < (2 ^ 44 - 1) ^ 2) ∧
  NormTakes w 221184 53 36 ℓ₂
def Dense.Allows (layers : ℕ) (C : KL.Ints.Cells) (long : Bool) (W : Tensors) :
    Prop :=
  ((∀ i ≤ layers, ∀ x ∈ [("outer_eps", 90), ("gain", 44), ("longest", 56)],
    IsSingle (W i) x.1 x.2) ∧
  (∀ i < layers, Dense.LayerInRange (W (i + 1)) ∧
    NeuronsInRange (W (i + 1)) "" [] 256 ∧
    NeuronsInRange (W (i + 1)) "routed_" [512] 64) ∧
  (∀ name ∈ ["words/cos", "words/sin"],
    HasBits 14 [hiddenPositions long, 64] (W 0 name)) ∧
  ∀ e < 512, W 0 "live/experts" [e] = W 0 "mask/expert0*" [e % 64]) ∧
  (W 0 "mask/ints/family" [0] = 1 →
    (∀ t < hiddenPositions long, ∀ k < 64, W 0 "words/cos" [t, k] ^ 2 +
      W 0 "words/sin" [t, k] ^ 2 ≤ W 0 "model/turn" [0] ^ 2) ∧
    NormTakes (W 0) 442368 29 17
      ((2 ^ 22 + 32896) * W 0 "model/wide" [0])) ∧
  ∀ i < layers, W (i + 1) "mask/ints/block" [0] = 1 →
    let own :=
      ownGroups (W (i + 1) "mask/dense*") (W (i + 1) "mask/dense_groups*")
    let routed := range (live (W 0 "mask/routed0*") 64)
    Dense.AttentionFits C long W (i + 1) ∧
      Dense.NeuronsFit W (i + 1) own routed ∧
      Dense.LengthsFit W (i + 1) own routed
end Conditions
