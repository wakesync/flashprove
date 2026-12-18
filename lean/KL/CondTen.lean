-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CondTen.lean: the format under public numbers, as plain conditions. From an earlier text of ../lean-spec. -/
import KL.CondKit
noncomputable section
open Finset
open scoped Classical
namespace Conditions
open KL.Ten (Dims)
def codedInner [Dims] (K : KL.Ten.Coding) (w : List ℕ → ℤ) (u v : List ℕ) :
    ℤ :=
  innerOver K K.columns w u v
def codedCap [Dims] (K : KL.Ten.Coding) (N : KL.Ten.Norm) (B : ℤ) : ℤ :=
  (B * 2 ^ (K.bits - 1)) ^ 2 /
    ((N.target / 2 ^ (N.shift + (3 - N.less)) + (Dims.half + 1)) ^ 2 +
      K.columns * (gaugeOf K).2)
def IsStraight [Dims] (K : KL.Ten.Coding) (τ : ℕ) (u : ℕ → ℕ → ℤ) : Prop :=
  let strays : List (List ℤ × ℤ) := match K with
    | .two => [([1, 4], 121)]
    | .three => [([2, 3, 4], 225)]
    | .fine => [([5, -4], 121)]
    | .finest => [([1, -1, 0], 12), ([-3, 7, -3], 20)]
    | .split => []
  let m := K.columns
  ∀ x ∈ strays, ∑ c ∈ range m,
    (∑ j ∈ range x.1.length, x.1.getD j 0 * u j c) ^ 2 ≤ m * x.2 * τ ^ 2
def ShortCoded [Dims] (K : KL.Ten.Coding) (N : KL.Ten.Norm) (B : ℤ) (τ : ℕ)
    (lines : List ℕ) (w : List ℕ → ℤ) : Prop :=
  HasBits 8 (lines ++ [(gaugeOf K).1.length, K.columns]) w ∧
    Everywhere lines fun u => codedInner K w u u ≤ codedCap K N B ∧
      IsStraight K τ fun j c => w (u ++ [j, c])
def ShortPlain [Dims] (b cut : ℕ) (N : KL.Ten.Norm) (B : ℤ) (lines : List ℕ)
    (w : List ℕ → ℤ) : Prop :=
  let L := (2 * N.target / 2 ^ N.shift + 2 * Dims.root) / 2 ^ cut + (Dims.half + 1)
  HasBits b (lines ++ [Dims.width]) w ∧ Everywhere lines fun u =>
    ∑ c ∈ range Dims.width, w (u ++ [c]) ^ 2 ≤ B ^ 2 / L ^ 2
def WithinReach [Dims] (K : KL.Ten.Coding) (Q : KL.Ten.Heads) (μ : ℤ)
    (head : ℕ) (w f : List ℕ → ℤ) : Prop :=
  let b := (Q.reach.foldl max 0).toNat.size
  let r := Q.reach.getD head 0
  let s (x : List ℕ) := Q.scale.getD (64 * head + x.getLastD 0) 0
  Q.reach.size ≠ 0 → ∃ R : List ℕ → List ℕ → ℤ,
    Everywhere [2, 64] fun x => Everywhere [2, 64] fun y =>
      R x y ∈ Set.Ico (-2 ^ b) (128 ^ ((b + 8) / 7) - 2 ^ b) ∧
      (if x = y then r ^ 2 - 2 ^ (b + 11) else 0) -
        s x * s y * (μ * codedInner K w x y + f x * f y) -
        ∑ p ∈ range 2, ∑ c ∈ range 64, R x [p, c] * R y [p, c] ∈
          Set.Ico (-2 ^ (b + 4)) (2 ^ (b + 4))
def AllowsAttention (S : KL.Ten.Settings) (before : KL.Ten.Norm)
    (L : KL.Ten.Block) (w : String → List ℕ → ℤ) : Prop :=
  ShortCoded S.code before S.sum 1 [Dims.queries, Dims.heads, 2, 64] (w "q") ∧
  ShortCoded S.code before S.sum 1 [Dims.heads, 2, 64] (w "k") ∧
  (if L.v.finer = 0 then ShortCoded S.code before S.sum 1
    else ShortPlain 11 0 before (S.sum * 2 ^ L.v.finer))
    [Dims.heads, 2, 64] (w "v") ∧
  HasBits 23 [Dims.heads, 2, 64] (w "first_k") ∧
  HasBits 23 [Dims.heads, 2, 64] (w "first_v") ∧
  (let μ := -(-S.sum ^ 2 / codedCap S.code before S.sum)
  ∀ h < Dims.heads,
    WithinReach S.code L.k μ h (w "k" <| h :: ·)
      (w "first_k" <| h :: ·) ∧
    ∀ g < Dims.queries, WithinReach S.code L.q μ (Dims.heads * g + h)
      (w "q" <| g :: h :: ·) 0) ∧
  HasBits L.bits [Dims.width, Dims.queries, Dims.heads, 2, 64] (w "o") ∧
  (L.column ≠ 0 → Everywhere [Dims.queries, Dims.heads, 2, 64] fun l =>
    ∑ c ∈ range Dims.width, w "o" (c :: l) ^ 2 ≤ L.column ^ 2)
def neuronBounds (S : KL.Ten.Settings) (H : KL.Ten.Half) : ℕ × ℕ :=
  let B := if H.own = 0 then S.sum else H.own
  (if H.gates = 0 then B else min H.gates (2 ^ 28), B)
def AllowsNeurons (S : KL.Ten.Settings) (L : KL.Ten.Block)
    (H : KL.Ten.Half) (gate up down : List ℕ → ℤ) : Prop :=
  let groups := H.groups.size
  let short (w : List ℕ → ℤ) (B side : ℕ) :=
    if 8355711 < H.own then
      ShortPlain 8 (L.code.bits - 9) L.inner B
        [groups, 128] w
    else ShortCoded L.code L.inner B 1 [groups, 128] w ∧
      ((H.groups.getD 0 default).spread ≠ [] → ∀ g < groups,
        ∑ u ∈ range 128, ∑ v ∈ range 128,
          (if u = v then 0 else codedInner L.code w [g, u] [g, v]) ^ 2 ≤
        ((H.groups.getD g default).spread.getD side 0 *
          codedCap L.code L.inner B / 16) ^ 2)
  short gate (neuronBounds S H).1 0 ∧ short up (neuronBounds S H).2 1 ∧
  HasBits H.bits [Dims.width, groups, 128] down ∧
  (H.column ≠ 0 → Everywhere [groups, 128] fun l =>
    ∑ c ∈ range Dims.width, down (c :: l) ^ 2 ≤ H.column ^ 2)
def AllowsInteger (S : KL.Ten.Settings) (W : Tensors) : Prop :=
  let after (i : ℕ) : KL.Ten.Norm :=
    if i = 0 then S.start else (S.layers.getD (i - 1) default).outer
  let m := S.code.columns
  (∀ i < S.layers.size,
    let L := S.layers.getD i default
    let w := W (i + 1)
    AllowsAttention S (after i) L w ∧
    AllowsNeurons S L L.plain (w "gate") (w "up") (w "down") ∧
    ∀ R ∈ L.router, HasBits R.weightBits [Dims.experts, Dims.width] (w "router") ∧
      ∀ e < Dims.experts, AllowsNeurons S L R.half (w "routed_gate" <| e :: ·)
        (w "routed_up" <| e :: ·) (w "routed_down" <| e :: ·)) ∧
  HasBits S.embedding [Dims.lines, Dims.width] (W 0 "embedding/lines") ∧
  ShortCoded S.code (after S.layers.size) S.logit 2 [Dims.lines] (fun l =>
    W 0 "head/lines" [l.headD 0, m * l.getD 1 0 + l.getD 2 0]) ∧
  ∀ u ∈ Ico Dims.used Dims.lines, ∀ c < (gaugeOf S.code).1.length * m,
    W 0 "head/lines" [u, c] = 0
end Conditions
