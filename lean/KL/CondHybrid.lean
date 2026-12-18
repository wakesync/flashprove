-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CondHybrid.lean: the family super's format, as plain conditions. From an earlier text of ../lean-spec. -/
import KL.CondKit
noncomputable section
open Finset
open scoped Classical
namespace Conditions
structure Hybrid.Sizes where
  (width groups heads queries keyHeads : ℕ)
  (experts picks neurons shared : ℕ)
  ε : ℤ
def Hybrid.sizes (W : Tensors) : Hybrid.Sizes :=
  let size (places : ℕ) (name : String) : ℕ :=
    max 1 (live (W 0 ("mask/" ++ name ++ "*")) places)
  { width := size 8192 "d0"
    groups := size 16 "group"
    heads := size 16 "member0"
    queries := size 16 "query0"
    keyHeads := size 32 "key_head"
    experts := size 64 "expert"
    picks := size 32 "pick"
    neurons := size 16128 "m0"
    shared := size 16384 "s0"
    ε := max (2 ^ 20)
      (min (W 0 "model/super/group_epsilon" [0]) (2 ^ 40)) }
def Hybrid.ranges : List (String × List ℕ × ℤ × ℤ) :=
  let upTo (n : ℤ) := (-n, n)
  let bytes (k : ℕ) : ℤ × ℤ :=
    let s := (256 ^ k - 1) / 255
    (-128 * s, 127 * s)
  [("x", [16, 16, 64, 3, 8192], bytes 1),
   ("x_taps", [16, 16, 64, 4], bytes 2),
   ("bc", [16, 2, 128, 3, 8192], bytes 1),
   ("bc_taps", [16, 2, 128, 4], bytes 2),
   ("z", [16, 16, 64, 3, 8192], bytes 1),
   ("z_scale", [16, 16, 64], upTo 64),
   ("step", [16, 16, 3, 8192], bytes 1),
   ("step_scale", [16, 16], upTo 31),
   ("floor", [16, 16], upTo 9),
   ("out", [8192, 16, 16, 64], bytes 2),
   ("out_keep", [8], upTo 256),
   ("wide_out", [8192, 16, 16, 64], bytes 3),
   ("wide_out_keep", [8], upTo 4096),
   ("q", [16, 32, 128, 3, 8192], bytes 1),
   ("k", [32, 128, 8192], bytes 2),
   ("v", [32, 128, 8192], bytes 2),
   ("o", [8192, 16, 32, 128], bytes 2),
   ("o_keep", [8], upTo 256),
   ("up", [8, 64, 16128, 3, 1024], bytes 1),
   ("latent", [1024, 8192], bytes 2),
   ("router", [8, 64, 8192], bytes 2),
   ("router_scale", [8, 64], bytes 1),
   ("expert_scale", [8, 64], upTo 640),
   ("grade", [8, 64, 16128], bytes 1),
   ("down", [8, 64, 5, 256, 16128], bytes 1),
   ("routed_out", [8192, 1024], bytes 2),
   ("shared_up", [16384, 3, 8192], bytes 1),
   ("shared_down", [8192, 16384], bytes 2),
   ("shared_down_scale", [8192], upTo 3900),
   ("shared_down_keep", [8], upTo 256)]
def Hybrid.squared (w : List ℕ → ℤ) : List ℕ → List ℕ → ℤ
  | [], l => w l ^ 2
  | n :: sizes, l => ∑ j ∈ range n, squared w sizes (l ++ [j])
def Hybrid.Lengths (w : List ℕ → ℤ) (lines line : List ℕ) (m : ℕ)
    (B : ℤ) : Prop :=
  Everywhere lines fun l => m * squared w line l ≤ B
def Hybrid.ShortLines (n : ℕ) (w : List ℕ → ℤ) (lines : List ℕ) :
    Prop :=
  Lengths w lines [3, n] n (2 ^ 12 * 3680 ^ 2)
def Hybrid.AllowsHeads (N : Hybrid.Sizes) (w : String → List ℕ → ℤ) :
    Prop :=
  let heads := [N.groups, N.heads]
  let ofHeads := [N.groups, N.heads, 64]
  let ofGroups := [N.groups, 2, 128]
  ShortLines N.width (w "x") ofHeads ∧
  ShortLines N.width (w "bc") ofGroups ∧
  ShortLines N.width (w "z") ofHeads ∧
  ShortLines N.width (w "step") heads ∧
  Everywhere ofHeads (fun l =>
    ∑ a ∈ range 4, |w "x_taps" (l ++ [a])| ≤ 30400 ∧
      |w "x_bias" l| ≤ 5 * 10 ^ 6) ∧
  Everywhere ofGroups (fun l =>
    ∑ a ∈ range 4, |w "bc_taps" (l ++ [a])| ≤ 30720 ∧
      |w "bc_bias" l| ≤ 2 ^ 22) ∧
  Everywhere heads fun l =>
    (∀ name ∈ ["step_bias", "rate", "skip"],
      w name l ∈ Set.Icc (-128 * 65793) (127 * 65793)) ∧
    0 ≤ w "floor" l ∧ |w "skip" l| ≤ 32735 * 2 ^ (w "floor" l).toNat
def Hybrid.AllowsAttention (N : Hybrid.Sizes)
    (w : String → List ℕ → ℤ) : Prop :=
  let n := N.width
  let queries := [N.queries, N.keyHeads, 128]
  ShortLines n (w "q") queries ∧
  (∀ name ∈ ["k", "v"],
    Lengths (w name) [N.keyHeads, 128] [n] n (2 ^ 12 * 2105344 ^ 2)) ∧
  Lengths (w "o") [n] queries (N.queries * N.keyHeads) (96 * 2 ^ 36)
def Hybrid.AllowsExperts (N : Hybrid.Sizes) (fine : Bool)
    (w : String → List ℕ → ℤ) : Prop :=
  let n := N.width
  N.picks ≤ 8 * N.experts ∧
  Lengths (w "latent") [1024] [n] n (2 ^ 12 * 23000 ^ 2) ∧
  Lengths (w "router") [8, N.experts] [n] n (2 ^ 12 * 260800 ^ 2) ∧
  Everywhere [8, N.experts] (|w "bonus" ·| ≤ 2 ^ 22) ∧
  Lengths (w "up") [8, N.experts, N.neurons]
    [if fine then 3 else 2, 1024] 1 ((if fine then 845 else 979) ^ 2) ∧
  Lengths (w "grade") [8, N.experts] [N.neurons] 1 (389 ^ 2) ∧
  Lengths (w "down") [8, N.experts, 5, 256] [N.neurons] 1 (4100 ^ 2) ∧
  Lengths (w "routed_out") [n] [1024] 1 (2 ^ 34) ∧
  ShortLines n (w "shared_up") [N.shared] ∧
  ∀ c < n, N.shared * squared (w "shared_down") [N.shared] [c] *
    w "shared_down_scale" [c] ^ 2 ≤ 5376 * 196608 ^ 2
def Hybrid.Allows (layers picks : ℕ) (W : Tensors) : Prop :=
  let N := sizes W
  let number (name : String) := W 0 ("model/super/" ++ name) [0]
  (∀ x ∈ [("start_count", 14), ("start_epsilon/low", 48),
      ("start_epsilon/high", 21), ("group_epsilon", 33)],
    0 ≤ number x.1 ∧ number x.1 < 2 ^ x.2) ∧
  (W 0 "mask/super/family" [0] = 1 → number "start_count" = N.width ∧
    2 ^ 20 ≤ number "group_epsilon") ∧
  live (W 0 "mask/pick*") 32 ≤ picks ∧
  ∀ i < layers,
    let w := W (256 + (i + 1))
    let switch (kind : String) := W (i + 1) ("mask/super/" ++ kind) [0]
    (∀ name sizes least most, (name, sizes, least, most) ∈ ranges →
      Everywhere sizes (w name · ∈ Set.Icc least most)) ∧
    (∀ j < 3, W (i + 1) "mask/bytes*" [j] =
      switch "three_bytes" + if j < 2 then switch "two_bytes" else 0) ∧
    (switch "state_space" = 1 → AllowsHeads N w) ∧
    (switch "attention" = 1 → Hybrid.AllowsAttention N w) ∧
    (switch "experts" = 1 →
      AllowsExperts N (switch "three_bytes" = 1) w) ∧
    (switch "narrow" = 1 → Lengths (w "out") [N.width]
      [N.groups, N.heads, 64] N.groups (8 * 2 ^ 36)) ∧
    (switch "wide" = 1 → Lengths (w "wide_out") [N.width]
      [N.groups, N.heads, 64] N.groups (8 * 9955842 ^ 2)) ∧
    ∀ x ∈ [("narrow", "out"), ("wide", "wide_out"), ("attention", "o"),
        ("experts", "shared_down")], switch x.1 = 1 → ∀ j < 8,
      w (x.2 ++ "_keep") [j] = w (x.2 ++ "_keep") [0] ∧
        w (x.2 ++ "_least") [j] ∈ Set.Icc 0 (2 ^ 22)
end Conditions
