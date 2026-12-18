-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarF.lean: bfloat16 with exact sums for long requests, as plain functions on the rationals (functions/far/FUNCTION.md, section 1). -/
import KL.Bf16F
namespace KL.Far
open Finset Bf16

/-- The nearest integer. Ties go away from 0. -/
def near (x : ℚ) : ℤ := if 0 ≤ x then ⌊x + 1 / 2⌋ else -⌊-x + 1 / 2⌋
/-- round(4096 x 2 ^ (-(i + 1 / 2) / 256)) -/
def curve : List ℕ := [4090, 4079, 4068, 4057, 4046, 4035, 4025, 4014, 4003, 3992, 3981, 3970, 3960, 3949, 3938, 3928, 3917, 3906, 3896, 3885, 3875, 3864, 3854, 3843, 3833, 3823, 3812, 3802, 3792, 3782, 3771, 3761, 3751, 3741, 3731, 3721, 3711, 3701, 3691, 3681, 3671, 3661, 3651, 3641, 3631, 3621, 3611, 3602, 3592, 3582, 3573, 3563, 3553, 3544, 3534, 3525, 3515, 3505, 3496, 3487, 3477, 3468, 3458, 3449, 3440, 3430, 3421, 3412, 3403, 3393, 3384, 3375, 3366, 3357, 3348, 3339, 3330, 3321, 3312, 3303, 3294, 3285, 3276, 3267, 3258, 3250, 3241, 3232, 3223, 3215, 3206, 3197, 3189, 3180, 3171, 3163, 3154, 3146, 3137, 3129, 3120, 3112, 3103, 3095, 3087, 3078, 3070, 3062, 3053, 3045, 3037, 3029, 3020, 3012, 3004, 2996, 2988, 2980, 2972, 2964, 2956, 2948, 2940, 2932, 2924, 2916, 2908, 2900, 2892, 2885, 2877, 2869, 2861, 2853, 2846, 2838, 2830, 2823, 2815, 2808, 2800, 2792, 2785, 2777, 2770, 2762, 2755, 2747, 2740, 2733, 2725, 2718, 2710, 2703, 2696, 2688, 2681, 2674, 2667, 2660, 2652, 2645, 2638, 2631, 2624, 2617, 2610, 2603, 2596, 2588, 2581, 2575, 2568, 2561, 2554, 2547, 2540, 2533, 2526, 2519, 2513, 2506, 2499, 2492, 2485, 2479, 2472, 2465, 2459, 2452, 2445, 2439, 2432, 2426, 2419, 2413, 2406, 2399, 2393, 2387, 2380, 2374, 2367, 2361, 2354, 2348, 2342, 2335, 2329, 2323, 2317, 2310, 2304, 2298, 2292, 2285, 2279, 2273, 2267, 2261, 2255, 2249, 2242, 2236, 2230, 2224, 2218, 2212, 2206, 2200, 2194, 2188, 2183, 2177, 2171, 2165, 2159, 2153, 2147, 2142, 2136, 2130, 2124, 2119, 2113, 2107, 2101, 2096, 2090, 2084, 2079, 2073, 2068, 2062, 2056, 2051]
/-- The weight of the cell y, which counts 2 ^ -8 octaves. -/
def decay (y : ℤ) : ℚ := if y < 168 * 256 then curve.getD (y % 256).toNat 0 * 2 ^ (-12 - y / 256) else 0
/-- The cell of the score s under the reference r. -/
def cellOf (r s : ℤ) : ℤ := (2 ^ 18 * r - s) / 128
def mass (keys : Finset ℕ) (s : ℕ → ℤ) (r : ℤ) : ℚ := ∑ j ∈ keys, decay (cellOf r (s j))
/-- The least integer at which the weights add up to at most 1 (KL/FarMath, least_is). Under top a key alone weighs more, and from top + 21 on all are 0. -/
def least (keys : Finset ℕ) (own : ℕ) (s : ℕ → ℤ) : ℤ := let top := -(-keys.fold max (s own) s / 2 ^ 18); top + (List.range 21).findIdx fun k : ℕ => mass keys s (top + k) ≤ 1

variable (Z : Frame) (chunk : ℕ) (w : Layer)
section
variable (x : ℕ → ℕ → ℚ)
/-- A request has at most 16 chunks. -/
def heat (t : ℕ) : ℚ := w "heat" [min ((t + 1) / chunk) 16, 0] + w "heat" [min ((t + 1) / chunk) 16, 1]
def query (t h c : ℕ) : ℚ := nearest (heat chunk w t * turned (w "turn_q") (t % chunk) (line Z.width (input Z w x t) (w "q") [h, ·]) c)
def key (t g c : ℕ) : ℚ := nearest (turned (w "turn_k") (t % chunk) (line Z.width (input Z w x t) (w "k") [g, ·]) c)
/-- The keys up to the row's own, from its chunk on unless the layer is far. -/
def seen (t : ℕ) : Finset ℕ := Icc (if w "far" [0, 0] = 1 then 0 else t / chunk * chunk) t
/-- What a head takes from the source that it hears, if any. -/
def source (h : ℕ) (a : ℕ → ℚ) : ℚ := ∑ g ∈ range Z.sources, w "heard" [h, g] * a g
/-- It counts 2 ^ -15 octaves. -/
def score (t h j : ℕ) : ℤ := ∑ c ∈ range 128, near (query Z chunk w x t h c * source Z w h (key Z chunk w x j · c) / 8 * 2 ^ 15)
def reference (t h : ℕ) : ℤ := least (seen chunk w t) t (score Z chunk w x t h)
def weight (t h j : ℕ) : ℚ := decay (cellOf (reference Z chunk w x t h) (score Z chunk w x t h j))
def mean (t h : ℕ) : ℚ := ⌊2 ^ 24 / ∑ j ∈ seen chunk w t, weight Z chunk w x t h j⌋ / 2 ^ 24
def mixed (t h c : ℕ) : ℚ := nearest (mean Z chunk w x t h * ∑ j ∈ seen chunk w t, weight Z chunk w x t h j * source Z w h (value Z w x j · c))
def middle (t d : ℕ) : ℚ := nearest (x t d + ∑ h ∈ range Z.heads, line 128 (mixed Z chunk w x t h) (w "o") [d, h])
end
/-- The stream before layer i, by position in the request. -/
def stream (T : ℕ → Layer) (u : ℕ → ℕ → ℚ) : ℕ → ℕ → ℕ → ℚ
  | 0 => u
  | i + 1 => fun t => finished Z (T i) (middle Z chunk (T i) (stream T u i) t) i
/-- What the probe of layer i reads; after the last layer also the head. -/
def probed (T : ℕ → Layer) (u : ℕ → ℕ → ℚ) (i t : ℕ) : ℕ → ℚ :=
  if i < Z.layers then input Z (T i) (stream Z chunk T u i) t else normed Z (T 0 "last/numbers") (T 0 "last/gain") (stream Z chunk T u i t)
end KL.Far
