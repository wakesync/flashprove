-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperF.lean: attention and experts of Super's quicker function (functions/super/FUNCTION.md). -/
import KL.SuperBase
namespace KL.Super
open Finset
open Spec (bit weigh)
open Nemotron (Layer near Pieces line)

/-! ## Attention: g is the key head, h the query in its group. -/
namespace Attention
def steps : Pieces := ⟨0 :: (List.range 16).map (1 + 2 ^ 17 * ·), 0 :: List.replicate 15 17 ++ [31], 31, 16⟩
def coarse : List ℤ := [-32768, -32768, -14665, -6563, -2937, -1315, -589, -264, -118, -53, -24, -11, -5, -3, -1, -1, 0]
def lifts : List ℤ := [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 5, 26, 5, 51, 0]
/-- Forms: a constant, and the factors of the bits. -/
def gates : List (ℤ × List ℤ) := [(1, [0, 0, 0, 0, 0, 1, 1]), (2, [0, 0, 0, 0, -1, 0, 1]), (1, [0, 0, 0, 0, 1, 1, 0]), (1, [0, 0, 0, 1, 0, 0, 1]), (2, [0, 0, 0, -1, 0, 1, 0]),
  (0, [0, 0, 1, 0, 0, 0, 0, 0, 1, 1]), (1, [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1]), (2, [0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, -1]),
  (0, [0, 0, 1, 0, 0, 0, 1, 0, 0, 1]), (0, [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1]), (2, [0, -1, 0, 0, 0, 0, 0, 1]),
  (1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 1]), (2, [0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1]),
  (2, [1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1]), (1, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1]),
  (0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1]), (0, [0, 0, 0, 0, 0, 0, 0])]
def fine : List ℤ := [0, 1, 2, 3, 5, 14, 31, 7, -3, 1, 2, -1, 2, 1, -1, 1, 0, 0, 0, 0, 1, 0, -1, 0]
/-- Seven bits of the place within a step, then the gates: each is the upper bit of a form of those before. -/
def within (place : ℤ) : List ℤ := gates.foldl (fun b g => b ++ [(g.1 + weigh (b.getD · 0) 0 g.2) / 2]) ((List.range 7).map (bit place))
/-- A key's weight from its gap under the top. -/
def falling (gap : ℤ) : ℤ := let i := steps.piece gap
  coarse.getD i 0 * (-122 + weigh ((within ((gap - steps.start i) / 2 ^ 10 % 2 ^ 7)).getD · 0) 0 fine + lifts.getD i 0)
variable (w : Layer) (r : ℕ → Row)
def query (t g h c : ℕ) : ℤ := clamp 9 11 (onStream (r t) (w "q") [h, g, c])
def key (t g c : ℕ) : ℤ := clamp 18 12 (line 4096 (r t).x (w "k") [g, c])
def value (t g c : ℕ) : ℤ := clamp 18 14 (line 4096 (r t).x (w "v") [g, c])
def score (t g h j : ℕ) : ℤ := ∑ c ∈ range 128, query w r t g h c * key w r j g c
def weight (t g h j : ℕ) : ℤ := falling ((range (t + 1)).sup' nonempty_range_add_one (score w r t g h) - score w r t g h j)
def out (t g h c : ℕ) : ℤ := near ((2 ^ 41 / ∑ j ∈ range (t + 1), weight w r t g h j) * ∑ j ∈ range (t + 1), weight w r t g h j * value w r j g c) 41
def update (t d : ℕ) : ℤ := ∑ h ∈ range 16, ∑ g ∈ range 2, line 128 (out w r t g h) (w "o") [d, h, g]
end Attention

/-! ## Experts. The latent row has three features in a finer block, else two. Five committed down lines stand for four. -/
namespace Experts
def latentCut : Cut := ⟨0, 44302336, 26, 31, 13, 1024⟩
def latentBox : Box := ⟨8, 3, 5, 1024⟩
def latentCode (finer : Bool) : Code :=
  if finer then ⟨0, [(-121, [0, 1, 0, 0, 2, 4, 8, 15, 30, 61, 121]), (-85, [1, -1, 1, 2, 1, 2, 4, 11, 22, 41, 85]), (-107, [-1, 1, 0, 0, 2, 4, 8, 13, 26, 55, 107])]⟩
  else ⟨0, [(-96, [-1, -2, 1, 2, 4, 3, 6, 12, 24, 48, 96]), (-128, [1, 2, 0, 0, 0, 4, 8, 16, 32, 64, 128])]⟩
def bytes (finer : Bool) : ℕ := if finer then 3 else 2
def upKey (finer : Bool) : String := if finer then "finer_up" else "up"
def braid (quarter strand : ℕ) : ℤ := (([[4, 0, 0, 0, 3], [1, 4, 0, 0, -1], [0, 1, 4, 0, 2], [0, 0, 1, 4, -1]] : List (List ℤ)).getD quarter []).getD strand 0
variable (finer : Bool) (w : Layer) (r : Row)
def latent : Row := latentCut.row latentBox 0 fun l => line 4096 r.x (w "latent") [l]
def score (e : ℕ) : ℤ := sigmoid.value (w "router_scale" [e] * line 4096 r.x (w "router") [e])
def rank (e : ℕ) : ℤ := 512 * (score w r e + 256 * w "bonus" [e]) - e
/-- Those that fewer than 22 others outrank. -/
def chosen : Finset ℕ := (range 512).filter fun e => ((range 512).filter fun e' => rank w r e < rank w r e').card < 22
def share (e : ℕ) : ℤ := near (score w r e * w "expert_scale" [e] * (2 ^ 24 * ((latent w r).step * (latent w r).step) / ∑ e' ∈ chosen w r, score w r e')) 43
def neuron (e n : ℕ) : ℤ := rectify 12 5 (coded (bytes finer) 1024 ((latent w r).feature (latentCode finer)) (w (upKey finer)) [e, n])
def down (strand l : ℕ) : ℤ := ∑ e ∈ chosen w r, share w r e * line 2688 (fun n => neuron finer w r e n * w "grade" [e, n]) (w "down") [e, strand, l]
def gathered (l : ℕ) : ℤ := clamp 25 22 (∑ strand ∈ range 5, braid (l / 256) strand * down finer w r strand (l % 256))
def shared (s : ℕ) : ℤ := rectify 13 6 (onStream r (w "shared_up") [s])
def update (d : ℕ) : ℤ :=
  line 1024 (gathered finer w r) (w "routed_out") [d] + w "shared_down_scale" [d] * line 5376 (shared w r) (w "shared_down") [d]
end Experts
end KL.Super
