-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridRules.lean: the tables, rules and weights of attention and experts. After SuperRules. -/
import KL.HybridSite
import KL.SuperRules
import KL.Menu
namespace KL.Super.Hybrid
open Spec Axis
open Nemotron (laid prescribed roundRule rounded divide each tok earlier cell weights anyExpert)
open Nemotron.Axis
variable [Shape] (B : Batch) (i : ℕ)

namespace AttentionRules
open Super.Attention (steps)
open Super.AttentionRules (atTop gateRule fallen)
variable [Reach] [Fold] (s : Source)
def heads : List Var := [query, keyHead, c]
def queries : Cell := entry B i "attention/project/queries" heads
def keys : Cell := entry B i "attention/project/keys" [keyHead, c]
def words : Cell := entry B i "attention/attend/words" [query, keyHead]
def mixed : Cell := entry B i "attention/average/table" heads
def pairs : List Ix := each [B.card, B.slot, tile B, keyHead, pos, query, key]
def scores : Cell := ⟨cell i "attention/scores/table", pairs B⟩
def top : Ex := .sum B.span (inRow B * ((words B i).number 0 31 - .num (2 ^ 31 + 15 * 2 ^ 17)))
def gap : Ex := .num (2 ^ 31 + 15 * 2 ^ 17 + 1 - 2 ^ 30) + top B i - later B * top B i -
  .sums [B.span, keyspan B, c] (triangle B * stored B i "attention/project/q" heads * .leaf (cell i "attention/project/k") (earlier B [keyHead, c]))
def weight : Ex := .leaf (cell i "attention/scores/weights") (pairs B)
def tabs : List Tab :=
  [prescribed (queries B i) 25 0 (clampRules (queries B i) 0 9 11 4 (timesCoded i (s.features B) "q" (each heads) d)),
   prescribed (keys B i) 82 2 (clampRules (keys B i) 0 18 12 10 (times i (s.x B) "k" (each [keyHead, c]) d) ++ clampRules (keys B i) 41 18 14 8 (times i (s.x B) "v" (each [keyHead, c]) d)),
   prescribed (mixed B i) 56 0 [roundRule (mixed B i) 0 55 41 ((words B i).number (41 + more B) 20 * stored B i "attention/attend/sums" heads)],
   prescribed (scores B i) 64 0 ((gap B i - steps.value (scores B i) 0) :: steps.entry (scores B i) 0 ++ (List.range 17).map (gateRule (scores B i)))]
def others : Rules := laid (words B i) (125 + 3 * more B) ((3 + more B) % 4) (
  [stored B i "attention/project/q" heads - clamped (queries B i) 0 9 11, stored B i "attention/project/k" [keyHead, c] - clamped (keys B i) 0 18 12,
   stored B i "attention/project/v" [keyHead, c] - clamped (keys B i) 41 18 14,
   (words B i).number 31 (10 + more B) - (.sums [tile B, key] (inRow B * atTop (scores B i)) - 1),
   stored B i "attention/attend/sums" heads - .sums [tile B, keyspan B, key] (triangle B * weight B i * .leaf (cell i "attention/project/v") (earlier B [keyHead, c])),
   stored B i "attention/average/o" heads - rounded (mixed B i) 0 55 41, weight B i - fallen (scores B i)] ++
  divide (words B i) (41 + more B) 20 (32 + more B) (.num (2 ^ 41)) (.sums [tile B, keyspan B, key] (triangle B * weight B i)))
def rules : Rules := .all (others B i :: (tabs B i s).map (·.own))
def update : Ex := .sums [query, keyHead] (times i (stored B i "attention/average/o" heads) "o" (each [d, query, keyHead]) c)
end AttentionRules
def attentionWeights : List Weight :=
  [meets "q" [query, keyHead, c], onRow "k" [keyHead, c] 2105344, onRow "v" [keyHead, c] 2105344, two' "o" [d] [query, keyHead, c] (.length (2 ^ 18) 96 [query, keyHead])] ++ cutWords "o" 256

namespace ExpertRules
variable [Bytes] (s : Source) (coded : Ex)
@[simps] def every : Var := ⟨63, 38⟩
def data : Data := [(⟨.data, 0, "super/count"⟩, [7, 63], fun l => 64 * l.getD 0 0 + l.getD 1 0), (⟨.data, 0, "super/braid"⟩, [3, 4], fun l => Experts.braid (l.getD 0 0) (l.getD 1 0))]
def which : List Ix := each [home, expert]
def small : Site := ⟨i, "experts/latent/", Experts.latentCut, Experts.latentBox, latent, .num (44302336 * 1024), cell i "experts/latent/value", cell i "experts/latent/out"⟩
def features : Ex := stored B i "experts/latent/features" [piece, latent]
def router : Cell := entry B i "experts/route/table" [home, expert]
def score : Ex := stored B i "experts/route/score" [home, expert]
def edgeAt : Cell := entry B i "experts/route/words" []
def high : Cell := entry B i "experts/choice0/table" [pick, home]
/-- It has slots for all the room. -/
def low (v : Var) : Cell := entry B i "experts/choice1/table" [pick, v]
def hot : Ex := (high B i).plane 0 * (low B i expert).plane 0
def shares : Cell := entry B i "experts/shares/words" [pick]
def ratio : Cell := entry B i "experts/shares/ratio" []
def raised : Ex := .sums [home, expert] (.sum piece (times i (hot B i * features B i) "up" (which ++ each [neuron, piece]) latent))
def routed : Cell := entry B i "experts/routed/table" [pick, neuron]
def plus : Ex := stored B i "experts/routed/plus" [pick, neuron]
def total : Cell := ⟨cell i "experts/routed/total", tok B [] ++ [.on [quarter, narrow]]⟩
def common : Cell := entry B i "experts/after_experts/table" [shared]
def share : Ex := rounded (shares B i) 42 62 43
def down : Ex := .sum pick (share B i * Ex.sums [home, expert]
  (times i (hot B i * (mirrored (routed B i) (plus B i) * weights i "grade" (which ++ each [neuron]))) "down" (which ++ each [strand, narrow]) neuron))
def tabs : List Tab :=
  [(small i).rest B,
   prescribed (router B i) 156 0 ([score B i - sigmoid.out (router B i) 0, (router B i).number 114 42 -
       (512 * (score B i + 256 * weights i "bonus" which) - datum "super/count" [home, expert] - ((edgeAt B i).number 0 42 - .num (2 ^ 42)))] ++
     sigmoid.rules (router B i) 0 (weights i "router_scale" which * times i (s.x B) "router" which d)) [cell i "experts/route/score"],
   prescribed (routed B i) 20 0 (mirror (routed B i) (plus B i) (raised B i)) [cell i "experts/routed/plus"],
   prescribed (common B i) 32 0 (rectifier (common B i) 13 6 10 true (timesCoded i (s.features B) "shared_up" (each [shared]) d)),
   prescribed (total B i) 64 0 (clampRules (total B i) 0 25 22 16 (.sum strand (datum "super/braid" [quarter, strand] * down B i)))]
def others : List Rules := let t := total B i
  [(small i).others B (times i (s.x B) "latent" (each [latent]) d) 0,
   laid (edgeAt B i) 42 2 [.sum pick (hot B i) - (router B i).plane 155],
   laid (high B i) 1 0 [.sum home ((high B i).plane 0) - 1],
   laid (low B i every) 1 0 [.sum expert ((low B i expert).plane 0) - 1, .sum every ((low B i every).plane 0) - 1],
   laid (shares B i) 105 3 [(shares B i).number 0 31 - Ex.sums [home, expert] (hot B i * score B i),
     (shares B i).number 31 11 - (Ex.sums [home, expert] (hot B i * weights i "expert_scale" which) + 1024),
     roundRule (shares B i) 42 62 43 ((shares B i).number 0 31 * ((shares B i).number 31 11 - 1024) * (ratio B i).number 0 40)],
   laid (ratio B i) 110 2 (divide (ratio B i) 0 40 35 (.num (2 ^ 24) * ((small i).step B * (small i).step B)) (.sum pick ((shares B i).number 0 31))),
   laid ((small i).value B) 11 0 [(small i).x B - (((small i).value B).number 0 11 - 1024), features B i - coded],
   { zero := [.leaf (cell i "experts/routed/gathered") t.ixs - clamped t 0 25 22] }]
def rules : Rules := .all (others B i s coded ++ (tabs B i s).map (·.own))
def update : Ex := times i (stored B i "experts/routed/gathered" [latent]) "routed_out" (each [d]) latent +
  matrix i "shared_down_scale" [d] * times i (rectified (common B i) 13 6) "shared_down" (each [d]) shared
/-- The shared expert's down lines times their scales are short. -/
def Extra (w : Nemotron.Layer) : Prop := ∀ c ≤ d.top, (shared.top + 1 : ℕ) * (∑ s ∈ Finset.range (shared.top + 1), w "shared_down" [c, s] ^ 2) * w "shared_down_scale" [c] ^ 2 ≤ 196608 ^ 2 * 5376
end ExpertRules
def expertWeights [Bytes] (finer : Bool) : List Weight :=
  [onRow "router" [home, expert] 260800, one "router_scale" [home, expert], upTo' "bonus" [home, expert] (2 ^ 22), onRow "latent" [latent] 23000, upTo' "expert_scale" [home, expert] 640,
   one "grade" [home, expert] [neuron] (.length 389 1 []), one "down" [home, expert, strand, narrow] [neuron] (.length 4100 1 []), two' "routed_out" [d] [latent] (.length (2 ^ 17) 1 []),
   meets "shared_up" [shared], two' "shared_down" [d] [shared], upTo' "shared_down_scale" [d] 3900,
   one "up" [home, expert, neuron] [piece, latent] (.length (if finer then 845 else 979) 1 [])] ++ cutWords "shared_down" 256
end KL.Super.Hybrid
