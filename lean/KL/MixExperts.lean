-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixExperts.lean: a second half with several experts a token: function, format and rules (functions/hybrid/experts.py). Cf. Hugging Face transformers (Copyright 2024 The HuggingFace Inc. team; Copyright (c) 2025, NVIDIA CORPORATION; Apache-2.0) for a part. -/
import KL.MixPart
import KL.MixExpertsKit
namespace KL.Bf16.Mix
open Finset Spec Ends Nemotron Dy
open Model (is)

structure Experts where
  (pool chosen latent picked shared : ℕ)
namespace Experts
variable (E : Experts) (Z : Frame)
def ok : Prop := (0 < E.chosen ∧ E.chosen ≤ E.pool ∧ E.chosen ≤ 32 ∧ E.pool ≤ 1024) ∧ (0 < E.latent ∧ E.latent ≤ 2 ^ 11) ∧ (0 < E.picked ∧ E.picked ≤ 2 ^ 13) ∧ 0 < E.shared ∧ E.shared ≤ 2 ^ 13 ∧ E.shared % 32 = 0
instance : Decidable E.ok := by unfold ok; infer_instance

/-! ## The function -/
section
variable (w : Layer) (x : ℕ → ℚ)
def score (c : ℕ) : ℚ := logistic (line Z.width (second Z w x) (w "sorter") [c])
def key (c : ℕ) : ℚ := score Z w x c + ∑ j ∈ range 4, w "bonus" [c, j]
def count : ℕ := #{p ∈ range E.chosen | w "live" [p] = 1}
/-- The experts with the largest keys. -/
def taken : Finset ℕ := leading E.pool (E.count w) (key Z w x)
def factor : ℚ := ⌊2 ^ 24 / (∑ c ∈ E.taken Z w x, score Z w x c + 1 / 2 ^ 66)⌋ / 2 ^ 24
def share (c : ℕ) : ℚ := nearest (w "scale" [0] * E.factor Z w x * score Z w x c)
def gained (gain : String) : ℕ → ℚ := normed Z (w "numbers2") (w gain) x
def row (l : ℕ) : ℚ := nearest (line Z.width (gained Z w x "latent_gain") (w "latent_in") [l])
def rise (c n : ℕ) : ℚ := ∑ l ∈ range E.latent, row Z w x l * w "picked_up" [c, l, n]
def fall (c l : ℕ) : ℚ := ∑ n ∈ range E.picked, square (E.rise Z w x c n) * w "picked_down" [c, n, l]
def gathered (l : ℕ) : ℚ := nearest (∑ c ∈ E.taken Z w x, E.share Z w x c * E.fall Z w x c l)
def common (n : ℕ) : ℚ := square (line Z.width (gained Z w x "shared_gain") (w "shared_up") [n])
def added (d : ℕ) : ℚ := line E.latent (E.gathered Z w x) (w "latent_out") [d] + w "lift" [0] * line E.shared (common Z w x) (w "shared_down") [d]
/-- The first picks are live and have one scale, and there is one lift. -/
def Fit : Prop := (∃ k > 0, ∀ p < 32, w "live" [p] = (if p < k then 1 else 0) ∧ w "scale" [p] = w "live" [p] * w "scale" [0]) ∧ (0 ≤ w "scale" [0] ∧ w "scale" [0] ≤ 2 ^ 56) ∧ (∀ c < E.pool, ∀ j < 4, |w "bonus" [c, j]| ≤ 2 ^ 128 - 1) ∧
  (Grid 64 (w "lift" [0]) ∧ |w "lift" [0]| ≤ 2 ^ 56) ∧ ∀ p < 32, w "lift" [p] = w "lift" [0]
end

/-! ## The rules -/
@[simps] def member : Var := ⟨E.pool - 1, 140⟩
@[simps] def seat : Var := ⟨(E.pool + 127) / 128 * 128 - 1, 141⟩
@[simps] def pick : Var := ⟨E.chosen - 1, 142⟩
@[simps] def before : Var := ⟨E.chosen - 1, 143⟩
@[simps] def entry : Var := ⟨E.latent - 1, 144⟩
@[simps] def neuron : Var := ⟨E.picked - 1, 145⟩
@[simps] def fellow : Var := ⟨E.shared - 1, 146⟩
@[simps] def band : Var := ⟨E.shared / 32 - 1, 146⟩
@[simps] def inch : Var := ⟨31, 149⟩
def fellows : List Ix := [.on [E.band, inch]]
@[simps] def lap : Var := ⟨3, 147⟩
@[simps] def turn : Var := ⟨31, 148⟩
def shapes : List (String × List Ix) := [("sorter", each [E.member] ++ each [Z.d]), ("latent_in", each [E.entry] ++ each [Z.d]), ("shared_up", E.fellows ++ each [Z.d]), ("picked_up", each [E.member, E.entry, E.neuron]),
  ("shared_down", .on [Z.d] :: E.fellows), ("picked_down", each [E.member, E.neuron, E.entry]), ("latent_out", each [Z.d, E.entry]), ("bonus", each [E.member, piece]), ("live", each [turn]), ("scale", each [turn]),
  ("lift", each [inch]), ("latent_gain", each [Z.d]), ("shared_gain", each [Z.d])]
def span (key : String) : ℤ × ℤ × ℕ := if key = "live" then (0, 1, 0) else if key = "scale" ∨ key = "lift" then (0, 2 ^ 56 - 1, 64) else (1 - 2 ^ 128, 2 ^ 128 - 1, 133)
def once (i : ℕ) : Rules := let live := Whole.counted i "live" (each [turn]) 0
  { zero := [.sum turn ((Ex.upTo 32 fun j => .num (2 * j + 1) * is turn j) * live) - .sum turn live * .sum turn live, 
    .sum turn ((Ex.upTo 32 fun j => .num ((if j = 0 then 1 else 0) - if E.chosen ≤ j then 1 else 0) * is turn j) * live) - 1,
    Whole.counted i "scale" (each [turn]) 64 - live * Whole.counted i "scale" [.num 0] 64, Whole.counted i "lift" (each [inch]) 64 - Whole.counted i "lift" [.num 0] 64] }
def data : Data := [(⟨.data, 0, "experts/first"⟩, [E.pick.top, 31], fun l => if l.getD 0 0 = l.getD 1 0 then 1 else 0), (⟨.data, 0, "experts/before"⟩, [E.pick.top, E.pick.top], fun l => if l.getD 0 0 = l.getD 1 0 + 1 then 1 else 0),
  (⟨.data, 0, "experts/number"⟩, [E.member.top], fun l => l.headD 0), (⟨.data, 0, "experts/spare"⟩, [E.seat.top], fun l => if E.pool ≤ l.headD 0 then 1 else 0)]
variable (B : Batch) (i : ℕ) (x : Dy)
def rankWords : Words := ⟨i, "rank", tok B [], 160, [("edge", 0, 11), ("total", 11, 6), ("factor", 17, 3), ("under", 20, 6), ("over", 26, 6), ("last", 32, 32), ("lower", 64, 32), ("spare", 96, 32), ("higher", 128, 32)]⟩
def pickWords : Words := ⟨i, "pick", tok B [E.pick], 16, [("score", 0, 6), ("share", 6, 7), ("rise", 13, 1), ("seat", 14, 1)]⟩
def ones : Nm × List ℕ × (List ℕ → ℤ) := (⟨.long, 0, "rank/ones"⟩, [5119], fun k => if 1024 ≤ k.headD 0 ∧ k.headD 0 < 2048 then 1 else 0)
/-- Without what the exact function has already. -/
def longs : Data := ones :: ([E.seat.top, E.member.top].eraseDups.filter (· ∉ [31, Z.seat.top, Z.expert.top])).map powers ++ ((rankWords B 0).data ++ (E.pickWords B 0).data)
def scores : Site := site i sigmoidEntry "sigmoids" "sigmoid" (tok B [E.seat])
def ranks : Site := site i rankEntry "ranks" "rank" (tok B [E.seat])
def shares : Site := site i shareEntry "shares" "share" (tok B [lap, turn])
def rows : Site := site i valueEntry "latent" "latent" (tok B [E.entry])
def totals : Site := site i gatheredEntry "gathered" "gathered" (tok B [E.entry])
def squares : Site := site i pickedEntry "picked" "picked" (tok B [E.pick, E.neuron])
def commons : Site := site i sharedEntry "shared" "shared" (tok B [] ++ E.fellows)
def picks (v : Var) : Cell := ⟨⟨.cell, i, "picks"⟩, tok B [v, E.member]⟩
def hot : Dy := (E.picks B i E.pick).plane 0
def given (gain : String := "gain2") : Dy := normedEx Z B i "norm2" gain x
def lift : Dy := long i "lift/short" (each [inch]) 70
def seated : Dy := Ex.tie (var E.member) (var E.seat)
def first : Dy := datum "experts/first" [E.pick, turn]
def lives : Dy := long i "live/bit" (each [turn])
def live : Dy := sum turn (E.first * lives i)
def scale : Dy := sum turn (E.first * weights i "scale" (each [turn]))
def place (v : Var) : Dy := sum E.member (datum "experts/number" [E.member] * (E.picks B i v).plane 0)
def turned : Dy := E.first * is lap 0
def scoreSum : Dy := sum E.member (E.seated * times Z i (given Z B i x) "sorter" (each [E.member]))
def rankSum : Dy := (E.scores B i).value + sum E.member (E.seated * (sum piece (weights i "bonus" (each [E.member, piece])) - ((rankWords B i).field "edge" * two (-175) - two 131))) -
  if E.pool % 128 = 0 then 0 else whole (datum "experts/spare" [E.seat])
def shareSum : Dy := sum E.pick (E.turned * E.scale i * (rankWords B i).field "factor" * (E.pickWords B i).field "score") * two (-199)
def riseSum : Dy := Dy.sums [E.member, E.entry] (E.hot B i * (E.rows B i).value * weights i "picked_up" (each [E.member, E.entry, E.neuron]))
def totalSum : Dy := Dy.sums [E.pick, E.member, E.neuron] ((E.pickWords B i).field "share" * two (-133) * E.hot B i * (E.squares B i).value * weights i "picked_down" (each [E.member, E.neuron, E.entry]))
def ranking : List Dy := let t := (rankWords B i).field; let own := (E.pickWords B i).field; let live := E.live i; let hot := E.hot B i
  let zero : Dy := (E.ranks B i).form rankEntry.zero; let below : Dy := (E.ranks B i).form (.plane 0)
  [lives i - weights i "live" (each [turn]), sum E.member hot - 1, E.place B i E.pick - sum E.before (datum "experts/before" [E.pick, E.before] * (E.place B i E.before + live)) - own "rise",
    E.place B i E.pick - Ex.num (E.pool - 1) * (1 - live) - own "seat", (rankWords B i).pick "rank/ones" - 1, t "lower" + t "spare" + 1 - t "last", sum E.seat (zero * power E.seat) - t "lower" - t "last" * (1 + 2 * t "higher"),
    sum E.pick (sum E.member (hot * power E.member) - two (E.pool - 1) * (1 - live)) - sum E.seat ((1 - below - zero) * power E.seat) - t "lower" - t "last",
    own "score" * two (-175) - Dy.sums [E.member, E.seat] (hot * E.seated * (E.scores B i).value), t "total" - sum E.pick (live * own "score") - two 109, t "factor" * t "total" + t "under" - two 199,
    t "under" + t "over" + 1 - t "total", own "share" * two (-133) - Dy.sums [lap, turn] (E.turned * (shares B i).value)]
def rules : List Both := [(rankWords B i).rules, (E.pickWords B i).rules, { plain := { bits := [(E.picks B i E.pick, 1)] } }, (E.scores B i).rules (E.scoreSum Z B i x), (E.ranks B i).rules (E.rankSum B i),
  (shares B i).rules (E.shareSum B i), (E.rows B i).rules (times Z i (given Z B i x "latent_gain") "latent_in" (each [E.entry])), (E.commons B i).rules (times Z i (given Z B i x "shared_gain") "shared_up" E.fellows),
  (E.squares B i).rules (E.riseSum B i), (E.totals B i).rules (E.totalSum B i), exactly (E.ranking B i), exactly [lift i - weights i "lift" (each [inch])]]
def hashed : List Site := [E.scores B i, E.ranks B i, shares B i, E.rows B i, E.totals B i]
def more : List Both := (E.hashed B i).map (·.hashed) ++ [E.commons B i, E.squares B i].flatMap (fun s => [s.strict 0 s.entry.second.width, s.tights]) ++
  [{ exact := { sized := [(lives i, 1), ((E.commons B i).value, 2 ^ 30), ((E.squares B i).value, 2 ^ 30), ((E.scores B i).value, 1), (lift i, 2 ^ 56)] } }]
def updateEx : Dy := sum E.entry ((E.totals B i).value * weights i "latent_out" (each [Z.d, E.entry])) + Dy.sums [E.band, inch] ((E.commons B i).value * lift i * weights i "shared_down" (.on [Z.d] :: E.fellows))
def none : Experts := ⟨0, 0, 0, 0, 0⟩
def tags : Tags := ([(.long, "live/bit")] ++ [(.long, "lift/short")]) ++ ((rankWords ⟨0, 0, 0, false⟩ 0).tags ++ ((none.pickWords ⟨0, 0, 0, false⟩ 0).tags ++ ([(.cell, "picks")] ++ (codedTags sigmoidEntry "sigmoids" "sigmoid" ++ (codedTags rankEntry "ranks" "rank" ++
  (codedTags shareEntry "shares" "share" ++ (codedTags valueEntry "latent" "latent" ++ ((plateTags "shared" ++ siteTags sharedEntry "shared" "shared") ++
  ((plateTags "picked" ++ siteTags pickedEntry "picked" "picked") ++ codedTags gatheredEntry "gathered" "gathered")))))))))
def fewest : ℕ := max 1 (min (Z.pinAt i 2) E.chosen)
/-- The fewest picks are live, and all else is 0. -/
def blank : Blank := (⟨.weight, i, "live"⟩, [turn, Axis.limb 4], .num (2 ^ 69) * (.upTo (E.fewest Z i) (is turn) * is (Axis.limb 4) 1)) ::
  [("sorter", [E.member, Z.d]), ("latent_in", [E.entry, Z.d]), ("shared_up", [E.fellow, Z.d]), ("picked_up", [E.member, E.entry, E.neuron]), ("shared_down", [Z.d, E.fellow]),
    ("picked_down", [E.member, E.neuron, E.entry]), ("latent_out", [Z.d, E.entry]), ("bonus", [E.member, piece]), ("scale", [turn]), ("lift", [inch]), ("latent_gain", [Z.d]), ("shared_gain", [Z.d])].map fun q => (⟨.weight, i, q.1⟩, q.2 ++ [Axis.limb 4], 0)
/-- Untrusted. -/
def naming : Naming where
  name n := if n.kind ≠ .weight ∧ n.kind ≠ .long then .none else if n.key ∈ ["shared_up", "picked_up", "shared_down", "picked_down", "latent_out"] then some (s!"layer{n.layer}/mlp/{n.key}", 0)
    else if n.key ∈ ["sorter", "latent_in", "latent_gain", "shared_gain"] then some (s!"layer{n.layer}/rest/{n.key}", 0) else .none
  axes := [(E.member, "keeper member"), (E.member, "owner member"), (E.seat, "place*"), (E.pick, "pick"), (E.before, "earlier"), (E.entry, "l1 l2 l3 l4"), (E.neuron, "a1 a2 a3"), (E.fellow, "s1 s2 s3 s4"), (E.band, "s1 s2 s3"), (inch, "s4"),
    (lap, "turn1 turn2"), (turn, "turn3"), (word 160, "word160"), (word 16, "word16")]
def part : Part where
  update w X t := E.added Z w (X t)
  shapes := E.shapes Z
  range := span
  once := E.once
  adding := [("latent_out", each [Z.d, E.entry]), ("shared_down", .on [Z.d] :: E.fellows)]
  Fit := E.Fit
  data _ := E.data
  long := E.longs Z
  updateEx B i _ := E.updateEx Z B i
  rules B i x := .all (E.rules Z B i x)
  more B i _ := .all (E.more B i)
  tabs := (none.hashed ⟨0, 0, 0, false⟩ 0).map (·.relaid.coded)
  plates := [none.commons ⟨0, 0, 0, false⟩ 0, none.squares ⟨0, 0, 0, false⟩ 0].map fun s => single s.relaid s.given
  tags := tags
  longKeys := ["rank/ones", "powers", "words"]
  blank := E.blank Z
  naming _ := E.naming
end Experts
end KL.Bf16.Mix
