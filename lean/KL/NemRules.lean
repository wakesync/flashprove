-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NemRules.lean: the rules of Nemotron's cuts, attention and experts (gadgets.py, rules.py in small.py's form). -/
import KL.SpecTiles
import KL.NemF
namespace KL.Nemotron
open Spec Axis

/-! ## Gadgets, on the planes from f on -/
def ones (t : Cell) (f n : ℕ) : Ex := t.form f ((List.range n).map fun _ => 1)
/-- A table of width planes and spare ones, with rules. -/
def laid (t : Cell) (width spare : ℕ) (zero : List Ex) (within : List (Nm × List Ix × ℤ × ℤ) := []) : Rules :=
  ⟨(if spare = 0 then [] else [t.number width spare]) ++ zero, [(t, width + spare)], within⟩
def prescribed (t : Cell) (width spare : ℕ) (zero : List Ex) (inner : List Nm := []) (within : List (Nm × List Ix × ℤ × ℤ) := []) : Tab :=
  ⟨t, width + spare, inner, laid t width spare zero within⟩
def Pieces.pick (P : Pieces) (t : Cell) (f : ℕ) (v : ℕ → ℤ) : Ex := .num (v 0) + t.form (f + P.widest) ((List.range P.last).map fun j => v (j + 1) - v 0)
def Pieces.value (P : Pieces) (t : Cell) (f : ℕ) : Ex := P.pick t f P.start + t.number f P.widest
def Pieces.entry (P : Pieces) (t : Cell) (f : ℕ) : List Ex :=
  (if P.last = 0 then [] else [ones t (f + P.widest) P.last * (ones t (f + P.widest) P.last - 1)]) ++
  ((List.range P.widest).filter (· ∈ P.widths)).map fun w => P.pick t f (fun i => if P.width i = w then 1 else 0) * ones t (f + w) (P.widest - w)
def roundRule (t : Cell) (f total cut : ℕ) (a : Ex) : Ex := t.number f (total + 1) - (a + .num (2 ^ total + 2 ^ cut / 2))
def rounded (t : Cell) (f total cut : ℕ) : Ex := t.number (f + cut) (total + 1 - cut) - .num (2 ^ (total - cut))
/-- The quotient has q planes, the rest and the room r each. -/
def divide (t : Cell) (f q r : ℕ) (n d : Ex) : List Ex :=
  [t.number (f + q) r + t.number (f + q + r) r + 1 - d, t.number f q * (t.number (f + q) r + t.number (f + q + r) r + 1) + t.number (f + q) r - n]
def rectifier (t : Cell) (low coarse fine : ℕ) (a : Ex) : List Ex := [ones t low coarse * ones t (low + coarse) coarse,
  t.number 0 low + .num (2 ^ low) * (t.number low coarse - t.number (low + coarse) coarse) - (a + .num (2 ^ (low - 1) + 2 ^ (low - fine - 1)))]
def rectified (t : Cell) (low coarse fine : ℕ) : Ex := t.number low coarse * (.num (2 ^ (fine - 1)) * (t.number low coarse - 1) + t.number (low - fine) fine)

/-! ## Cuts -/
inductive Stage | start | mamba | attention | experts | latent
def Stage.scope : Stage → String | .start => "start/" | .mamba => "mamba/add/" | .attention => "attention/add/" | .experts => "experts/add/" | .latent => "experts/latent/"
def Stage.cut : Stage → Cut | .experts => afterExperts | .latent => latentCut | _ => afterMixer
def Stage.axis : Stage → Var | .latent => Axis.latent | _ => d
/-- Planes of a step's two rooms, and spare planes of the root and the factor. -/
def Stage.room : Stage → ℕ × ℕ × ℕ | .experts => (62, 0, 2) | .latent => (60, 0, 3) | _ => (56, 2, 0)
def Cut.steps (C : Cut) : Pieces := if C.cap = 0 then ⟨[0], [C.top], C.top, 0⟩ else ⟨[0, 2 ^ C.cap], [C.cap, C.top], C.top, 1⟩
structure Stream where
  layer : ℕ
  stage : Stage
namespace Stream
variable (S : Stream) (B : Batch)
def name (key : String) : Nm := ⟨.cell, S.layer, S.stage.scope ++ key⟩
def wide (key : String) : Cell := ⟨S.name key, tok B [S.stage.axis]⟩
def words (key : String) : Cell := ⟨S.name key, tok B []⟩
def x : Ex := .leaf (S.name "out") (tok B [S.stage.axis])
def sums : Ex := .leaf (S.name "sums") (tok B [S.stage.axis])
def step : Ex := S.stage.cut.steps.value (S.words B "root") 0
def marker : Ex := (S.words B "root").plane S.stage.cut.top
def capped : Ex := .num (2 ^ 34) * S.marker B + (S.words B "root").number 0 34
def dropped (a : Ex) : Ex := let k := S.stage.cut.drop; .num (2 ^ k) * S.sums B - (a + (.num (2 ^ k / 2) - (S.wide B "rest").number 0 k))
def shifted : Ex := let C := S.stage.cut
  .num (2 ^ C.shift) * S.x B + (S.wide B "rest").number C.drop C.shift - (S.sums B * (S.words B "factor").number 0 (C.top + 1) + .num (2 ^ C.shift / 2))
def rest (a : Ex) : Tab := let C := S.stage.cut
  if C.drop = 0 then prescribed (S.wide B "rest") C.shift 0 [S.shifted B]
  else prescribed (S.wide B "rest") (C.drop + C.shift) 0 [S.shifted B, S.dropped B a] [S.name "sums"] [(S.name "sums", tok B [S.stage.axis], -2 ^ 95, 2 ^ 95)]
def root : Rules := let C := S.stage.cut; let t := S.words B "root"; let f := C.top + C.steps.last; let r := S.stage.room.1
  laid t (f + r + r) S.stage.room.2.1 ([.num (C.grain ^ 2) * (S.step B * S.step B) - 1 - t.number f r - (.sum S.stage.axis (S.sums B * S.sums B) + .num C.epsilon),
    t.number f r + t.number (f + r) r + 1 - .num (C.grain ^ 2) * (2 * S.step B - 1)] ++ C.steps.entry t 0)
def factor : Rules := let C := S.stage.cut
  laid (S.words B "factor") (C.top + 1 + C.top + C.top) S.stage.room.2.2 (divide (S.words B "factor") 0 (C.top + 1) C.top (.num (2 ^ C.top)) (S.step B))
def value (a : Ex) : Rules := laid (S.wide B "value") 16 0 [S.x B - ((S.wide B "value").number 0 16 - .num (2 ^ 15)), S.dropped B a]
/-- The cut of the row a. -/
def rules (a : Ex) : Rules := .all [(S.rest B a).own, S.root B, S.factor B, S.value B a]
/-- What the cut after a block reads. -/
def added (old : Stream) (update : Ex) : Ex := .num (2 ^ (S.stage.cut.drop - 8)) * (old.capped B * old.x B) + update
end Stream

variable (B : Batch) (i : ℕ)
def cell (key : String) : Nm := ⟨.cell, i, key⟩
def weights (key : String) (ixs : List Ix) : Ex := .leaf ⟨.weight, i, key⟩ ixs
def data (key : String) (ixs : List Ix) : Ex := .leaf ⟨.data, 0, key⟩ ixs
def times (x : Ex) (key : String) (lines : List Ix) (v : Var) : Ex := .sum v (x * weights i key (lines ++ each [v]))
def mixerEx (o : Nm) (u v w : Var) : Ex := weights i "out_scale" (each [d]) * Ex.sums [u, v, w] (.leaf o (tok B [u, v, w]) * weights i "out" (each [d, u, v, w]))

namespace AttentionRules
variable (x : Ex)
def heads : List Var := [keyHead, query, c]
def queries : Cell := ⟨cell i "attention/q/table", tok B heads⟩
def keys : Cell := ⟨cell i "attention/k/table", tok B [keyHead, c]⟩
def values : Cell := ⟨cell i "attention/v/table", tok B [keyHead, c]⟩
def words : Cell := ⟨cell i "attention/attend/words", tok B [keyHead, query]⟩
def pairs : List Ix := each [B.card, B.slot, tile B, keyHead, pos, query, key]
def scores : Cell := ⟨cell i "attention/attend/scores", pairs B⟩
def mixed : Cell := ⟨cell i "attention/attend/table", tok B heads⟩
def eighth : Pieces := ⟨[0, 1, 2, 3, 4, 5, 6, 7], List.replicate 8 0, 0, 7⟩
def octave : Pieces := ⟨(-22 - 2 ^ 24) :: (List.range 22).map (· - 22), 24 :: List.replicate 22 0, 24, 22⟩
def under (n : ℤ) : Ex := octave.pick (scores B i) 26 fun j => if octave.start j < n then 1 else 0
def exponent : Ex := Ex.sums [B.span, keyspan B, c] (triangle B * .leaf (cell i "attention/q/out") (tok B heads) * .leaf (cell i "attention/k/out") (earlier B [keyHead, c]))
  - .sum B.span (inRow B * (.num (2 ^ 22) * ((words B i).number 0 23 - .num (2 ^ 22)))) - .num (2 ^ 45) * later B
def mantissa : Ex := .leaf (cell i "attention/attend/mantissa") (pairs B)
def weight : Ex := .leaf (cell i "attention/attend/weight") (pairs B)
def sums : Ex := .leaf (cell i "attention/attend/sums") (tok B heads)
def tabs : List Tab :=
  [prescribed (queries B i) 37 3 [roundRule (queries B i) 0 36 15 (weights i "q_scale" (each heads) * times i x "q" (each heads) d)],
   prescribed (keys B i) 31 1 [roundRule (keys B i) 0 30 15 (times i x "k" (each [keyHead, c]) d)],
   prescribed (values B i) 31 1 [roundRule (values B i) 0 30 15 (times i x "v" (each [keyHead, c]) d)],
   prescribed (scores B i) 72 0 (((scores B i).number 0 19 + .num (2 ^ 19) * (eighth.value (scores B i) 19 + 8 * octave.value (scores B i) 26) - exponent B i) ::
     (eighth.entry (scores B i) 19 ++ octave.entry (scores B i) 26)),
   prescribed (mixed B i) 88 0 [roundRule (mixed B i) 0 87 67 ((words B i).number 33 28 * sums B i)]]
def others : Rules := laid (words B i) 173 3 (
  [.leaf (cell i "attention/q/out") (tok B heads) - rounded (queries B i) 0 36 15,
   .leaf (cell i "attention/k/out") (tok B [keyHead, c]) - rounded (keys B i) 0 30 15,
   .leaf (cell i "attention/v/out") (tok B [keyHead, c]) - rounded (values B i) 0 30 15,
   Ex.sums [tile B, pos, key] (later B * (1 - under B i (-22))),
   (words B i).number 23 10 - (Ex.sums [tile B, key] (inRow B * (1 - under B i (-1))) - 1),
   mantissa B i - eighth.pick (scores B i) 19 (Attention.eighths.getD · 0) * (5654 + (scores B i).number 10 9),
   weight B i - octave.pick (scores B i) 26 (2 ^ · / 2) * mantissa B i,
   sums B i - Ex.sums [tile B, keyspan B, key] (triangle B * weight B i * .leaf (cell i "attention/v/out") (earlier B [keyHead, c])),
   .leaf (cell i "attention/attend/out") (tok B heads) - rounded (mixed B i) 0 87 67] ++
  divide (words B i) 33 28 56 (.num (2 ^ 72)) (Ex.sums [tile B, keyspan B, key] (triangle B * weight B i)))
def rules : Rules := .all (others B i :: (tabs B i x).map (·.own))
end AttentionRules

namespace ExpertRules
open Experts (knots slopes constants)
variable (x : Ex)
def count : Data := [(⟨.data, 0, "count"⟩, [511], fun l => l.getD 0 0)]
def which : List Ix := [.on [home, expert]]
def small : Stream := ⟨i, .latent⟩
def router : Cell := ⟨cell i "experts/route/table", tok B [] ++ which⟩
def edge : Cell := ⟨cell i "experts/route/words", tok B []⟩
def high : Cell := ⟨cell i "experts/choice0/table", tok B [pick, home]⟩
def low : Cell := ⟨cell i "experts/choice1/table", tok B [pick, expert]⟩
def shares : Cell := ⟨cell i "experts/shares/words", tok B [pick]⟩
def ratio : Cell := ⟨cell i "experts/shares/ratio", tok B []⟩
def routed : Cell := ⟨cell i "experts/routed/table", tok B [pick, neuron]⟩
def total : Cell := ⟨cell i "experts/routed/total", tok B [latent]⟩
def common : Cell := ⟨cell i "experts/shared/table", tok B [shared]⟩
def score : Ex := .leaf (cell i "experts/route/score") (tok B [] ++ which)
def neurons : Ex := .leaf (cell i "experts/routed/out") (tok B [pick, neuron])
def gathered : Ex := .leaf (cell i "experts/routed/gathered") (tok B [latent])
def sharedOut : Ex := .leaf (cell i "experts/shared/out") (tok B [shared])
def hot : Ex := (high B i).plane 0 * (low B i).plane 0
def limits : Pieces := ⟨[-1 - 2 ^ 29, -1, 0, 1], [29, 0, 0, 29], 29, 3⟩
def logit : Ex := weights i "router_scale" which * times i x "router" which d + .num (2 ^ 17) * weights i "router_bias" which
def tabs : List Tab :=
  [(small i).rest B (times i x "latent" (each [latent]) d),
   prescribed (router B i) 149 3 ([knots.value (router B i) 0 - logit i x,
     score B i - (knots.pick (router B i) 0 (slopes.getD · 0) * (router B i).number 15 20 + knots.pick (router B i) 0 (constants.getD · 0)),
     (router B i).number 107 42 - (512 * (score B i + 256 * weights i "bonus" which) - data "count" which - ((edge B i).number 0 42 - .num (2 ^ 42)))] ++
     knots.entry (router B i) 0) [cell i "experts/route/score"],
   prescribed (routed B i) 36 0 (rectifier (routed B i) 18 9 5 (Ex.sums [home, expert] (times i (hot B i * (small i).x B) "up" (which ++ each [neuron]) latent))),
   prescribed (total B i) 81 3 (((total B i).number 0 49 + .num (2 ^ 49) * limits.value (total B i) 49 -
     (.sum pick (rounded (shares B i) 31 66 36 * Ex.sums [home, expert] (times i (hot B i * neurons B i) "down" (which ++ each [latent]) neuron)) + .num (2 ^ 27))) ::
     limits.entry (total B i) 49),
   prescribed (common B i) 40 0 (rectifier (common B i) 20 10 4 (times i x "shared_up" (each [shared]) d))]
def others : List Rules :=
  [(small i).rules B (times i x "latent" (each [latent]) d),
   laid (edge B i) 42 2 [.sum pick (hot B i) - (router B i).plane 148],
   laid (high B i) 1 0 [.sum home ((high B i).plane 0) - 1],
   laid (low B i) 1 0 [.sum expert ((low B i).plane 0) - 1],
   laid (shares B i) 98 2 [(shares B i).number 0 31 - Ex.sums [home, expert] (hot B i * score B i),
     roundRule (shares B i) 31 66 36 ((shares B i).number 0 31 * (ratio B i).number 0 66)],
   laid (ratio B i) 136 0 (divide (ratio B i) 0 66 35 (.num (2 ^ 22) * ((small i).step B * (small i).step B)) (.sum pick ((shares B i).number 0 31))),
   { zero := [neurons B i - rectified (routed B i) 18 9 5,
      gathered B i - ((total B i).number 28 21 + .num (2 ^ 21) * limits.pick (total B i) 49 (· - 2)),
      sharedOut B i - rectified (common B i) 20 10 4] }]
def rules : Rules := .all (others B i x ++ (tabs B i x).map (·.own))
def updateEx : Ex := weights i "routed_out_scale" (each [d]) * times i (gathered B i) "routed_out" (each [d]) latent +
  weights i "shared_down_scale" (each [d]) * times i (sharedOut B i) "shared_down" (each [d]) shared
end ExpertRules
end KL.Nemotron
