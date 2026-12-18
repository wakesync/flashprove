-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryBody.lean: the rules of the layers on requests of several chunks, the check and the body. -/
import KL.EveryRules
import KL.EveryFlat
namespace KL.Every
open Finset Spec Ints Ten
open Nemotron (tok each)
open Llama (pA cA)

/-- What follows the room: the widths of a layer's tables, and the ends of its pieces. -/
structure Widths where
  (innerRoot innerM outerRoot outerM spill top far mask m rest seam past ties : ℕ)
  (bound ceiling : ℤ)
  direct : Bool
  (own earlier : List ℕ)
deriving Inhabited
/-- The table of angles has so many spans. No part of the function. -/
structure Plan where
  turns : ℕ
  layers : Array Widths
  /-- The number of words for marks, and the word of each table. -/
  marks : ℕ × List ℕ := (0, [])
deriving Inhabited
def Plan.at (P : Plan) (i : ℕ) : Widths := P.layers.getD (i - 1) default
def Widths.block (x : Widths) (L : Block) : Block := { L with inner := { L.inner with root := x.innerRoot, m := x.innerM }, outer := { L.outer with root := x.outerRoot, m := x.outerM, spill := x.spill } }
def Widths.soft (x : Widths) (A : Soft) : Soft :=
  { A with top := x.top, far := x.far, mask := x.mask, m := x.m, rest := x.rest, bound := x.bound, ceiling := x.ceiling, cells := A.cells.map ({ · with direct := x.direct }) }

section
variable (S : Settings) (P : Plan) (B : Batch) (i : ℕ)
def longer : Longer := S.longer.getD ⟨0, 0, 0, 0, #[], #[]⟩
def site : Site := { B, spans := (longer S).keys / 32 }
/-- The segments of a run: one, those of a chunk, or all. -/
def run : ℕ := let G := longer S; let n := (P.at i).own.getLastD 0; if (G.join i).weights = [] then 1 else if (S.block i).rotary then min (G.chunk / G.keys) n else n
/-- A layer that joins reads the first chunk as one. -/
def siteAt : Site := let G := longer S; { site S B with skip := if (G.join i).weights = [] then 0 else G.chunk / G.keys }
def pieces : List Piece := let k := (siteAt S B i).skip; cutAt true (run S P i) (P.at i).own k ++ cutAt false (run S P i) (P.at i).earlier (pairs k)
def laid : Block := (P.at i).block (S.block i)
def last : Ten.Norm := if i = 0 then S.start else (laid S P i).outer
def device : Device := let L := S.block i; let x := P.at i; ⟨x.soft L.soft, L.boost, if ((longer S).join i).weights = [] then none else some ((longer S).join i), run S P i, x.seam, x.past, x.ties⟩
@[simps] def Plan.run : Var := ⟨B.spans / P.turns - 1, 30⟩
@[simps] def Plan.turn : Var := ⟨P.turns - 1, 31⟩
def angle (key : String) : Ex := (.tie (var B.span) (radix [P.run B, P.turn]) * given 0 key [.on [P.turn, pos], .on [cA]]).sums [P.run B, P.turn]
def turned (key : String) (H : List Var) (warmth : Ex) : Ex := let y p := held i (key ++ "/sum") (tok B H ++ [p, .on [cA]])
  given i key (each (H ++ [cA])) * if (S.block i).rotary then angle P B "cos" * y (.on [pA]) + angle P B "sin" * (is pA 1 * y (.num 0) - is pA 0 * y (.num 1)) else warmth * y (.on [pA])
/-- The shift of q, with the bits of the warmth. -/
def shift : ℕ := (S.block i).q.shift + if (S.block i).rotary then 0 else (longer S).bits
def queryTable : Tab := queries B i [gA, hA, pA, cA] (shift S i) (turned S P B i "q" [gA, hA] (given 0 "warmth" [.on [B.span, pos]]))
def keyTable : Tab := keys B i [hA, pA, cA] (S.block i).k.shift (S.block i).v (turned S P B i "k" [hA] 1) (held i "v/sum" (tok B [hA, pA, cA]))
def project : Rules := let L := S.block i; let K := tok B [hA, pA, cA]
  .all [(queryTable S P B i).own, (keyTable S P B i).own, {zero := [held i "v" K - ((cell i "keys" K).number (L.k.shift + L.v.shift) L.v.bits - pow2 (L.v.bits - 1)),
    held i "q/sum" (tok B [gA, hA, pA, cA]) - sumsOf S B i "q" [gA, hA, pA, cA], held i "k/sum" K - openedOf S B i "k", held i "v/sum" K - valueOf S L B i]}]
def attention : Rules := (device S P i).attention (siteAt S B i) i (pieces S P B i) (given i "o" (each [gA, hA]))
def output : Ex := held i "middle" (tok B [channel]) - (held (i - 1) "carry" (tok B []) * held (i - 1) "stream/x" (tok B [channel]) + .num (S.block i).weight *
  ((held i "o/back" (tok B [gA, hA, pA, cA]) + 128) * weight i "o" (each [channel, gA, hA, pA, cA])).sums [gA, hA, pA, cA])
def layer : Rules := .all ((last S P i).outer B i (S.code.bits + 3) (source i) :: {zero := [features B i S.code "stream/features" "stream" (3 - (S.outer i).less)]} :: if i = 0 then [] else
  [project S P B i, attention S P B i, {zero := [output S B i]}, block (laid S P i) B i])
def tables : List Tab := let L := laid S P i
  (last S P i).rest B i (S.code.bits + 3) (source i) :: if i = 0 then [] else [queryTable S P B i, keyTable S P B i, innerTable L B i, plainTable L B i] ++
    L.router.toList.map (routedTable · B i) ++ (device S P i).tabs (siteAt S B i) i (pieces S P B i)
/-- The scale of o has the further bits of the join. -/
def numbers : Data := let L := S.block i
  [listed i "q" [gA.top, hA.top, 63] L.q.scale, listed i "k" [hA.top, 63] L.k.scale, listed i "o" [gA.top, hA.top] (L.scale.map (· * 2 ^ (device S P i).more))] ++
    L.plain.data (S.bound L.plain) i "" ++ L.router.elim [] fun R => R.half.data (S.bound R.half) i "routed_"
deriving instance DecidableEq for Batch, Site
/-- The sites of the layers, each with its pieces. -/
def grounds : List (Site × List Piece) := ((List.range P.layers.size).flatMap fun i => let Z := siteAt S B (i + 1); let l := pieces S P B (i + 1); (Z, l) :: (device S P (i + 1)).leading Z l fun _ Z _ q => (Z, [q])).dedup
def small : Data := let turn (a : Array ℤ) (l : List ℕ) := a.getD (64 * (l.headD 0 % (longer S).chunk) + l.getD 1 0) 0
  [(⟨.data, 0, "number"⟩, tops [expert], fun l => l.getD 0 0), (⟨.data, 0, "cos"⟩, [32 * P.turns - 1, 63], turn S.cos), (⟨.data, 0, "sin"⟩, [32 * P.turns - 1, 63], turn S.sin),
    (⟨.data, 0, "warmth"⟩, [32 * B.spans - 1], fun l => (longer S).warm (l.headD 0))] ++ (List.range S.layers.size).flatMap (fun i => numbers S P (i + 1)) ++ (grounds S P B).flatMap fun x => x.1.small x.2
/-- The large maps among the data. -/
def maps : List Map := (grounds S P B).flatMap fun x => x.1.maps x.2
def data : Data := small S P B ++ (maps S P B).map (·.datum)
def body : Body := { flat S with
  cappedEx B i := if i = 0 then 0 else (last S P (i - 1)).capped B (i - 1)
  data := data S P
  tabs B := (List.range (S.layers.size + 1)).flatMap (tables S P B)
  rules B := .all ((List.range (S.layers.size + 1)).map (layer S P B)) }

/-- The table of angles has all rows, or whole chunks. -/
def Plan.turning (chunk : ℕ) : Bool := 0 < P.turns ∧ P.turns ∣ B.spans ∧ (P.turns = B.spans ∨ chunk ∣ 32 * P.turns)
/-- The pieces are all segments, and all pairs of segments in a run. -/
def Widths.cutting (x : Widths) (Z : Site) (K : ℕ) : Bool := Site.cuts Z.chunks x.own Z.skip ∧ K ∣ Z.chunks ∧ Site.cuts (Z.chunks / K * pairs K) x.earlier (pairs Z.skip) ∧ Z.skip ≤ K ∧ (Z.skip ≠ 0 → Z.lead.ok) ∧ Z.skip < Z.chunks
/-- **The native check for soundness.** -/
def ok : Bool := let G := longer S; let Z := site S B
  (S.ok ∧ S.longer.isSome ∧ Z.ok ∧ (32 * Z.spans = G.keys ∧ G.keys ∣ G.chunk) ∧ P.turning B G.chunk ∧ within G.warmth (2 ^ 14) ∧ P.layers.size = S.layers.size) ∧
  ∀ i < S.layers.size, (laid S P (i + 1)).ok S ∧ shift S (i + 1) ≤ 31 ∧ (device S P (i + 1)).ok ∧ (P.at (i + 1)).cutting (siteAt S B (i + 1)) (run S P (i + 1)) ∧ (((longer S).join (i + 1)).weights = [] → G.keys = G.chunk)
end
end KL.Every
