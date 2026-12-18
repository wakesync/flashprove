-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The operands of the link. -/
import Chain.Scores
import Protocol.Chain.Link
import Direct.FloorMove
import Direct.TensorAlgebra
import Direct.RelationTwin
noncomputable section
open scoped Classical
namespace Readable.Chain
open Finset Direct
open Model hiding heads
open Bfloat (heads source coordinates)
local notation "𝔽" => Direct.F
instance : Plain Lot := {}
instance : Plain Tiling := {}
twin_structure Region OnEnds OnPairs Seen
/-- The place at which these groups of axes have these indices. -/
def spot (l : List (Axes × ℕ)) : Place :=
  assign 0 (l.flatMap fun q => q.1.mapIdx fun i a => (a, q.2 / volume (q.1.drop (i + 1)) % a.size))
variable [Setting] [M : Far]
def Region.V.bits (r : Region.V) (θ : Tabs 𝔽) : Bits where
  q head token c := r.q.at θ (spot [(tokens, token), (heads, head), (coordinates, c)])
  k s token c := r.k.at θ (spot [(tokens, token), ([source], s), (coordinates, c)])
  rows head token := r.rows.at θ (spot [(tokens, token), (heads, head)])
  on c head s := r.picked.val θ (spot [([card], c), (heads, head), ([source], s)])
  far c := r.far.val θ (spot [([card], c)])
/-- **The pairs that the held tables fix.** -/
def pairsIn (rs : List Region.V) (θ : Tabs 𝔽) : Pairs := pairsOf ((rs.map (·.bits θ))[·]!)
/-- e under weights, by place and by square. -/
def OnEnds.V.byPlace (e : OnEnds.V) (T : Tiling) (P : Pairs) (place : ℕ) : 𝔽 :=
  T.rows 2 fun card unit k page => e.onUnit card unit * e.onHalf k * e.onPage page * P.linked T card unit k page place e.t
def OnEnds.V.bySquare (e : OnEnds.V) (onKey : ArrV) (P : Pairs) (q : ℕ) : 𝔽 :=
  ∑ card ∈ range M.cards, ∑ unit ∈ range units, ∑ k ∈ range 2, ∑ j ∈ range g, ∑ m ∈ range g, e.onUnit card unit * e.onHalf k * onKey [j] *
    P.weighed ⟨unit % layers, M.cards * (unit / layers) + card, g * (q / bands) + m, g * (q % bands) + j⟩ (e.t [m, ·, ·, k])
/-- A function of rank and mantissa, on a list of indices. -/
def atCode (f : (a d h l : ℕ) → 𝔽) (i : List ℕ) : 𝔽 := if isTotal then f i[0]! i[1]! i[2]! i[3]! else f i[0]! 0 i[1]! i[2]!
twin stripAt
namespace OnPairs.V
variable (w : OnPairs.V) (B : Bits) (layer : ℕ)
local notation "len" => stripLength
def onRank (i : ℕ) (x : ℕ → 𝔽) (a d : ℕ) : 𝔽 := (if isTotal then ∑ rung ∈ range 65, w.coarse [rung, i] * coarseAt x rung a d
  else w.coarse [i] * coarseAt x 0 a d) + w.fine [i] * fineAt x a d
def keyWeight (key : ℕ) : 𝔽 := w.onKeyStrip [key / len] * w.onKey [key % len]
/-- X and Y of overRows. -/
def byStrip (n : ℕ) (i : List ℕ) : 𝔽 := let σ := stripAt.V i[0]! i[1]! i[2]!; let c := flat.V coordinates (i.drop 4)
  atCode (fun a d h l => if n = 0 then ∑ head ∈ range M.frame.heads, ∑ j ∈ range len, let x := B.q head (len * σ + j) c
      w.onStrip [σ] * w.onHead layer head * B.on i[0]! head i[3]! * (w.onRank j x a d * mantissaAt x h l)
    else ∑ key ∈ range (volume tokens), w.keyWeight key * B.sees ⟨0, 0, len * σ, key⟩ (cardOf key) * lookedAt (B.k i[3]! key c) a d h l) (i.drop 8)
/-- K of overKeys, for the keys that are seen in this way. -/
def byCard (s : Reduced.V) (sees : Pair → Prop) (i : List ℕ) : 𝔽 := let eq := Reduced.eq.V s
  atCode (fun b e h l => ∑ key ∈ range (volume tokens), if cardOf key = i[0]! then overAll (M.cards :: M.slots :: strips :: sizes (source :: coordinates))
    fun j => let x := B.k j[3]! key (flat.V coordinates (j.drop 4)); (j.mapIdx eq).prod * w.keyWeight key *
      (if sees ⟨0, 0, len * stripAt.V j[0]! j[1]! j[2]!, key⟩ then 1 else 0) * (keyAt x b e * mantissaAt x h l) else 0) i.tail
def onRows (x : Region.V × ℕ) : Operands := fun n θ => w.byStrip (x.1.bits θ) x.2 n
def onKeys (r : Region.V) (s : Reduced.V) (far : ℕ) : Operands := fun n θ i =>
  if n = 0 then w.byCard (r.bits θ) s (if far = 0 then Pair.Near else Pair.Earlier) i else (r.bits θ).far i[0]!
end OnPairs.V
variable {ω : World}
@[den] theorem den_byPlace {a : Tiling × List Region × OnEnds} {b} : den ω a b → den ω (hint "e by place" a)
  (V.operands fun _ _ θ i => b.2.2.byPlace b.1 (pairsIn b.2.1 θ) (g * i[0]! + i[1]!)) := fun _ => den_hint
@[den] theorem den_bySquare {a : Arr × List Region × OnEnds} {b} : den ω a b → den ω (hint "e by square" a)
  (V.operands fun _ _ θ i => b.2.2.bySquare b.1 (pairsIn b.2.1 θ) i[0]!) := fun _ => den_hint
@[den] theorem den_byStrip {a : OnPairs × List (Region × ℕ)} {b} : den ω a b → den ω (hint "queries and keys" a)
  (V.operands fun n => b.1.onRows b.2[n]!) := fun _ => den_hint
@[den] theorem den_byCard {a : OnPairs × List (Region × ℕ) × List Reduced} {b} : den ω a b → den ω (hint "keys" a)
  (V.operands fun n => b.1.onKeys b.2.1[n / 2]!.1 b.2.2[n / 2]! (n % 2)) := fun _ => den_hint
end Readable.Chain
