-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixTight.lean: a frame whose layers have kinds of their own (functions/hybrid/rules.py): function, format and rules. -/
import KL.MixRules
import KL.SpecBeside
import KL.TurnRules
namespace KL.Bf16.Mix
open Finset Spec Ends Nemotron Dy

/-- State space, attention, gated neurons, several experts. -/
structure Kind where
  (scans attends gates picks : Bool)
deriving DecidableEq
namespace Kind
def of (Z : Frame) (i : ℕ) : Kind := ⟨Z.hasScan i, Z.hasHeads i, Z.hasGated i, Z.hasMany i⟩
variable (k : Kind)
def mixes : Bool := k.attends || k.scans
def halves : Bool := k.gates || k.picks
def first : Entry := if k.scans then valueEntry else streamEntry
def second : Entry := if k.picks then wideEntry else streamEntry
/-- Both kinds of block j are there. -/
def both (j : ℕ) : Bool := if j = 0 then k.attends && k.scans else k.gates && k.picks
/-- Else the block has the kind of the exact function, or none. -/
def usual (j : ℕ) : Bool := if j = 0 then k.attends else !k.picks
end Kind
def secondKeys : List String := ["gain2", "numbers2", "numbers2/limbs0", "numbers2/limbs1"]
def headKeys : List String := ["q", "k", "v", "o", "turn_q", "turn_k", "sources", "awake", "turn/hot", "group/heard"]
def gatedKeys : List String := ["router", "gate", "up", "down", "routed_gate", "routed_up", "routed_down", "dense"]
def scanKeys : List String := ["scan_x", "scan_bc", "scan_z", "scan_step", "scan_out", "scan_gain", "scan_x_taps", "scan_bc_taps", "scan_x_bias", "scan_bc_bias", "scan_bias", "scan_skip", "scan_rate", "scan_numbers",
  "scan_numbers/limbs0", "scan_numbers/limbs1", "scan_numbers/limbs2", "scan_rate/limbs0", "scan_rate/limbs1"]
def manyKeys : List String := ["sorter", "latent_in", "shared_up", "picked_up", "shared_down", "picked_down", "latent_out", "bonus", "live", "scale", "lift", "latent_gain", "shared_gain"]
/-- A store is the hashed stream, or the prescribed middle. -/
def store (Z : Frame) (B : Batch) (i : ℕ) (E : Entry) (middle : Bool) : Site := site i E (if middle then "middle" else "x") "stream" (tok B [Z.d])
def storeMore (s : Site) (middle : Bool) : Both := if middle then .all [s.strict 0 s.entry.second.width, s.tights] else s.hashed
def storeTags (middle : Bool) : Tags := if middle then plateTags "middle" ++ siteTags streamEntry "middle" "stream" else codedTags streamEntry "x" "stream"
structure Tight where
  Z : Frame
  (scan experts : Part)
  /-- The plainest words of the two kinds. -/
  spare : ℕ → String → List ℕ → ℤ
namespace Tight
variable (K : Tight) (B : Batch) (i : ℕ)
def kind : Kind := .of K.Z i
def plan (k : Kind) : Plan := ⟨K.Z, if k.scans then [K.scan] else [], if k.picks then [K.experts] else []⟩
abbrev «at» : Plan := K.plan (K.kind i)
abbrev frame (nb ne na : ℕ) (q : Manner) (st : Bool) : Bf16.Whole := ⟨K.Z, B, nb, ne, na, q, st⟩
abbrev full : Plan := ⟨K.Z, [K.scan], [K.experts]⟩
/-- The names that a layer lacks. -/
def lacking : List String := let k := K.kind i; (if k.halves then [] else secondKeys) ++ ((if k.attends then [] else headKeys) ++ ((if k.gates then [] else gatedKeys) ++
  ((if k.scans then [] else scanKeys) ++ if k.picks then [] else manyKeys)))
def lacks (n : Nm) : Bool := n.key ∈ K.lacking n.layer ∧ n.key ∉ lastingKeys
/-- These, and the bits that name kinds. -/
def gone (n : Nm) : Bool := K.lacks n || n.key = "all/tenants"

/-! ## The function -/
/-- **What a layer lacks is filled in**: zeros, the first norm's numbers, the first source, the menu's first row, and the bit of the kind that is there. -/
def filled (T : Tensors) : Tensors := fun i key l =>
  if key = "all/tenants" then let b := l.headD 0; let k := K.kind (b / 2); if b / 2 < K.Z.layers ∧ k.both (b % 2) then T i key l else if k.usual (b % 2) ∧ l.tail = [1] then 2 ^ 69 else 0
  else if ¬K.lacks ⟨.weight, i, key⟩ then T i key l else if key = "numbers2" then T i "numbers1" l else if key = "sources" then if l.tail = [0, 1] then 2 ^ 69 else 0
  else if K.Z.fixes ≠ [] ∧ key ∈ ["turn_q", "turn_k"] then limbOf (Frame.pieceOf (K.Z.valueAt K.Z.rows (.mk fun _ => K.Z.made) (if key = "turn_k" then 0 else 1) 0 (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)) (l.getD 3 0) % 2 ^ 16) (l.getD 4 0)
  else K.spare i key l
section
variable (k : Kind) (w : Layer) (x : ℕ → ℕ → ℚ) (t d : ℕ)
def mixed : ℚ := x t d + ((if k.attends then attended K.Z w x t d else 0) + further w (K.plan k).mixers x t d)
def middle : ℚ := nearest (K.mixed k w x t d)
def halved : ℚ := x t d + ((if k.gates then gatedSum K.Z w (x t) d else 0) + further w (K.plan k).seconds x t d)
def added : ℚ := if k.halves then nearest (K.halved k w x t d) else x t d
end
def stream (T : ℕ → Layer) (u : ℕ → ℕ → ℚ) : ℕ → ℕ → ℕ → ℚ
  | 0 => u
  | i + 1 => K.added (K.kind i) (T i) (K.middle (K.kind i) (T i) (stream T u i))

/-! ## The rules -/
section
variable (k : Kind) (x : Dy)
def mixedEx : Dy := x + ((if k.attends then attendedEx K.Z B i else 0) + furtherEx B i x (K.plan k).mixers)
def middleEx : Dy := (store K.Z B i streamEntry k.halves).value
def halvedEx : Dy := x + ((if k.gates then gatedEx K.Z B i else 0) + furtherEx B i x (K.plan k).seconds)
def firstRules [Reach] : List Both := [.all (if k.attends then headRules K.Z B i x else [normRules K.Z B i "norm1" "numbers1" x]), .all ((K.plan k).mixers.map (·.rules B i x)),
  (store K.Z B i k.first k.halves).rules (K.mixedEx B i k x)]
def firstMore [Reach] : List Both := [.all (if k.attends then { exact := { sized := [(picks K.Z i, 1), (awake K.Z i, 1)] } } :: headMore K.Z B i x else []), .all ((K.plan k).mixers.map (·.more B i x)),
  storeMore (store K.Z B i k.first k.halves) k.halves]
def secondRules : List Both := if k.halves then [.all (if k.gates then gatedRules K.Z B i else [normRules K.Z B i "norm2" "numbers2" x]), .all ((K.plan k).seconds.map (·.rules B i x)),
  (store K.Z B i k.second false).rules (K.halvedEx B i k x)] else []
def secondMore : List Both := if k.halves then [.all (if k.gates then gatedMore K.Z B i else []), .all ((K.plan k).seconds.map (·.more B i x)), storeMore (store K.Z B i k.second false) false] else []
def firstTags : Tags := (if k.attends then Plan.headTags else normTags "norm1") ++ ((K.plan k).mixers.flatMap (·.tags) ++ storeTags k.halves)
def secondTags : Tags := if k.halves then (if k.gates then Plan.gatedTags else normTags "norm2") ++ ((K.plan k).seconds.flatMap (·.tags) ++ storeTags false) else []
def layerTags : Tags := weightTags ((K.plan k).shapes 0) ++ (K.firstTags k ++ K.secondTags k)
end
def shapes : List (String × List Ix) := ((K.at i).shapes i).filter fun q => !K.lacks ⟨.weight, i, q.1⟩
def layerRules [Reach] : Both := let k := K.kind i; .all (spelledOut i (K.shapes i) :: (K.firstRules B i k (streamEx K.Z B i) ++ K.secondRules B i k (K.middleEx B i k)))
def layerMore [Reach] : Both := let k := K.kind i; .all (K.firstMore B i k (streamEx K.Z B i) ++ K.secondMore B i k (K.middleEx B i k))
def layers {α} (f : ℕ → List α) : List α := (List.range K.Z.layers).flatMap f
/-- The kinds that occur, and a layer with all of them. -/
def seen : List Kind := ((List.range K.Z.layers).map K.kind).dedup
def every : Plan := K.plan ⟨K.seen.any (·.scans), true, true, K.seen.any (·.picks)⟩
def plainer : Blank := (if (K.kind i).attends then [(⟨.weight, i, "awake"⟩, [K.Z.head, Axis.limb 4], 0)] else []) ++ (K.at i).parts.flatMap (·.blank i)
def core : Core := { K.every.core with
  probed w := K.full.probed (numbers (K.filled w))
  sets := K.layers fun i => (if (K.kind i).attends then [(K.at i).bits i] else []) ++ (K.at i).parts.flatMap (·.sets i)
  once := .all (K.layers fun i => { zero := (K.at i).narrowed i } :: (K.at i).parts.map (·.once i))
  tabs := (site 0 valueEntry "x" "stream" []).relaid.coded :: codedTabs.drop 2 ++ K.every.core.tabs
  plates := (plates.drop 3).take 1 ++ K.every.core.plates
  rules B := .all (spelledOut 0 (lastShapes K.Z) :: normRules K.Z B 0 "last/norm" "last/numbers" (streamEx K.Z B K.Z.layers) :: (List.range K.Z.layers).map (@layerRules K B · B.reach))
  more B := .all ({ exact := { sized := [(streamEx K.Z B 0, 2 ^ 128)] } } :: (List.range K.Z.layers).map (@layerMore K B · B.reach))
  tags := K.every.lastTags ++ K.seen.flatMap K.layerTags
  blank := K.layers K.plainer
  lacking := some K.lacking }
/-- Each layer has a mixer, no pin stands on what a layer lacks, and nothing reads it. -/
def ok : Bool := let p n := !K.gone n
  (∀ i < K.Z.layers, let k := K.kind i; k.mixes ∧ (¬k.gates → 2 ≤ K.Z.pinAt i 0) ∧ (¬k.attends → K.Z.pinAt i 1 = 0) ∧ (¬k.picks → K.Z.pinAt i 2 ≤ 1 ∧ K.Z.pinAt i 3 = 0)) ∧
  (K.core.sets.all (fun q => p ⟨.weight, q.layer, q.key⟩) ∧ K.core.once.only p) ∧ (K.core.rules B).reads p ∧ (K.core.long B).all (p ·.1) ∧ (∀ i ≤ K.Z.layers, (probedEx K.Z B i).ex.names.all p) ∧
  (¬K.Z.bound ∧ 0 < K.Z.turns) ∧ K.Z.pieced fun _ => 4
def tidy : Bool := ((∀ k ∈ K.seen, (K.every.lastTags ++ K.layerTags k).Nodup) ∧ K.every.lastTags.Nodup ∧ K.core.apart) ∧
  (K.core.onceKeys.Nodup ∧ K.core.once.reads (frameKeys ++ K.core.onceKeys) [] ∧ ∀ k ∈ frameKeys, k ∉ K.core.onceKeys) ∧ K.Z.sources < 2 ^ 100 ∧
  K.core.blank.all (fun q => (q.1.key ∉ movedKeys ∧ q.2.2.names = []) ∧ K.lacks q.1 = false) ∧
  ∀ i < K.Z.layers, ∀ q ∈ (K.at i).parts.flatMap (·.adding), ∃ x ∈ K.plainer i, x.1 = ⟨.weight, i, q.1⟩ ∧ x.2.2 = 0 ∧ x.2.1.Nodup
end Tight
end KL.Bf16.Mix
