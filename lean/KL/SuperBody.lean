-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperBody.lean: Super's quicker function between its two ends: the 48 layers, the format and all rules (functions/super: rules.py, ranges.py, branch.py). -/
import KL.SuperRules
import KL.SuperMambaRules
namespace KL.Super
open Spec Axis
open Nemotron (Layer tok anyExpert)
open Nemotron.Axis

/-! ## The function -/
/-- A layer ends with attention (*) or experts (E, or the finer F). It begins with a Mamba block, unless it follows attention. -/
def kind (i : ℕ) : Char := "FFF*FFFF*FFFF*FFFFF*FFFFE*EEEEE*EEEEE*EEEE*EEEEE".toList.getD i 'E'
def mixes (i : ℕ) : Bool := i = 0 ∨ kind (i - 1) ≠ '*'
/-- A Mamba block is wide unless the next experts are of kind E. -/
def wide (i : ℕ) : Bool := kind (if kind i = '*' then i + 1 else i) = 'F'
def afterMamba (i : ℕ) : Cut := if wide i then afterWide else afterNarrow
def mixed (i : ℕ) (w : Layer) (old : ℕ → Row) (t : ℕ) : Row := if mixes i then (afterMamba i).add w (Mamba.last (wide i)) (old t) (Mamba.update (wide i) w old t) else old t
def closed (i : ℕ) (w : Layer) (r : ℕ → Row) (t : ℕ) : Row :=
  if kind i = '*' then afterNarrow.add w "o" (r t) (Attention.update w r t) else afterExperts.add w "shared_down" (r t) (Experts.update (kind i = 'F') w (r t))
/-- The stream before layer i, by position. -/
def stream (T : Tensors) (u : ℕ → ℕ → ℤ) : ℕ → ℕ → Row
  | 0 => fun t => firstRow (u t)
  | i + 1 => closed i (T i) (mixed i (T i) (stream T u i))
/-- How many of the streams that the layer before made reach the cap. -/
def caps (T : Tensors) (u : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, t => (stream T u 0 t).marker
  | i + 1, t => (if mixes i then (mixed i (T i) (stream T u i) t).marker else 0) + (stream T u (i + 1) t).marker

/-! ## The format -/
def layerWeights (i : ℕ) : List Weight := (if mixes i then MambaRules.weights ++ MambaRules.lastWeights (wide i) else []) ++ if kind i = '*' then attentionWeights else expertWeights (kind i = 'F')
/-- Entries lie in their ranges, lines keep their bounds, and skips fit. -/
def Format (T : Tensors) : Prop := ∀ i < 48, (∀ r ∈ layerWeights i, r.core.Holds (T i)) ∧ (mixes i → MambaRules.Extra (T i)) ∧ (kind i ≠ '*' → ExpertRules.Extra (T i))
def layerOnce (i : ℕ) : Rules := .all ((layerWeights i).map (·.rules i) ++ [if mixes i then MambaRules.once i else {}, if kind i = '*' then {} else ExpertRules.once i])
def once : Rules := .all ((List.range 48).map layerOnce)

/-! ## The rules -/
variable (B : Batch) (i : ℕ)
def before : ℕ → Site
  | 0 => streamAt 0 "start/" afterNarrow
  | i + 1 => if kind i = '*' then streamAt i "attention/add/" afterNarrow else streamAt i "experts/after_experts/" afterExperts
def middle : Site := if mixes i then streamAt i "mamba/add/" (afterMamba i) else before i
def firstEx : Ex := .num (2 ^ 12) * .leaf embedded (tok B [d])
def mixedEx : Ex := (middle i).added B (Mamba.last (wide i)) (before i) (MambaRules.update B i (wide i))
def lastKey : String := if kind i = '*' then "o" else "shared_down"
def lastEx : Ex := (before (i + 1)).added B (lastKey i) (middle i) (if kind i = '*' then AttentionRules.update B i else ExpertRules.update B i)
def layerTabs : List Tab := (if mixes i then (middle i).rest B :: MambaRules.tabs B i (wide i) (before i) else []) ++ (before (i + 1)).rest B ::
  if kind i = '*' then AttentionRules.tabs B i (middle i) else ExpertRules.tabs B i (kind i = 'F') (middle i)
def layerRules : Rules := .all [if mixes i then .all [MambaRules.rules B i (wide i) (before i), (middle i).rules B (mixedEx B i) ((middle i).least (Mamba.last (wide i)))] else {},
  if kind i = '*' then AttentionRules.rules B i (middle i) else ExpertRules.rules B i (kind i = 'F') (middle i), (before (i + 1)).rules B (lastEx B i) ((before (i + 1)).least (lastKey i))]
def capsEx : ℕ → Ex
  | 0 => (before 0).marker B
  | i + 1 => (if mixes i then (middle i).marker B else 0) + (before (i + 1)).marker B
def data : Data := tileData B ++ ExpertRules.data ++ MambaRules.data B
def tabs : List Tab := (before 0).rest B :: (List.range 48).flatMap (layerTabs B)
def rules : Rules := .all ((before 0).rules B (firstEx B) (.num (2 ^ 80 / 100000)) :: (List.range 48).map (layerRules B))
/-- The sizes of whole tensors that an honest prover keeps. -/
def promised : Rules := .all ((List.range 48).map fun i => if mixes i then MambaRules.promised B i (wide i) else {})
def headInput : Nm := ⟨.cell, 48, "head/input"⟩
/-- The head reads the three features of all entries. -/
def body : Body where
  channel := d
  inputs := features
  probes := 49
  most := 8421504
  Format := Format
  out T u t c := (stream T u 48 t).feature streamCode (c / 4096) (c % 4096)
  probed T u i t := (stream T u i t).x
  capped := caps
  outName := headInput
  probedName i := (before i).name "out"
  cappedEx := capsEx
  data := data
  tabs := tabs
  rules B := rules B ++ { zero := [.leaf headInput (B.token ++ [.on [byte 3, d]]) - (before 48).features B] }
  onceData := []
  once := once
def naming : Naming where
  name n := if n = headInput then some ("layer47/experts/after_experts/features", 0) else none
  axes := [(features, "byte d*"), (B.listed, "listed_span*"), (B.own, "listed_span*"), (keyspan B, "keyspan"), (key, "key"), (d, "d*"), (eighth, "d"), (byte 2, "two"), (byte 3, "byte"), (keyHead, "key_head"), (query, "query*"),
    (c, "c0 c1"), (tile B, "tile"), (latent, "quarter latent*"), (quarter, "quarter"), (narrow, "latent*"), (strand, "strand"), (home, "home"), (home, "owner"), (expert, "expert"), (pick, "pick"), (neuron, "n*"),
    (shared, "s0 s1 s2 s3"), (anyExpert, "home expert"), (anyExpert, "owner expert")] ++ MambaRules.axes ++ [3, 4, 5, 6, 7].map fun k => (limb k, s!"limb{k}")
end KL.Super
