-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the commit proof states of weights in bf16 (KL.Bf16.Whole.Format). -/
import Protocol.Floats.Shape
import Protocol.CommitProof
namespace Readable.Format
open List Bfloat
open Model hiding heads piece state
variable [M : Bfloat] (weight : String → Atom)

/-- The least, the most and the unit of a tensor's entries. -/
def setOf (layer : ℕ) (key : String) : ℤ × ℤ × ℕ :=
  let far := layer ∈ M.frame.far
  if key ∈ ["far", "sources", "heard", "dense", "unused"] then ⟨0, 1, 0⟩
  else match key with
    | "turn_q" => if M.frame.bound then ⟨-2, 2, if far then 117 else 52⟩ else ⟨-4, 4, 52⟩
    | "turn_k" => if far then ⟨-7, 7, 133⟩ else ⟨-4, 4, 52⟩ | "heat" => ⟨-2, 2, 16⟩
    | _ => ⟨1 - 2 ^ 128, 2 ^ 128 - 1, 133⟩
/-- The entries in the unit of their set. Of the bf16 numbers only 0 is a multiple of the prime. -/
def counted (group key : String) (layer := 0) (set := setOf layer key) : Stating Tensor := do
  let w := weight s!"{group}/{key}"
  let .weight oracle part rows line := w.kind | throw "no weights"
  pure ({ w with kind := .weight oracle (2 ^ 32 * (set.2.2 + 1) + part) rows line } : Atom)
def state (group key : String) (layer := 0) (set := setOf layer key) : Stating Tensor := do
  member (weight s!"{group}/{key}") set.1 set.2.1 set.2.2; counted weight group key layer set
def bits (axes : Axes) : Stating Tensor := let limb := axis "limb1" 1; return (← limbs limb axes 1).summed [limb]
/-- The ones are those with the least of these odd numbers, since no other n of them add up to only n ^ 2. -/
def leading (x : Tensor) (axes : Axes) (odd : List ℕ) : Stating Unit := do
  rule (((← numbers axes (odd.map (↑))) * x).summed axes - x.summed axes * x.summed axes)

/-- A head hears only its source, and adds nothing if it hears none. -/
def hears (name : String) (heard : Tensor) : Stating Unit := do
  rule (heard * (1 - (← counted weight name "sources")))
  rule ((1 - heard.summed [source]) * (← counted weight name "o"))
/-- The words far and heat are public, and so are the turns of layers that see far. -/
def farWords (i : ℕ) : Stating Unit := do
  let name := s!"layer{i}"; let state key := state weight name key i; let far := i ∈ M.frame.far
  let q ← state "turn_q"
  if far then
    rule (q.summed [half] - (← numbers [trig] [66856 * 2 ^ 101, 0]))
    rule ((← state "turn_k") - (← numbers [trig, half] [2 ^ 133, 0, 0, 0]))
  let warmth := (← state "heat").summed [heatPiece]
  if !far then rule (warmth - 2 ^ 16) else
    let heats := (range 256).map fun k => if k ≤ 16 then ↑(M.frame.heat k) else 0
    rule ((← marking [heat] (· ≤ 16)) * warmth - (← numbers [heat] heats))
  rule ((← state "far") - if far then 1 else 0)
  hears weight name (← state "heard")
/-- A norm's width is from 1 on, and its epsilon is positive. -/
def normWords (group key : String) (widest := M.frame.width) : Stating Tensor := do
  let totals := (← state weight group key (set := ⟨0, widest, 64⟩)).summed [piece]
  between (totals - (← numbers [quantity] [2 ^ 64, 1])) 0 ((widest - 1) * 2 ^ 64); pure totals
/-- Head i reads source i mod K, or adds nothing. K is secret, and the same in all layers. -/
def groups (heard : ℕ → Stating Tensor) : Stating Unit := do
  let n := volume heads; let K := axis "group" (roundUp source.size 8)
  let reads ← marking (K :: heads ++ [source]) fun j =>
    let k := j / source.size / n + 1; let i := j / source.size % n; i % k = j % source.size ∧ i < n / k * k
  let live : Tensor ← marking [K] (· < min n source.size); let hot ← bits [K]
  rule ((live * hot).summed [K] - 1)
  for i in range layers do rule ((← heard i) * (1 - (live * hot * reads).summed [K]))
/-- The unused tokens are the last ones but not all, and their lines are 0. Returns the embedding. -/
def vocabulary : Stating Tensor := do
  let V := embeddingLines; let embedding ← state weight "embedding" "lines"
  let lines ← state weight "head" "lines"; let unused ← state weight "head" "unused"
  leading unused V (range' 1 (volume V) 2).reverse; rule (unused.fix V 0); rule (unused * lines); pure embedding
def lastWords : Stating Tensor := do
  for i in range layers do discard (state weight s!"layer{i}" "dense")
  normWords weight "last" "numbers" <* state weight "last" "gain"
/-- Dense layers have no router. -/
def routers : Stating Unit := for i in range layers do
  rule ((← counted weight s!"layer{i}" "dense").fix [quantity, piece] 0 * (← counted weight s!"layer{i}" "router"))
/-- All norms have one epsilon, and one width n. The stream is 0 from channel n on, since all that adds to it is. -/
def narrow (totals : List Tensor) (embedding : Tensor) (adders : List String) : Stating Unit := do
  let D := channels; let live ← bits D; let first := totals.head!
  leading live D (range' 1 (volume D) 2); rule (first.fix [quantity] 0 - 2 ^ 64 * live.summed D)
  for x in totals.tail do rule (x - first)
  for i in range layers do for key in adders do rule ((1 - live) * (← counted weight s!"layer{i}" key))
  rule ((1 - live) * embedding)
/-- The other layers' turns of k and q are those of a secret row of the public menu. A row has tables, or only scales. -/
def onMenu : Stating Unit := do
  let Z := M.frame; let data := Z.turnData; let row := axis "menu" (Z.menu.top + 1)
  let given (key : String) (n : ℕ) (axes : Axes) (index : ℕ → List ℕ) : Stating Tensor := do
    let a ← numbers axes ((range (volume axes)).map (((data.lookup ⟨.data, n, s!"turn/{key}"⟩).getD default).2 ∘ index))
    pure ↑{ a with bulk := 0 : Atom }
  let even : Tensor ← numbers [trig] [1, 0]
  let sides ← [0, 1].mapM fun j => do
    let moving := if Z.moving j then angles.take 2 else []
    pure ((← (range' j (Z.kinds j).length 2).mapM fun n =>
      return (← given "uses" n [row] ([·]), ← given "table" n angles fun i => [i / 128, i / 2 % 64, i % 2])) ++
      [(← given "still" j (row :: moving) fun i => [i / volume moving, i % volume moving], even)])
  let live ← given "live" 0 [row] ([·])
  for i in (range layers).removeAll Z.far do
    let hot ← if Z.lone then pure 0 else bits [row]
    if !Z.lone then rule ((live * hot).summed [row] - 1)
    for (key, pairs) in ["turn_k", "turn_q"].zip sides do rule ((← counted weight s!"layer{i}" key i).summed [half] -
      if Z.lone then pairs.head!.2 else added (pairs.map fun (a, x) => (a * hot).summed [row] * x))

/-- **The model's format.** -/
def floats : Stating Unit := do
  require (supported ∧ ∀ x ∈ Bfloat.oracles, x.2.length < 2 ^ 32) "the frame"
  let keys := Bfloat.matrices.map (·.1.name); let bound := M.frame.bound
  for i in range layers do for key in if bound then "o" :: keys.erase "o" else keys do discard (state weight s!"layer{i}" key)
  let embedding ← vocabulary weight
  if bound then (range layers).forM (farWords weight)
  let totals ← (range layers).flatMapM fun i => do
    let both ← ["numbers1", "numbers2"].mapM (normWords weight s!"layer{i}")
    if !bound then discard (state weight s!"layer{i}" "turn_q")
    if i ∉ M.frame.far then discard (state weight s!"layer{i}" "turn_k" i)
    rule ((← state weight s!"layer{i}" "sources").summed [source] - 1); pure both
  let totals := totals ++ [← lastWords weight]
  onMenu weight; routers weight
  groups fun i => if bound then counted weight s!"layer{i}" "heard" else do
    let heard ← bits (heads ++ [source]); hears weight s!"layer{i}" heard; pure heard
  narrow weight totals embedding ["o", "down", "routed_down"]
def _root_.Readable.Bfloat.modelProof (file : ℕ) : Readable.Text :=
  commitProof stackFrame 1024 ((Bfloat.oracles.map (·.2)).zip Bfloat.layout) floats file (limbs := 4)
end Readable.Format
