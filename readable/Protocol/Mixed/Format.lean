-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the commit proof states of the weights of layers with several kinds (spec/MIXED.md, section 5). -/
import Protocol.Mixed.Shape
import Protocol.Floats.Format
namespace Readable.Format
open List Bfloat Mixed
open Model hiding heads piece state
variable [M : Mixed] (weight : String → Atom)

/-- Rates are within 128 octaves. The norm of a group has the group's width, and an epsilon of at least 2 ^ -20 x that.
The first picks are live, and a layer has one scale and one lift. -/
def furtherWords (name : String) : Stating Unit := do
  let state key set := state weight name key (set := set)
  let widest := volume (Mixed.members ++ headChannels); let picks := turns.drop 2
  between ((← state "scan_rate" ⟨-128, 128, 20⟩).summed [piece]) (-2 ^ 27) (2 ^ 27)
  let totals ← normWords weight name "scan_numbers" widest
  notNegative (((← numbers [either, quantity] [1, 0, -1, 2 ^ 20]) * totals).summed [quantity]) (widest * 2 ^ 84)
  rule (totals.fix [quantity] 0 - (widest * 2 ^ 64 : ℕ))
  let live ← state "live" ⟨0, 1, 0⟩
  leading live picks (range' 1 32 2)
  let ends ← numbers picks ((range 32).map fun i => if i = 0 then 1 else if i < pick.size then 0 else -1)
  rule ((ends * live).summed picks - 1)
  let scale ← state "scale" ⟨0, 2 ^ 56 - 1, 64⟩; rule (scale - live * scale.fix picks 0)
  let lift ← state "lift" ⟨0, 2 ^ 56 - 1, 64⟩; rule (lift - lift.fix (sharedNeurons.drop 3) 0)

/-- **The model's format.** -/
def mixed : Stating Unit := do
  let bits group key := discard (state weight group key (set := ⟨0, 1, 0⟩)); let state (i : ℕ) := state weight s!"layer{i}"
  require (Mixed.supported ∧ ∀ x ∈ Mixed.oracles, x.2.length < 2 ^ 32) "the frame"
  for i in range layers do for (x, _) in Mixed.matrices do discard (state i x.name)
  let embedding ← vocabulary weight
  for i in range layers do furtherWords weight s!"layer{i}"
  let totals ← (range layers).flatMapM fun i => do
    let both ← ["numbers1", "numbers2"].mapM (normWords weight s!"layer{i}")
    for key in ["turn_q", "turn_k"] do discard (state i key)
    rule ((← state i "sources").summed [source] - 1); bits s!"layer{i}" "awake"
    for key in ["scan_bias", "scan_skip", "bonus"] do discard (state i key)
    pure both
  let totals := totals ++ [← lastWords weight]
  bits "all" "tenants"
  onMenu weight; routers weight
  groups fun i => do let heard ← Format.bits (heads ++ [source]); hears weight s!"layer{i}" heard; pure heard
  narrow weight totals embedding ["o", "down", "routed_down", "scan_out", "latent_out", "shared_down"]

/-- The tensors of each kind, with its bit. They are 0 if the kind isn't there: if the bit is 0 on side 0, and 1 on side 1. -/
def vacancies : List (Atom × ℕ × ℕ) := (range layers).flatMap fun i =>
  [["q", "k", "v", "awake"], ["scan_z", "scan_x", "scan_bc", "scan_x_bias", "scan_bc_bias"],
    ["gate", "up", "routed_gate", "routed_up"], ["shared_up", "picked_up"]].zipIdx.flatMap fun (keys, kind) =>
      keys.map fun key => (weight s!"layer{i}/{key}", 2 * i + kind / 2, kind % 2)
/-- Coins on limbs and on tensors, and for each tensor on cards, rows and columns. -/
def drawFolds (sizes : List (ℕ × ℕ)) : P (Arr × Arr × List (Arr × Arr × Arr)) :=
  return (← coinArray [4], ← coinArray [sizes.length],
    ← sizes.mapM fun (rows, columns) => return (← coinsByCard [], (← eqCoins rows).1, (← eqCoins columns).1))
/-- **Vacancies** of an oracle. The coins fold each tensor to a value. Batches in that value x
(1 if the kind isn't there) is 0, and a sum-check parts the values from the bits. -/
def joinVacancies (oracle : ℕ) : F Unit := do
  let own := (vacancies weight).filter (·.1.reads = [oracle]); let c := M.cards; let bits := weight "all/tenants"
  if own.isEmpty then return
  let (onLimb, coin, folds) ← drawFolds (own.map (·.1.rowsOnCard)); hint "vacancies" (own, bits, onLimb, folds)
  let [r] := (← move [{ dims := stacked coin.shape, known := [([0], coin)], unknown := replicate 2 ([0], 1) }]).left
    | throw "vacancies"
  for (((w, _, side), onCard, onRow, onColumn), (n : ℕ)) in (own.zip folds).zipIdx do
    let .weight _ part .. := w.kind | throw "no weights"
    claimRows oracle part (arr card < c, row < onRow.size; onCard [card] * onRow [row])
      (arr i < onColumn.size; r.coef * r.eq 0 n * onColumn [i]) onLimb
    if side = 0 then addKnown (r.coef 1 * r.eq 0 n)
  let .weight words part .. := bits.kind | throw "no weights"
  let n := bits.rowsOnCard.1; let unit ← constants ((range 4).map fun l => fraction (2 ^ (64 * l)) (2 ^ 133))
  let onBits ← define "weights on bits" <| arr j < c * n;
    total (own.mapIdx fun k (_, (bit : ℕ), side) => .number (2 * side - 1) * same j bit * r.coef 1 * r.eq 0 k)
  claimRows words part (arr card < c, i < n; onBits [n * card + i]) (arr _i < 1; 1) (some unit)
def _root_.Readable.Mixed.modelProof (file : ℕ) : Readable.Text := let all := Mixed.oracles
  commitProof (stackFrame all) 1024 ((all.map (·.2)).zip (Bfloat.layout all)) mixed file (limbs := 4) joinVacancies
end Readable.Format
