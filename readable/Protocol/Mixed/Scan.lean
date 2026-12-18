-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The state space mixer (functions/hybrid/FUNCTION.md), and the way that a late claim on its scan goes on. -/
import Protocol.Mixed.Steps
import Protocol.Hiding.Scan
namespace Readable.Mixed
open List hiding span
open Bfloat hiding matrices layerWords oracles
open Model hiding piece heads state words
open Menu.Hybrid (parted whole opened)
open KL.Bf16 (Entry gateEntry scanGate scanX scanWhole scanGated)
variable [M : Mixed]

/-- B and C are integers, which count the units of their rows. -/
structure Scan where
  (x bc query octave unit windows skip : Tensor) (onMembers : Tensor := 1)
def ofB (a : Tensor) : Tensor := a.fix [either] 0
def ofC (a : Tensor) : Tensor := a.fix [either] 1
def byToken (features : Axes) : Axes := [card, slot, span] ++ features ++ [pos]
namespace Scan
variable (s : Scan)
def paired : Tensor := s.windows * earlier (s.octave * ofB s.unit)
def sums : Tensor := (s.paired * (ofC s.bc * earlier (ofB s.bc)).summed states * earlier s.x).summed keys
def all : List Tensor := [s.x, s.bc, s.query, s.octave, s.unit, s.windows, s.skip, s.onMembers]
/-- A stored sum. All tensors of the scan ride along, as a last term with the coefficient 0. -/
def store (name : String) (a : Tensor) (axes : Axes) : P Tensor :=
  let riding := s.all.map fun x => (x.named "part", x.axes.map ({ · with copy := 1 }))
  return ← stored name ⟨a.axes, a.terms ++ [⟨0, riding⟩]⟩ axes
def y : Tensor := s.query * ofC s.unit * s.sums + s.skip * s.x
def stateSums : Tensor := (s.onMembers * s.paired * earlier (s.x * ofB s.bc)).summed (keys ++ members)
/-- **The scan.** -/
def value : P Tensor := s.store "scan_y" s.y s.x.axes

/-! Each step only moves brackets. It names a partial sum under the claim's own weights. -/
def fits (more : Axes) : Bool := let H := byToken scanHeads
  s.all.all (fun a => proper a.axes ∧ a.terms.all (·.vars.all fun v => v.copy ≠ 0 ∨ v ∈ a.axes)) ∧
  proper (H ++ headChannels ++ keys ++ either :: states) ∧ !meets position s.onMembers.axes ∧
  (s.all.zip [H ++ more, tokens ++ ofBC, H, H, tokens ++ ofBC.take 2, H ++ keys, H, H]).all (fun (a, on) => within a.axes on) ∧
  (tokens ++ ofBC.take 2).isPerm s.unit.axes
/-- The weights of a claim on the stored sum a, as two tensors. Only the first has these axes, and it has no positions. -/
def weights (claim : Term) (a : Tensor) (axes these : Axes) : P (Tensor × Tensor) := do
  let (b, vs) := claim.factors.head!; let terms (l : List Term) := (l.filter (·.coef ≠ 0)).flatMap (·.expanded vs)
  require (b.parts ≠ [] ∧ vs = b.axes ∧ vs.isPerm axes ∧ terms b.parts == terms a.terms) "another sum"
  let (first, second) := (grouped claim.factors.tail vs).partition (meets these <| variablesOf ·)
  require (splits claim.factors.tail [([], first.flatten), ([], second.flatten)] vs ∧
    (these = position ∨ !meets position (variablesOf first.flatten))) "a weight ties axes"
  pure (parted claim these)
def byHeads (claim : Term) : P (List Term) := do
  let axes := byToken scanHeads; let (onChannels, others) ← weights claim s.y (axes ++ headChannels) headChannels
  let s := { s with x := ← stored "scan/x" ((onChannels * s.x).summed headChannels) axes }
  let weighed ← stored "scan/weighed" (others * (← s.store "scan/divided" s.sums axes)) axes
  pure (whole (s.query * ofC s.unit * weighed) ++ whole (others * s.skip * s.x))
def byStates (claim : Term) : P (List Term) := do
  let (onMembers, others) ← weights claim s.sums (byToken scanHeads) members
  let axes := tokens ++ group :: states; let s := { s with onMembers }
  pure (whole (others * (← s.store "scan/states" s.stateSums axes) * (← stored "scan/c" (ofC s.bc) axes)))
/-- The claims on the states and on C have the same weights on states, under which B and C fold together. -/
def byKeys (claim onC : Term) : P (List Term) := do
  let axes := tokens ++ group :: states
  let (onStates, rest) ← weights claim s.stateSums axes states; let (alike, ofC) ← weights onC (ofC s.bc) axes states
  require (onStates.terms == alike.terms) "unlike weights on states"
  let (onQueries, others) ← weights ⟨claim.coef, claim.factors.head! :: rest.terms.head!.factors⟩ s.stateSums axes position
  let axes := byToken scanHeads
  let reach ← stored "scan/reach" (((onQueries * s.windows).summed position).rename keys position) axes
  let weights ← stored "scan/keys" (others * s.onMembers * s.octave * reach) axes
  let only (i : ℕ) := vectorOn [either] (same · i)
  let folded : Tensor ← stored "scan/bc" ((onStates * s.bc).summed states) s.unit.axes
  let b ← stored "scan/b" (((← only 0) * s.unit * folded).summed [either]) (byToken [group])
  pure (whole (weights * s.x * b) ++ whole (ofC * (← only 1) * folded))
end Scan
def scanWays (claims : List Term) : P (List Term) := do
  let a := claims.head!.factors.head!.1
  let [x, bc, query, octave, unit, windows, skip, onMembers] := a.parts.getLast!.factors.map (opened ·.1) | throw "no scan"
  let s : Scan := ⟨x, bc, query, octave, unit, windows, skip, onMembers⟩
  require (a.parts ≠ [] ∧ s.fits (if a.name = "scan_y" then headChannels else [])) "the axes of a scan"
  match claims with
  | [claim] => if a.name = "scan_y" then s.byHeads claim else s.byStates claim
  | [claim, onC] => require (a.name ≠ "scan_y") "no way onward"; s.byKeys claim onC
  | _ => throw "no way onward"

variable (name : String) (n : Normed)
/-- Two sites, of which the first is the gate of a convolution over four tokens. -/
def convolved (recent : Tensor) (key : String) (entry : Entry) (features : Axes) : X (Tensor × Site) := do
  let [gate, other] ← siteTable s!"{name}/{key}" [scanGate, entry] features | throw key
  closeAfter 0 { tables := [gate.table] }
  let inputs := (earlier n.tensor * (← read name key)).summed channels
  gate.equals ((recent * (← read name s!"{key}_taps") * inputs).summed (tap :: keys) + (← read name s!"{key}_bias"))
  pure (gate.value, other)
/-- What the mixer adds to the stream. A row of B or C has the least unit that leaves its entries under 2 ^ 14. -/
def scan : X Tensor := do
  require (M.spans ≤ 256 ∧ volume scanHeads = M.sizes.heads ∧ 2 ∣ volume members) "the scan's sizes"
  let [z] ← siteTable s!"{name}/scan_z" [gateEntry false] ofX (slots := 0) | throw "z"
  closeAfter 0 { tables := [z.table] }
  z.equals ((n.tensor * (← read name "scan_z")).summed channels)
  let w ← steps name n; let recent ← lookingBack [tap] (3 - ·)
  let (gate, site) ← convolved name n recent "scan_x" scanX ofX
  let x ← site.nearest (gate * w.up)
  let (gate, site) ← convolved name n recent "scan_bc" scanWhole ofBC
  let floor ← statesOf (← bitTable name "floors" [either, group] 1 [("floor", 252)]) "floor"
  let counts ← bitTable name "counts" [either, group] 0 [("others", 8)]
  let bc ← stored s!"{name}/scan_bc" site.value
  site.equals (gate * floor (2 ^ 133 / 2 ^ ·))
  exact (Tensor.summed site.highest states + floor.among (· = 0) - 1 - counts "others")
  let [gated] ← siteTable s!"{name}/scan_g" [scanGated] ofX (hashed := true) | throw "g"
  let y ← Scan.value { w with x, bc, unit := floor (2 ^ · / 2 ^ 133), skip := (← read name "scan_skip") * w.down }
  let normed ← norm name "_scan" (← gated.nearest (z.value * y)) ofX.tail [group] "scan_numbers" "scan_gain"
  closeAfter 2 { tables := [gated.table, normed.words] }
  pure ((normed.tensor * (← read name "scan_out")).summed ofX)
end Readable.Mixed
