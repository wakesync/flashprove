-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The scan of a state space block, and the way that claims on it go on:

  value(i, head, channel) = skip x(i) + the sum over keys j and two windows of window(i, j) weight(j) (c(i) . b(j)) x(j)

The first window runs from the first edge to the token itself, and the second from the second edge up to the first.
Each step only moves brackets in this sum. It names a partial sum under the claims' own weights, so that no array has an entry
for every pair of tokens. -/
import Protocol.Hiding.Steps
namespace Readable.Menu.Hybrid
open List Model
variable [M : Outline] [B : Bounds]

def opened (a : Atom) : Tensor := ⟨a.axes, a.parts⟩
def whole (a : Tensor) : List Term := (a.summed a.axes).terms
/-- A claim's weights as two tensors. Only the first has these axes, and the second has the numbers. -/
def parted (claim : Term) (these : Axes) : Tensor × Tensor :=
  let axes := claim.factors.head!.2
  let (first, second) := (grouped claim.factors.tail axes).partition (meets (bare these) <| variablesOf ·)
  let tensor (x : Term) : Tensor := ⟨axes.filter (· ∈ x.vars), [TermOf.times ⟨1, []⟩ x (axes.zip axes)]⟩
  (tensor ⟨1, first.flatten⟩, tensor ⟨claim.coef, second.flatten⟩)

/-! ## The same steps, where they only move brackets -/
def opens (a : Atom) : P Tensor := do
  require (a.kind matches .named _ ∧ a.sized = a.axes ∧ a.parts.all (·.vars.all fun v => v.copy = 0 → v ∈ a.axes)) "no name"
  pure (opened a)
def sumOver (a : Tensor) (axes := a.axes) : P Tensor := do
  require ((among a.sized (bare axes)).all fun v => v.masks = [] ∨ a.terms.all (within (bare [v]) ·.vars)) "a masked sum"
  pure (a.summed axes)
def sumOf (xs : List Tensor) : Tensor := ⟨(xs.flatMap (·.axes)).eraseDups, xs.flatMap (·.terms)⟩
def weighing (weights a : Tensor) : P Tensor := do require (weights.reads = []) "secret weights"; pure (weights * a)
def known (a : Tensor) (axes : Axes) : P Atom := do
  require (a.reads = [] ∧ within a.axes (bare axes)) "the axes of weights"; publicSum a.terms axes
/-- The first weights have no axes among apart. -/
def parts (claim : Term) (these : Axes) (apart : Axes := []) : P (Tensor × Tensor) := do
  let axes := claim.factors.head!.2; let x := parted claim these
  let (first, second) := (grouped claim.factors.tail axes).partition (meets (bare these) <| variablesOf ·)
  require (splits claim.factors.tail [([], first.flatten), ([], second.flatten)] axes ∧ !meets apart x.1.axes) "weights"
  pure x

/-! ## Partial sums -/
def name (a : Tensor) (beside : List Atom := []) : P Atom := return { ← stored "scan/part" a a.axes with beside }
/-- A span and its two digits. -/
def digitsOfSpan : Atom :=
  { name := "map", axes := keySpan :: spanDigits, kind := .map 1 fun i => same i.head! (flat spanDigits i.tail) }
def byEdges (past ahead chunks : Atom) : P Tensor :=
  return sumOf [past, ← sumOver (digitsOfSpan * ahead) (edge :: spanDigits), ← sumOver chunks [edge]]
/-- window(i, j). A key lies ahead of an edge by the first digit in which they differ. -/
def windows (hots : List Tensor) : P Atom := do
  let pairs (a b : Axes) (f : ℕ → ℕ → Bool) := sparse (a ++ b) fun i => f (i / volume b) (i % volume b)
  let past := sumOf [← pairs [keySpan] [span] (· < ·), (← pairs [keySpan] [span] (· = ·)) * (← pairs [key] [pos] (· ≤ ·))]
  let past ← (if !far then pure past else return sumOf [← pairs keyChunks chunkAxes (B.order[·]! < B.order[·]!),
    ← weighing (← pairs keyChunks chunkAxes (· = ·)) past])
  let past ← weighing (← numbers [window] [1, 0]) past; let signs : Tensor ← numbers [window, edge] [-1, 0, 1, -1]
  let (ahead, _) ← (hots.zip edgeDigits).foldlM (init := ([], 1)) fun (ahead, equal) (hot, _, _, digit, own) => return (
    ahead ++ [equal * (← sumOver (hot * (← pairs digit [mark] (own[·]! < ·))) [mark])],
    equal * (← sumOver (hot * (← pairs digit [mark] (own[·]! = ·))) [mark]))
  let chunks ← weighing signs (sumOf (ahead.take far.toNat)); let ahead ← weighing signs (sumOf (ahead.drop far.toNat))
  if M.spans ≤ 32 then name (sumOf [past, ← sumOver ahead [edge]]) else
    let past ← name past; let ahead ← name ahead; let chunks ← name chunks
    name (← byEdges past ahead chunks) [past, ahead, chunks]
variable (m : View)
def partOf (x : Atom) : Axes := [x.axes[1]!]
def byPart (part : Axes) : Axes := card :: part ++ (wordAxes m mixerHeads).tail
/-- Some tensors have just these axes, and the others no more than these. -/
def fits (part : Axes) (just most : List (Atom × Axes)) : P Unit := require (
  proper (part ++ bare (wordAxes m mixerHeads) ++ window :: side :: edge :: keys ++ headChannels ++ states ++ spanDigits) ∧
  M.spanAxes = [Model.span] ∧ bare [m.slot] = [slot] ∧ m.slot.masks.all (·.switch.isSome) ∧
  [slot, B.group, B.member].all (·.size > 1) ∧
  just.all (fun (a, axes) => a.sized = axes) ∧ most.all fun (a, axes) => within a.axes (bare axes)) "the axes of a scan"
def atKey (x bc weights : Atom) : Tensor := earlier (weights * Tensor.fix bc [side] 0 * x)
def later (W : Atom) : Tensor := Tensor.rename W (text ++ keys) (keys ++ text)
/-- What a partial sum is, and its axes. -/
def meaning (way : ℕ) (x y z weights W : Atom) : P (Tensor × Axes) := do
  let H := wordAxes m mixerHeads; let G := m.tokens ++ B.group :: states; let pairs := window :: keys
  let windowed := wordAxes m (mixerHeads ++ [window])
  if way = 4 then -- y and z weigh heads and groups
    fits m [] [(y, H)] [(z, H), (W, pairs ++ H)]
    return (← sumOver (later W * earlier (y * z)) keys, windowed)
  if way = 1 then -- y is skip, and z has b and c
    fits m [] [(x, m.tokens ++ mixerHeads ++ headChannels)] [(y, H), (z, side :: G), (weights, windowed), (W, pairs ++ H)]
    return (sumOf [y * x, ← sumOver (W * atKey x z weights * Tensor.fix z [side] 1) (pairs ++ states)], x.sized)
  fits m (partOf x) [(x, byPart m (partOf x)), (weights, windowed)] [(y, x.axes), (z, side :: G), (W, pairs ++ H)]
  if way = 2 then return (← sumOver (y * W * atKey x z weights) (partOf x ++ mixerHeads.tail ++ pairs), G)
  require (z.sized = wordAxes m [B.group]) "the axes of a scan"
  pure (← sumOver (weights * later W * earlier (y * z)) pairs, x.sized)
/-- Claims on it go the way of this number. -/
def partialSum (name : String) (way : ℕ) (x y z weights W : Atom) : P Atom := do
  let (a, axes) ← meaning m way x y z weights W
  pure { ← stored name a axes with kind := .named (way > 1), way, beside := [x, y, z, weights, W] }
def viewOf (a : Atom) : View := { (default : View) with slot := (a.sized.find? (·.name = "slot")).get! }
def scan (x bc weights : Atom) (skip : Tensor) (hots : List Tensor) : P Atom := do
  fits (viewOf x) [] [] []
  partialSum (viewOf x) "scan/value" 1 x (← name skip) bc weights (← windows hots)

/-! ## The ways -/
/-- The claims' weights are a sum of parts, each (any on tokens and heads) x (any on cards and channels). A queried place may be
half a head. Folding the channels and heads of each group leaves it one vector of states. -/
def byStates (claims : List Term) (x skip bc weights W : Atom) : P (List Term) := do
  let claims ← claims.mapM (parts · (slot :: text)); let halves (a : Tensor) := (headChannels.take 1).filter (· ∈ a.axes)
  let firsts := (claims.map (volume <| halves ·.1)).scanl (· + ·) 0; let part := axis s!"part{firsts.getLast!}" firsts.getLast!
  let parts ← (claims.zip firsts).mapM fun ((onTokens, onChannels), first) => do
    let half := halves onTokens; let which : Tensor ← knownOn (half ++ [part]) fun i => same i.getLast! (first + flat half i)
    let axes := wordAxes m (if meets (bare mixerHeads.tail ++ half) onTokens.axes then mixerHeads else [B.group])
    pure (← sumOver (which * (← known onTokens (card :: half ++ axes.tail))) half, which * onChannels)
  let onHeads := sumOf (parts.map (·.1))
  let onChannels : Tensor ← known (sumOf (parts.map (·.2))) (card :: part :: mixerHeads.drop far.toNat ++ headChannels)
  let x ← stored "scan/channels" (← sumOver (onChannels * x) headChannels) (byPart m [part])
  let sums ← partialSum m "scan/states" 2 x (← name onHeads) bc weights W
  pure ((← sumOver (sums * (← stored "scan/c" (Tensor.fix bc [side] 1) sums.sized))).terms ++
    (← sumOver (x * (← stored "scan/skipped" (← weighing onHeads (← opens skip)) x.sized))).terms)
/-- States are sums over keys of b, x and each key's total weight. -/
def byKeys (claim : Term) (x onHeads bc weights W : Atom) : P Tensor := do
  let (onStates, onGroups) ← parts claim states text; let axes := wordAxes m [B.group]
  let sums ← partialSum m "scan/keys" 3 x onHeads (← known onGroups axes) weights W
  pure (sums * x * (← stored "scan/b" (← sumOver (onStates * Tensor.fix bc [side] 0) states) axes))
/-- That is the key's weight times the total weight of the tokens whose windows reach it. -/
def byWindows (claim : Term) (x onHeads groups weights W : Atom) : P Tensor := do
  let (onParts, others) ← parts claim (partOf x) text
  let heads ← known (← sumOver (← weighing onParts (← opens onHeads)) (partOf x)) (wordAxes m mixerHeads)
  pure (others * (← partialSum m "scan/reach" 4 x heads groups weights W) * weights)
/-- The weight on spans is eq at a point, and so a product of one for each digit. -/
def byDigits (onKeys : Tensor) : P Tensor := do
  let ([(spans, vs)], others) := onKeys.terms.head!.factors.partition (meets [span] ·.2) | throw "digits"
  let digit (a : Axis) (r : List Coin) : P Tensor := do pure (← knownOn [a] (← eqArray r a.size))
  require (spans.point.length = log2 M.spans ∧ 32 ∣ M.spans ∧ vs = [Model.span] ∧ spans.origin.2.2 = 0 ∧
    spans.kind matches .known _ ∧ spans.sized = spans.axes ∧ 32 < M.spans ∧ onKeys.terms.map (·.coef) = [1]) "digits"
  pure (earlier ⟨onKeys.axes.erase span, [⟨1, others⟩]⟩ *
    (← digit spanDigits[1]! (spans.point.take 5)) * (← digit spanDigits[0]! (spans.point.drop 5)))
/-- For each token, the weights on the keys in its windows. -/
def byTokens (claim : Term) (heads groups W : Atom) : P Tensor := do
  let (weights, others) ← parts claim (window :: text)
  let weights := if far then weights * ones B.group else weights
  let onKeys := earlier (weights * (← knownOn [span] 1))
  let seen (weights : Tensor) (a : Atom) (axes : Axes) := do sumOver (← weighing weights (← opens a)) (window :: axes)
  let seen ← if let [past, ahead, chunks] := W.beside then do
      require (keySpan ∉ ahead.axes ∧ [past, ahead, chunks].all (proper ·.axes)) "windows"
      let all ← byEdges past ahead chunks; require ((← opens W).terms == all.terms ∧ within all.axes W.axes) "windows"
      pure (sumOf [← seen onKeys past keys, ← seen (← byDigits weights) ahead (edge :: key :: spanDigits ++ keyChunks),
        ← seen onKeys chunks (edge :: keys)])
    else seen onKeys W keys
  pure (others * (heads * groups) * (← stored "scan/seen" seen (wordAxes m mixerHeads)))
def claimsOn (claims : List Term) (a : Atom) (is : Tensor) (axes : Axes) : Bool :=
  claims.all (fun x => x.secrets == [(a, a.axes)] ∧ x.factors.head!.1.secret) ∧ a.kind matches .named _ ∧
    a.parts == is.terms ∧ a.sized = axes ∧ within is.axes a.axes
/-- All claims on a scan's value go on together, and those on partial sums one by one. -/
def scanWays (claims : List Term) : P (List Term) := do
  let a := claims.head!.factors.head!.1; let m := viewOf a
  let [x, y, z, weights, W] := a.beside | throw "no way onward"
  let (is, axes) ← meaning m a.way x y z weights W
  require (claimsOn claims a is axes) "no claims on a scan"
  if a.way = 1 then return ← byStates m claims x y z weights W
  require (claims.length = 1) "several claims"; let claim := claims.head!
  let next ← if a.way = 4 then byTokens m claim y z W else if a.way = 2 then byKeys m claim x y z weights W
    else byWindows m claim x y z weights W
  pure (← sumOver next).terms
end Readable.Menu.Hybrid
