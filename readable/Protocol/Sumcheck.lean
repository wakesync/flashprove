-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The sum-check, with the masks of ePrint 2026/391, Definition 6.1 (spec/MACHINE.md, section 6). -/
import Protocol.Masks
namespace Readable
open KL List

/-- An axis of a summand. Bit b of its index is the variable of round first + b. -/
structure Dim where
  size : ℕ
  first : ℕ
deriving Inhabited
def Dim.rounds (d : Dim) : List ℕ := range' d.first (log2 d.size)
def Dim.point (d : Dim) (r : List Coin) : List Coin := (r.drop d.first).take (log2 d.size)
/-- Axes one after the other from round first on, the last axis first. -/
def stacked (sizes : List ℕ) (first := 0) : List Dim :=
  sizes.mapIdx fun i n => ⟨n, first + ((sizes.drop (i + 1)).map log2).sum⟩
/-- A product of arrays, summed over all axes. An operand lists the numbers of its axes, and is extended multilinearly in these.
The caller has taken this term off the running claim. -/
structure Summand where
  dims : List Dim
  known : List (List ℕ × (List Ix → Ex)) := []
  /-- The distinct operands that aren't evaluated here, each with its power. Callers' comments name them, in this order. -/
  unknown : List (List ℕ × ℕ)
  /-- Further axes stay summed. Then nothing is evaluated or masked, and all operands stay in one term. Only Fold uses this. -/
  kept : Bool := false
  /-- An axis of 32 lanes, which large operands extend along nodes (laneWeights). -/
  lanes : Option ℕ := none
  /-- Axis 0 is the card, which has the last rounds. -/
  byCard : Bool := false
deriving Inhabited
/-- Weights w times the power of a secret of the same shape, whose first axis is the card. -/
def Summand.dense (w : Arr) (power := 1) : Summand :=
  { byCard := true, dims := stacked w.shape, known := [(range w.shape.length, w)], unknown := [(range w.shape.length, power)] }
/-- What is left of a summand: for each unknown operand, the term coef x its entries x the weights of its axes. -/
structure Reduced where
  coefs : List Ex
  weights : List Arr
  /-- The coins of each axis. -/
  points : List (List Coin)
deriving Inhabited
def Reduced.coef (x : Reduced) (i := 0) : Ex := x.coefs[i]!
def Reduced.eq (x : Reduced) (axis : ℕ) (i : Ix) : Ex := x.weights[axis]! [i]
/-- The last operands are these advised arrays. Returns what is left without them, and their terms. -/
def Reduced.unveiled (x : Reduced) (advised : List (List ℕ × Arr)) : Reduced × Ex := let n := x.coefs.length - advised.length
  ({ x with coefs := x.coefs.take n }, total (advised.mapIdx fun i (axes, a) =>
    .overAll a.shape fun is => x.coef (n + i) * product (axes.zipWith x.eq is) * a is))
namespace Summand
variable (s : Summand)
def masked : Bool := !s.kept && (s.unknown.map (·.2)).sum > 1
/-- The rounds that bind an axis. In each other round the summand gains the variable as a factor. -/
def bound : List ℕ := s.dims.flatMap (·.rounds)
def has (axes : List ℕ) (a : ℕ) : Bool := axes.any fun i => a ∈ s.dims[i]!.rounds
def operands : List (List ℕ × ℕ) := s.known.map (·.1, 1) ++ s.unknown
def degreeAt (a : ℕ) : ℕ := ((s.operands.filter (s.has ·.1 a)).map (·.2)).sum
/-- A masked operand gains a multiple of X^2 - X in the last round. -/
def lastDegree (a : ℕ) (padded : Bool) : ℕ := (if s.degreeAt a = 0 then 1 else 0) +
  if s.masked && padded then s.known.countP (s.has ·.1 a) + 2 * (s.unknown.map (·.2)).sum else s.degreeAt a
def arrays : List (List ℕ × Arr) := s.known.map fun (axes, x) => (axes, ⟨axes.map (s.dims[·]!.size), x⟩)
/-- Advised operands are masked like secret ones, behind these. Returns them too. -/
def veiled (picked : ℕ → Bool) : Summand × List (List ℕ × Arr) :=
  let (advised, known) := s.arrays.zipIdx.partition (picked ·.2)
  ({ s with known := known.map fun q => (q.1.1, q.1.2), unknown := s.unknown ++ advised.map (·.1.1, 1) }, advised.map (·.1))
/-- The rounds that it needs. -/
def rounds : ℕ := let ends (ds : List Dim) := (ds.map fun d => d.first + log2 d.size).foldl max 0
  if s.byCard then ends s.dims.tail + log2 s.dims.head!.size else ends s.dims
/-- Inner masks sit on the last round's variable, so a product of secrets must have it.
A product of numbers gets an axis, with the weights 1 and 0. -/
def placed (rounds : ℕ) : Summand :=
  if s.byCard then { s with dims := s.dims.modifyHead fun d => { d with first := rounds - log2 d.size } }
  else if !s.masked then s else if s.bound = [] then
    { s with dims := s.dims ++ [⟨2, rounds - 1⟩], known := ([s.dims.length], (same ·.head! 0)) :: s.known } else
  let shift := rounds - (s.bound.foldl max 0 + 1)
  { s with dims := s.dims.mapIdx fun i d => if s.lanes = some i then d else { d with first := d.first + shift } }
end Summand

/-! ## Lanes
A weight is a product of 8 or 4 multilinear factors, so two operands and a known one have degree 17. A node (u, v, s) is a point
of the projective line and a scale. They save the prover work; any weights serve that are 1 or 0 on the cube, as eq is. -/
def nodes8 : List (ℤ × ℤ × ℤ) := [(1, 1, 3), (3, 2, 6), (4, 1, 3), (3, 1, 3), (1, 0, 2), (2, 1, 2), (0, 1, 12), (-1, 1, 3)]
def nodes4 : List (ℤ × ℤ × ℤ) := [(0, 1, 1), (1, 0, 1), (1, 1, 1), (-1, 1, 2)]
/-- Factor l of the weight of lane j at corner i. The product over l is 1 if i = j, and else 0. -/
def nodeFactor (nodes : List (ℤ × ℤ × ℤ)) (l j i : ℕ) : ℤ :=
  let d (a b : ℤ × ℤ × ℤ) := a.1 * b.2.1 - b.1 * a.2.1
  if l ≠ j then d nodes[i]! nodes[l]!
  else fraction nodes[j]!.2.2 (nodes[i]!.2.2 * ((nodes.map (d nodes[i]!)).filter (· ≠ 0)).prod)
/-- In place of eq at the first five coins: each factor is extended by itself. -/
def laneWeights (r : List Coin) : W Leaf := do
  let along (nodes : List (ℤ × ℤ × ℤ)) (r : List Coin) : W (Ix → Ex) := do
    let n := nodes.length
    let extended ← (range n).mapM fun l => do
      let rows ← (range n).mapM fun j => constants ((range n).map (nodeFactor nodes l j))
      let f ← define "factor" (arr j < n, i < n; total (rows.mapIdx fun c row => same j c * row [i]))
      define "extended" (arr j < n; sum i < n; eqAt r i * f [j, i])
    pure fun j => product (extended.map (· [j]))
  let high ← along nodes4 ((r.drop 3).take 2); let low ← along nodes8 (r.take 3)
  define "lanes' weights" (arr v < 32; sum q < 4, j < 8; same v (8 * q + j) * high q * low j)
/-- Nodes have inverses modulo p only. -/
def onLanes (r : List Coin) : W Leaf := do
  if (← get).modulus.isNone then laneWeights r else define "eq" (arr v < 32; eqAt (r.take 5) v)

def degrees (rounds : ℕ) (summands : List Summand) (bare : Bool) : Degrees :=
  let most (l : List ℕ) := l.foldl max 1
  let D := most (summands.flatMap fun s => (range (rounds - 1)).map s.degreeAt)
  let last := max D (most (summands.map (·.lastDegree (rounds - 1) !bare)))
  let D := if bare then last else D
  ⟨rounds, D, if summands.any (·.lanes.isSome) then steepDegree else D, last⟩
def padsOf (summands : List Summand) : ℕ := ((summands.filter (·.masked)).map (·.unknown.length)).sum

def Summand.alongNodes (s : Summand) (axes : List ℕ) (a : ℕ) : Bool := s.lanes = some a ∧ axes.countP (s.dims[·]!.size > 1) > 1
/-- A bound on the degree in round a. Weights along nodes have degree 8, and inner masks degree 2 where the round is padded. -/
def Summand.degree (s : Summand) (a : ℕ) (padded : Bool) : ℕ :=
  let own (axes : List ℕ) (nodes : ℕ → Bool) := if s.has (axes.filter nodes) a then 8 else if s.has axes a then 1 else 0
  (if a ∈ s.bound then 0 else 1) + (s.known.map fun q => own q.1 (s.alongNodes q.1)).sum +
    (s.unknown.map fun q => q.2 * max (own q.1 (s.lanes = some ·)) (if padded ∧ s.masked then 2 else 0)).sum
/-- Each round binds at most one axis, each axis has an operand or fills its rounds, and messages have room for the degrees. -/
def Summand.fits (s : Summand) (g : Degrees) (padded : Bool) : Bool :=
  !s.kept ∧ s.unknown ≠ [] ∧ s.bound.Nodup ∧ (∀ a ∈ s.bound, a < g.rounds) ∧
  (∀ q ∈ s.operands, 0 < q.2 ∧ q.1.Nodup ∧ ∀ i ∈ q.1, i < s.dims.length) ∧
  (∀ q ∈ s.dims.zipIdx, q.1.size = 2 ^ log2 q.1.size ∨ s.operands.any (q.2 ∈ ·.1)) ∧
  s.lanes.all (fun i => s.dims[i]!.size = 32 ∧ s.dims[i]!.first = 0) ∧
  (range g.rounds).all fun a => s.degree a (padded ∧ a + 1 = g.rounds) ≤ g.at' a

/-- Evaluates the known operands at r. The masked values of a product of secrets, from number u on, take its place, and are
batched in; their pads are the masks from number pads + u on. -/
def Summand.reduce (s : Summand) (r : List Coin) (scale : Ex) (masks : Option Secret) (pads : ℕ) (values : Leaf)
    (etas : List Coin) (u : ℕ) : P Reduced := do
  let weights ← s.dims.zipIdx.mapM fun (d, i) =>
    if s.lanes = some i then do pure ⟨[32], ← onLanes r⟩ else eqArray (d.point r) d.size
  let value (axes : List ℕ) (x : List Ix → Ex) : Ex := .overAll (axes.map (s.dims[·]!.size)) fun is =>
    x is * product (axes.zipWith (fun a i => if s.alongNodes axes a then weights[a]! [i] else eqAt (s.dims[a]!.point r) i) is)
  let missing := (r.zipIdx.filter (·.2 ∉ s.bound)).map (·.1)
  let known := if s.kept then 1 else product (s.known.map fun q => value q.1 q.2)
  let coef ← define "coef" (arr ; scale * productOf missing * known)
  unless s.masked do return ⟨[coef []], weights, s.dims.map (·.point r)⟩
  addKnown (coef [] * product (s.unknown.zipIdx.flatMap fun ((_, e), i) => replicate e (values [↑(u + i)])))
  let coefs ← (range' u s.unknown.length).mapM fun (i : ℕ) => do
    let eta := etas[i]!; let last := r.getLast!
    addKnown (-(eta * values [i]))
    for m in masks do claim m fun σ => eta * (last.pow 2 - last) * σ [↑(pads + i)]
    pure eta.pow
  pure ⟨coefs, weights, s.dims.map (·.point r)⟩

structure Outcome where
  point : List Coin
  left : List Reduced
  /-- The rounds' messages, which may carry further elements behind the coefficients. -/
  messages : List Leaf
  values : Leaf
/-- One sum-check for all summands. It uses g.masks + padsOf summands committed masks, or none if it is bare.
mu is the sum of the mask polynomial U, and the rounds are for U + eps x (the summands). Round a sends the coefficients
of X^0, X^2, X^3, ...; that of X follows from h(0) + h(1). All other terms of the running claim ride along as a multiple of the
product of all variables, and keep their weights, as the claim is divided by the coins. The factors of a product are sent at
the point, under inner masks unless it is bare, and each is batched in under a coin eta, all at one risk.
The caller may take a further risk on each round's coin. -/
def sumcheck (g : Degrees) (summands : List Summand) (masks : Option Secret) (bits : ℕ) (further := 0) (risk : ℚ≥0 := 0) :
    P Outcome := do
  require (0 < g.rounds ∧ (∀ a < g.rounds, 0 < g.at' a) ∧ (masks.isSome → g.ranked)) "degrees"
  let cover := if masks.isSome then Cover.masked else .bare
  let start ← masks.toList.mapM fun _ => do
    hint "mu" (g, masks); let mu ← send "mu" [1]; toss bits
    let eps ← strings 1; hint "coin" (0, eps); pure (mu, eps)
  let (messages, r) := (← (range g.rounds).mapM fun a => do
    hint "round" (g, summands, masks, a); let h ← send "round" [g.at' a + further] false cover; toss bits
    let x ← strings 1 (risk := degreeRisk (g.at' a) + risk); hint "coin" (a + 1, x); pure (h, x)).unzip
  let eps := start.map (·.2)
  let sent ← define "public" <| arr ; -total (start.map fun (mu, _) => mu [0] * productOf r) -
    total ((messages.zip r).mapIdx fun a (h, x) => total ((0 :: range' 2 (g.at' a - 1)).mapIdx fun i n =>
      (x.pow n - .number (if n = 0 then 2 else 1) * x) * h [i] * productOf (r.drop (a + 1))))
  let inverse ← divideBy (productOf (eps ++ r))
  addKnown (inverse * sent [])
  for m in masks do
    let W ← g.weights r; let rank ← g.ranking
    claim m fun σ => sum j < g.masks, t < g.masks; inverse * W [j] * rank [j, t] * σ [t]
  hint "masked values" (g, summands, masks, r)
  let values : Leaf ← if padsOf summands = 0 then pure default
    else send "masked values" [padsOf summands] false cover <* toss bits
  let etas ← (range (padsOf summands)).mapM fun i => strings 1 (risk := if i = 0 then degreeRisk 1 else 0)
  let left ← summands.zipIdx.mapM fun (s, n) =>
    s.reduce r (inverse * productOf eps) masks g.masks values etas (padsOf (summands.take n))
  absorbKnown
  pure ⟨r, left, messages, values⟩
end Readable
