-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IntsRules.lean: the rules of the integer functions' shared steps, as functions/ints/rules.py builds them. -/
import KL.Ints
import KL.SpecOnce
namespace KL.Ints
open Spec Nemotron

@[simps] def three : Var := ⟨2, 7⟩
@[simps] def two : Var := ⟨1, 8⟩
@[simps] def eight : Var := ⟨7, 9⟩
@[simps] def planeAxis : Var := ⟨42, 10⟩
/-- Layer 0 is the start, and layer i + 1 the planner's layer i. -/
def cell (i : ℕ) (key : String) (ixs : List Ix) : Cell := ⟨⟨.cell, i, key⟩, ixs⟩
def held (i : ℕ) (key : String) (ixs : List Ix) : Ex := .leaf ⟨.cell, i, key⟩ ixs
def weight (i : ℕ) (key : String) (ixs : List Ix) : Ex := .leaf ⟨.weight, i, key⟩ ixs
def wordOf (i : ℕ) (key : String) : Ex := .sum eight (weight i key (each [eight]))
def pow2 (n : ℕ) : Ex := .num (2 ^ n)
def is (v : Var) (n : ℕ) : Ex := .tie (var v) (num n)
def whole (i : ℕ) (key : String) (ixs : List Ix) : Nm × List Ix × ℤ × ℤ := (⟨.cell, i, key⟩, ixs, -2 ^ 94, 2 ^ 94)
def tab (t : Cell) (width : ℕ) (inner : List String) (zero : List Ex) (within : List (Nm × List Ix × ℤ × ℤ) := []) : Tab :=
  ⟨t, width, inner.map (⟨.cell, t.table.layer, ·⟩), ⟨zero, [(t, width)], within⟩⟩

/-- The top bits lie at top, and the excess with its sign at first. -/
def clampRules (t : Cell) (top bits first n : ℕ) : List Ex :=
  [t.plane (first + n) * t.number top bits, t.number first n * (.num (2 ^ bits - 1) - t.number top bits - .num (2 ^ bits - 1) * t.plane (first + n))]
def beyond (t : Cell) (first n : ℕ) : Ex := t.number first (n + 1) - pow2 (n + 1) * t.plane (first + n)
def Code.rule (code : Code) (f : Var) (t : Cell) (first : ℕ) : Ex :=
  .upTo code.length fun j => is f j * (.num (code.getD j default).1 + t.form first (code.getD j default).2)

/-- A curve's planes from first on: low, above, below, over, under, gates. -/
structure Placed extends Curve where
  (first far under : ℕ)
def Placed.place (c : Placed) : Plane → ℕ
  | .low i => c.first + i
  | .above => c.first + c.low
  | .below => c.first + c.low + 1
  | .gate i => c.first + c.low + 2 + c.far + c.under + i
def Placed.last (c : Placed) : ℕ := c.place (.gate c.gates.length)
def Placed.form (c : Placed) (t : Cell) (f : Form) : Ex := .num f.1 + .total (f.2.map fun q => .num q.2 * t.plane (c.place q.1))
def Placed.overOf (c : Placed) (t : Cell) : Ex := t.number (c.first + c.low + 2) c.far
def Placed.underOf (c : Placed) (t : Cell) : Ex := t.number (c.first + c.low + 2 + c.far) c.under
def Placed.rules (c : Placed) (t : Cell) : List Ex :=
  let above := t.plane (c.place .above); let below := t.plane (c.place .below)
  [above * below, (1 - above) * c.overOf t] ++ (if c.under = 0 then [] else [(1 - below) * c.underOf t]) ++
  (List.range c.gates.length).map fun i => let f := c.form t (c.gates.getD i default) - 2 * t.plane (c.place (.gate i)); f * (f - 1)
def Placed.argument (c : Placed) (t : Cell) : Ex :=
  t.number c.first c.low + pow2 c.low * (t.plane (c.place .above) + c.overOf t - t.plane (c.place .below) - c.underOf t) - .num c.offset

def stepRules (t : Cell) : ℕ → List (ℕ × ℕ) → List Ex
  | _, [] => []
  | first, (bits, step) :: more =>
    let next := more.headD (0, 27)
    (Ex.upTo next.1 (fun k => t.plane (first + bits + k) - t.plane 27) + .upTo (next.2 - step) fun k => t.plane (step + k) - t.plane 27) *
      (.upTo bits fun k => 1 - t.plane 27 - t.plane (first + k)) :: stepRules t (first + bits) more
def stepValue (t : Cell) : ℕ → List (ℕ × ℕ) → Ex
  | _, [] => t.number 0 27 - pow2 27 * t.plane 27
  | first, (bits, step) :: more => pow2 step * (t.number first bits - .num (2 ^ bits - 1) * t.plane 27) + stepValue t (first + bits) more

section
variable (N : Norm) (B : Batch) (i : ℕ)
@[simps] def Norm.channel : Var := ⟨N.width - 1, 6⟩
def Norm.roots : Cell := cell i (N.name ++ "/length") (tok B [])
def Norm.scale : Cell := cell i (N.name ++ "/scale") (tok B [])
def Norm.short : Ex := if N.floored then (N.roots B i).number (3 * N.root + 2) N.floorBits else 0
def Norm.divisor : Ex := (N.roots B i).number 0 N.root + 1 + N.short B i
def Norm.times : Ex := (N.scale B i).number 0 N.m
/-- The tables that hold L - 1 and m; the second has more planes. V is the tensor under key. -/
def Norm.words (key : String) (more : ℕ) : Rules :=
  let V := held i key (tok B [N.channel]); let r := N.roots B i; let s := N.scale B i; let n := N.root
  let past := r.number (3 * n + 2 + N.floorBits) n
  { bits := [(r, 3 * n + 2 + if N.floored then N.floorBits + n else 0), (s, N.m + 2 * n + more)]
    zero := [r.number 0 n * r.number 0 n + r.number n (n + 1) - .sum N.channel (V * V) - wordOf i ("words/" ++ N.name ++ "_eps"),
      r.number n (n + 1) + r.number (2 * n + 1) (n + 1) - 2 * r.number 0 n,
      N.times B i * N.divisor B i + s.number N.m n - .num N.target, s.number N.m n + s.number (N.m + n) n + 1 - N.divisor B i] ++
      if N.floored then [N.short B i * past, N.divisor B i - past - wordOf i ("words/" ++ N.name ++ "_floor")] else [] }
def Norm.stream : Cell := cell i "stream" (tok B [N.channel])
def Norm.x : Ex := held i "stream/x" (tok B [N.channel])
def Norm.rest (key : String) : Tab :=
  let t := cell i "stream/rest" (tok B [N.channel])
  let past := pow2 (14 - N.top) * (t.number N.shift N.top + beyond t (N.shift + N.top) N.excess) - pow2 13 - 4
  tab t (N.shift + N.top + N.excess + 1) [] (clampRules t N.shift N.top (N.shift + N.top) N.excess ++ [
    N.times B i * held i key (tok B [N.channel]) - (t.number 0 N.shift + pow2 N.shift * past) - pow2 N.shift * (N.stream B i).number 0 (14 - N.top)])
def Norm.capped : Ex := .upTo N.spill fun k => (N.scale B i).plane (N.m + 2 * N.root + 56 + k)
def Norm.outer (key : String) : Rules :=
  let s := N.scale B i; let f := N.m + 2 * N.root; let carry := s.number (f + 32) 24; let spill := s.number (f + 56) N.spill
  .all [N.words B i key (56 + N.spill), (N.rest B i key).own, {
    bits := [(N.stream B i, 14)]
    zero := [spill * (pow2 24 - 1 - carry), wordOf i "words/gain" * N.divisor B i + pow2 31 - s.number f 32 - pow2 32 * (carry + spill),
      held i "carry" (tok B []) - carry, N.x B i - (2 * (N.stream B i).number 0 14 - pow2 14 - 7),
      (cell i "stream/rest" (tok B [N.channel])).number N.shift N.top - (N.stream B i).number (14 - N.top) N.top] }]
def Norm.table : Cell := cell i "inner" (tok B [N.channel])
def Norm.innerX : Ex := held i "inner/x" (tok B [N.channel])
/-- With a router's share, 26 more planes hold its product with x. -/
def Norm.inner (share : Option Ex) : Tab :=
  let t := N.table B i; let last := N.shift + 14 + N.excess + 1
  let whole := t.number N.shift 14 + pow2 (14 - N.top) * beyond t (N.shift + 14) N.excess - pow2 13 - 4
  tab t (last + share.elim 0 fun _ => 26) (share.elim [] fun _ => ["inner/x"]) (clampRules t (N.shift + (14 - N.top)) N.top (N.shift + 14) N.excess ++
    (N.times B i * held i "middle" (tok B [N.channel]) - (t.number 0 N.shift + pow2 N.shift * whole)) ::
    share.elim [] fun share => [N.innerX B i - (2 * t.number N.shift 14 - pow2 14 - 7), share * N.innerX B i + 2049 * pow2 14 - t.number last 26])
end

section
variable (B : Batch) (i : ℕ)
/-- A rounded tensor and its remainder, which the table's first planes hold. -/
def rounded (t : Cell) (key : String) (shift : ℕ) (y : Ex) : Ex := pow2 shift * held i key t.ixs - (y + pow2 (shift - 1) - t.number 0 shift)
def queries (Q : List Var) (shift : ℕ) (y : Ex) : Tab :=
  let t := cell i "queries" (tok B Q); tab t shift ["q"] [rounded i t "q" shift y] [whole i "q" t.ixs]
def keys (K : List Var) (shift : ℕ) (y v : Ex) : Tab :=
  let t := cell i "keys" (tok B K)
  tab t (shift + 29) ["k"] (rounded i t "k" shift y :: (v + 128 - (t.number shift 8 + 256 * (t.number (shift + 8) 15 + 512 * beyond t (shift + 23) 5 - pow2 14))) ::
    clampRules t (shift + 17) 6 (shift + 23) 5) [whole i "k" t.ixs]

variable [Fold]
/-- The bits of twice the bound on a score. -/
def topBits : ℕ := if i = 1 ∨ Fold.on then 35 else 32
def tieBits : ℕ := (32 * B.longest - 1).size
def expAt : Placed := ⟨exp, 0, topBits i - 21, 0⟩
variable (H C : List Var) [Reach]
open Reach (more)
/-- What rounding the divisor can add to attention's scale. -/
def slack : ℤ := 4236247040 * 2 ^ more
def heads : Cell := cell i "heads" (tok B H)
def scoreTable (score : Ex) : Tab :=
  let t := cell i "scores" (tiled B H); let n := topBits i
  let bound : ℤ := 2 ^ (n - 1) - 256; let ceiling := Ex.num (bound + 2 ^ 22 + 1 + 2 ^ n)
  let top := Ex.sum B.span (inRow B * ((heads B i H).number 0 n - .num bound - ceiling))
  tab t (n + 22) [] (t.plane 23 * (pow2 22 - 1 - t.number 0 22) :: (ceiling + top - later B * top - score - (expAt i).argument t) ::
    (t.plane (n + 2) - later B) :: (expAt i).rules t)
def outputRest : Tab :=
  let t := cell i "o/rest" (tok B (H ++ C))
  tab t (40 + more) [] [(heads B i H).number (topBits i + tieBits B) (19 + more) * held i "mix" t.ixs + pow2 (39 + more) - t.number 0 (40 + more) - pow2 (40 + more) * (held i "o/value" t.ixs + 128)]
/-- H are a head's axes, C those within it, and K those of v. -/
def attention (K : List Var) (score : Ex) : Rules :=
  let t := cell i "scores" (tiled B H); let w := heads B i H; let n := topBits i + tieBits B; let on key := held i key (tiled B H)
  let total := w.number (n + (19 + more)) (34 + more) + w.number (n + (19 + more) + (34 + more)) (34 + more) + 1; let seen := [Axis.tile B, Axis.keyspan B, Axis.key]
  let o := cell i "o" (tok B (H ++ C))
  .all [(scoreTable B i H score).own, (outputRest B i H C).own, {
    bits := [(w, n + (87 + 3 * more)), (o, 16)]
    zero := [on "coarse" - (expAt i).form t coarse, on "fine" - (expAt i).form t fine, on "at_top" - t.plane 23, on "P" - on "coarse" * on "fine",
      (inRow B * on "at_top").sums [Axis.tile B, Axis.key] - 1 - w.number (topBits i) (tieBits B),
      2 * (triangle B * on "P").sums seen - total,
      (2 * w.number n (19 + more) - 1) * total + 2 * w.number (n + (19 + more)) (34 + more) - 4 * weight i "words/o" (each H),
      held i "mix" o.ixs - (triangle B * on "P" * held i "v" (earlier B K)).sums seen,
      held i "o/value" o.ixs - (o.number 0 16 - pow2 15 - 128)] }]

/-- The neurons of a half, by group and number in it. Their up sums are stored as u. -/
def neurons (half : String) (g j : Ix) (gate : Ex) : Tab :=
  let t := cell i (half ++ "neurons") (B.token ++ [g, j]); let on key := held i (half ++ key) t.ixs
  let coef f k := weight i ("words/" ++ half ++ "silu") [g, .num f, .num k]
  let form f := coef f 0 + .upTo 42 fun k => coef f (k + 1) * t.plane k
  tab t 64 (["a", "b", "s", "h"].map (half ++ ·)) ((96 * gate - (1 + weight i ("words/" ++ half ++ "times") [g]) * stepValue t 28 stages) ::
    (on "a" - form 0) :: (on "b" - form 1) :: (on "s" - (on "a" * on "b" + form 2)) ::
    (pow2 22 * on "h" - (on "s" * on "u" + pow2 21 - t.number 42 22)) :: stepRules t 28 stages) [whole i (half ++ "h") t.ixs]
/-- The one-time rule on the forms' coefficients. -/
def siluRoom (half : String) (g : Var) : Ex :=
  let coef := weight i ("words/" ++ half ++ "silu") (each [g, three, planeAxis])
  is three 0 * pow2 38 + is three 1 * pow2 20 + is three 2 * pow2 52 - 43 * .sum planeAxis (coef * coef) - weight i ("words/" ++ half ++ "silu_room") (each [g, three])
/-- The gate's scale divides 96. -/
def timesSet (half : String) (g : Var) : Ex := [5, 7, 11, 15, 23, 31, 47, 95].foldr (fun v x => (weight i ("words/" ++ half ++ "times") (each [g]) - .num v) * x) 1
end

def gaugeFine : List (List ℤ) := [[96, 128], [320, -256]]
def gaugeFinest : List (List ℤ) := [[96, 96, 112], [64, -64, 0], [128, 128, -192]]
def gauged (G : List (List ℤ)) (line : List ℕ → ℤ) (a c : ℕ) : ℤ := ∑ j ∈ Finset.range G.length, (G.getD a []).getD j 0 * line [j, c]
def Capped (G : List (List ℤ)) (width : ℕ) (cap : ℤ) (line : List ℕ → ℤ) : Prop := ∑ a ∈ Finset.range G.length, ∑ c ∈ Finset.range width, gauged G line a c ^ 2 ≤ cap
/-- A matrix on features whose lines are short under the code's gauge. -/
structure Cap where
  key : String
  lines : List Var
  gauge : List (List ℤ)
  channel : Var
  cap : ℤ
@[simps] def gaugeAxis (n : ℕ) : Var := ⟨n - 1, 34⟩
def Cap.rules (i : ℕ) (q : Cap) : Rules :=
  let n := q.gauge.length; let y := held i (q.key ++ "/ints_gauge") (each (q.lines ++ [gaugeAxis n, q.channel]))
  .all [{zero := [y - .upTo n fun a => is (gaugeAxis n) a * .upTo n fun j => .num ((q.gauge.getD a []).getD j 0) * weight i q.key (each q.lines ++ [.num j, .on [q.channel]])]},
    room ⟨.cell, i, q.key ++ "/limbs0"⟩ q.lines 6 (.num q.cap - (y * y).sums [gaugeAxis n, q.channel])]
def Cap.Holds (q : Cap) (w : Layer) : Prop := ∀ l, List.Forall₂ (· ≤ ·) l (tops q.lines) → Capped q.gauge (q.channel.top + 1) q.cap fun k => w q.key (l ++ k)
end KL.Ints
