-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the commit proof of a class states beside ranges: facts on words and masks (spec/HIDING.md, section 6). -/
import Protocol.Format
import Protocol.Hiding.Kinds
namespace Readable.Menu
open List Model Format

def cutAt (marks : List Char) (s : String) : List String := (s.toList.splitOnP (· ∈ marks)).map .ofList
def numberIn (s : String) : Option ℕ :=
  let l := s.toList; if l ≠ [] ∧ l.all Char.isDigit then some (Nat.ofDigitChars 10 l 0) else none
/-- A list of words. -/
scoped macro "keys! " s:str : term => pure (Lean.quote (s.getString.splitOn " "))
/-- The parts of a name, the last first. -/
def backwards (name : String) : List String := (cutAt ['/'] name).reverse
def without (front key : String) : String := .ofList ((key.toList.dropPrefix? front.toList).getD key.toList)
/-- The bits of words, by the last part of their names. -/
def bitsOf (name : List String) : ℕ := if name = ["gain", "model"] then 7 else (([
  (1, keys! "turns heats last pick still flat q_together k_together q_squared k_squared"), (7, keys! "times gates half_root"),
  (8, keys! "heads_root dense_root wide"), (11, keys! "loudness"), (12, keys! "warm"),
  (14, keys! "cos sin root turn start_count"),
  (16, keys! "q k often largest o_line second_o_line"),
  (19, keys! "q_least k_least"),
  (20, keys! "plain_q plain_k plain_o plain_down q_factor k_factor o_factor down_factor"),
  (24, keys! "curve peaks head_sum"), (25, keys! "silu"), (27, keys! "farthest"),
  (28, keys! "down_line"), (31, keys! "h_length"), (33, keys! "group_epsilon"),
  (34, keys! "inner_floor outer_floor"),
  (38, keys! "far far_most rule"), (40, keys! "q_reach k_reach loudest"),
  (44, keys! "o gain cap inner_cap q_most k_most head_cap"),
  (46, keys! "bias lift q_root k_root o_root down_root"), (47, keys! "span_cos span_sin"),
  (48, keys! "within_cos within_sin step_cos step_sin"),
  (56, keys! "middle end longest"), (60, keys! "q_target k_target o_target down_target"), (69, keys! "start_epsilon"),
  (90, keys! "inner_eps outer_eps q_eps k_eps o_eps down_eps")
  ].find? (without "routed_" name.head! ∈ ·.2)).map (·.1)).getD 22
def fitted (name : String) (axes : Axes) : P Tensor := wordsOf name axes (bitsOf (backwards name))
/-- The least and the largest value. Long words have two parts. -/
def wordRange (name : String) : ℤ × ℤ := let name := backwards name
  if name.head! = "low" then (0, 2 ^ 48 - 1) else if name.head! = "high" then (0, 2 ^ (bitsOf name.tail - 48) - 1) else
  let least := if ["cos", "sin", "silu"].any (name.head!.endsWith ·) then -2 ^ (bitsOf name - 1) else 0
  (least, least + 2 ^ bitsOf name - 1)
/-- Bounds on the hybrid family's entries, within what their bytes hold. -/
def largestEntry : List (String × ℤ) := [("step_scale", 31), ("floor", 9), ("x_bias", 5000000), ("bc_bias", 2 ^ 22),
  ("z_scale", 64), ("bonus", 2 ^ 22), ("expert_scale", 640), ("shared_down_scale", 3900), ("wide_out_keep", 4096),
  ("out_keep", 256), ("o_keep", 256), ("shared_down_keep", 256)]
def embedded : ℕ := 2 ^ 22 + 32896
/-- The same for weights that are committed in so many bits. -/
def weightRange (name : String) (bits : ℕ) : ℤ × ℤ :=
  let key := (backwards name).head!; let family := (backwards name).tail.head!; let ones : ℤ := 2 ^ bits / 255
  let own := [("o", 10), ("second_o", 10), ("down", 10), ("router", 16), ("first_k", 23), ("first_v", 23), ("lines", 15)]
  let half : ℤ := 2 ^ ((own.lookup (without "routed_" key)).getD 8 - 1)
  if family = "embedding" then (-embedded, 2 ^ 22 + 32639) else if key = "unused" then (0, 1) else
  if family ≠ "super" then (-half, half - 1) else if key.endsWith "_least" then (0, 2 ^ 22) else
  (largestEntry.lookup key).elim (-128 * ones, 127 * ones) fun bound => (-bound, bound)
/-- The sets that show it. A tensor of three bytes may be committed as two, its lower two bytes and its third: then a range of
whole runs of 2 ^ 16 is one set for each. -/
def setsOf (name : String) (bits : ℕ) (inTwo : Bool) : List (ℤ × ℤ) := let (least, most) := weightRange name bits
  if !inTwo then if most - least < 2 ^ 16 then [(least, most)] else []
  else if 2 ^ 16 ∣ least + 32896 ∧ 2 ^ 16 ∣ most - 32639 then [(-32896, 32639), ((least + 32896) / 2 ^ 16, most / 2 ^ 16)] else []

structure Facts where
  /-- The tensors that are committed as two. -/
  doubled : List String
  /-- Tensors of words that are 0. -/
  identities : Array Tensor := #[]
  copies : Assoc String Atom := {}
abbrev G := StateT Facts Format.Stating
variable [M : Outline]
def holds (a : Tensor) : G Unit :=
  if a.reads ≠ [] then Format.rule a else if a.terms = [] then pure () else
    modify fun s => { s with identities := s.identities.push a.on }
def inRange (w : Atom) : G Unit := do
  let sets := setsOf w.name w.bits (w.name ∈ (← get).doubled); let (least, most) := weightRange w.name w.bits
  if sets = [] then between w least most else
    for ((least, most), mark) in sets.zip ["", "^"] do member { w with name := w.name ++ mark } least most
/-- A bound on it counts only where these axes are live. -/
def confinedTo (on : Axes) (a : Tensor) : P Tensor := do
  require ((among on a.axes).all fun v => (among (a.sized true) (bare [v])).any (v.masks ⊆ ·.masks)) "a mask is missing"; pure a
/-- A committed copy of words. Its products are the prover's work, and not the circuit's. -/
def copyOfWords (name : String) (word : Tensor) : G Tensor := do
  if let some x := (← get).copies[name]?.filter (·.sized = word.written) then return x
  let (least, most) := wordRange name
  let value := (← number word.written (most - least)) + least; let x ← stored "copy" value word.written
  Format.rule (word - value); modify fun s => { s with copies := s.copies.insert name x }; pure x

/-- The masks of an axis, as numbers on all its entries; their first entry; and how many entries of these axes are live. -/
def liveOn (a : Axis) : P Tensor := return ↑(← maskOn a.masks { a with masks := [] })
def begun (a : Axis) : P Tensor := return (← liveOn a).fix (bare [a]) 0
def entries (axes : Axes) : P Tensor :=
  axes.foldlM (init := 1) fun n a => return n * (← if a.masks = [] then pure ↑a.size else (·.summed [a]) <$> liveOn a)
/-- 1 if this switch is on. -/
def isOn (switch : String) : P Tensor := do entries [← bounded "all1" 1 switch]
/-- Where the switch is on, b - a has at most so many bits. -/
def atMost (switch : String) (on : Axes) (a b : Tensor) (bits : ℕ) : G Unit := do
  notNegative (← confinedTo on ((← isOn switch) * (b - a))) (2 ^ bits - 1)
def everything (a : Tensor) : Tensor := a.summed a.axes
/-- On an axis that is one shorter. -/
def shifted (a : Tensor) (on : Axis) (first : ℕ) : P Tensor :=
  return (↑(← mapOf [axis (on.name ++ "_but_one") (on.size - 1)] [on] (range' first (on.size - 1))) * a).summed [on]

/-- **Tables of angles** on (before, span, position in it, after) follow from a turn z and an amplitude for each pair of
coordinates, as rounded complex products: within a span by z, and from span to span by z ^ 32. A pair turns, or is 0. -/
def angles (family : String) (before after : Axes) (span : Axis) : G Unit := do
  let both (key : String) (on : Axes) := ["cos", "sin"].mapM fun part =>
    fitted s!"model/{family}/{key}{part}" (before ++ on ++ after)
  let within ← both "within_" [pos]; let step ← both "step_" []; let spans ← both "span_" [span]
  let one := within[0]!.fix [pos] 0; let z := within.map (·.fix [pos] 1)
  let rounded (a b product : List Tensor) (bits : ℕ) : G Unit := do
    for (x, y) in [a[0]! * b[0]! - a[1]! * b[1]!, a[0]! * b[1]! + a[1]! * b[0]!].zip product do
      notNegative ((x + 2 ^ (bits - 1) - 2 ^ bits * y) * 2 ^ (roundUp bits 7 - bits)) (2 ^ roundUp bits 7 - 1)
  for zero in [one * (one - 2 ^ 46), within[1]!.fix [pos] 0, spans[1]!.fix [span] 0] do holds zero
  notNegative (2 ^ 6 * spans[0]!.fix [span] 0 - one) (2 ^ 56 - 1)
  notNegative (z[0]! * z[0]! + z[1]! * z[1]! - one * one + 2 ^ 48) (2 ^ 49 - 1)
  rounded (← within.mapM (shifted · pos 0)) z (← within.mapM (shifted · pos 1)) 46
  rounded (within.map (·.fix [pos] 31)) z step 46
  rounded (← spans.mapM (shifted · span 0)) step (← spans.mapM (shifted · span 1)) 46
  rounded spans within (← both "" [span, pos]) 77
end Readable.Menu
