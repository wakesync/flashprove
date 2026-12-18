-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tables by token, clamps, curves and norms (functions/ints/FUNCTION.md; the function itself is KL.Ten). -/
import Protocol.Seating
namespace Readable.Model
open List
open KL.Ten (Coding Norm)
variable [M : Model]

/-- The largest run of these axes whose entries fit a place, and the other axes. It ends at most so far from the last axis. -/
def slotsAmong (axes : Axes) (fields : List (String × ℕ)) (back : ℕ) : Axes × Axes :=
  let runs := (range (back + 1)).flatMap fun k => (axes.take (axes.length - k)).tails
  let fit := runs.filter fun run => volume run * (fields.map (·.2)).sum ≤ M.rows ∧ (M.turned → query ∉ run)
  let run := fit.foldl (fun a b => if volume a < volume b then b else a) fit.head!
  (run, axes.diff run)
/-- A table with an entry for each token and index of the axes. A place belongs to one token. -/
def byToken (name : String) (axes : Axes) (fields : List (String × ℕ)) (back := 1) (hashed := false) : R Grid :=
  let (slots, chunk) := slotsAmong axes.dropLast fields back
  table name [] tokens.tail chunk slots axes.getLast! fields hashed 8 (if hashed ∧ M.rows = 256 then 256 else 0)
/-- A hashed table of a few words a token. A place has 32 tokens. -/
def words (name : String) (axes : Axes) (fields : List (String × ℕ)) : R Grid :=
  let (slots, chunk) := slotsAmong axes fields 1
  table name [] (slot :: M.spanAxes) chunk slots pos fields (hashed := true)

/-- KL.Ints.clamp holds y = top + excess to the range of top's bits, which are all 0 or all 1 unless the excess is 0. Returns the
excess. Its sign is the field's last plane. If unsigned, top's last bit tells it: under a 0 the excess is at most 0, and is laid
less 1. Planes from half the range on are kept for countClamps. -/
def clamp (t : Grid) (top : Tensor) (unsigned : Bool) : R Tensor := do
  let excess := t "excess"; let n := excess.bits.length; let held := top.bits.length
  let sign := if unsigned then 1 - top.bits.getLast! else excess.bits.getLast!
  let size := if unsigned then excess.bits else excess.bits.dropLast
  require (3 ≤ held) "a clamp holds three bits"
  if held ≤ size.length then modify fun s => { s with clamps := (t.table.id, (size.drop (held - 1)).map (· - sign)) :: s.clamps }
  if unsigned then
    t.zeroProduct (added (size.map (· - sign))) (added (top.bits.dropLast.map (1 - sign - ·)))
    return excess - (2 ^ n - 1) * sign
  t.zeroProduct sign top
  t.zeroProduct (excess.slice 0 (n - 1)) ((2 ^ held - 1) * (1 - sign) - top)
  pure (excess - 2 ^ n * sign)
/-- A gate is the upper bit of a form whose values lie from 0 to 3. -/
def gates (t : Grid) (forms : List Tensor) (field := "gates") : R Unit :=
  (forms.zip (t field).bits).forM fun (form, gate) => t.bit (form - 2 * gate)
/-- A curve on a window of 2 ^ low arguments: its fields, whose names begin with lead; the argument they spell; its forms. -/
def curveFields (c : KL.Ints.Curve) (far under : ℕ) (lead := "") : List (String × ℕ) :=
  [("low", c.low), ("above", 1), ("below", 1), ("over", far), ("under", under), ("gates", c.gates.length)].map
    (.map (lead ++ ·) id)
def curveRules (table : Grid) (c : KL.Ints.Curve) (lead := "") : R (Tensor × (KL.Ints.Form → Tensor)) := do
  let t (name : String) := table (lead ++ name)
  let form (f : KL.Ints.Form) : Tensor := f.1 + weighed (f.2.map (·.2)) (f.2.map fun q => match q.1 with
    | .low i => (t "low").plane i | .above => t "above" | .below => t "below" | .gate i => (t "gates").plane i)
  table.zeroProduct (t "above") (t "below")
  for (flag, field) in [("above", "over"), ("below", "under")] do
    unless (t field).bits.isEmpty do table.zeroProduct (1 - t flag) (t field)
  gates table (c.gates.map form) (lead ++ "gates")
  pure (t "low" + 2 ^ c.low * (t "above" + t "over" - t "below" - t "under") - c.offset, form)
/-- The bytes of a code, from the bits of the inputs. -/
def encoded (name : String) (K : Coding) (input : Tensor) : R Atom := do
  let parts := channels.take (K.parts.length - 1)
  let terms ← K.parts.flatten.zipIdx.mapM fun ((one, coefs), k) =>
    return (← mapOf [] (parts ++ (features K).take 1) [k] : Tensor) * (weighed coefs input.bits + one)
  store name ((added terms).summed parts) (features K)

/-! ## Norms -/
/-- The words root = ⌊√(|V|² + eps)⌋ and m = ⌊target / (root + 1)⌋, with what is left and what is missing to the next. -/
def normWords (name : String) (V : Tensor) (N : Norm) (more : List (String × ℕ) := []) : R (Grid × Grid) := do
  let length ← words s!"{name}/length" [] [("root", N.root), ("rest", N.root + 1), ("room", N.root + 1)]
  let scale ← words s!"{name}/scale" [] ([("m", N.m), ("rest", N.root), ("room", N.root)] ++ more)
  rule (length "root" * length "root" + length "rest" - (V * V).summed channels - N.eps)
  rule (length "rest" + length "room" - 2 * length "root")
  rule (scale "m" * (length "root" + 1) + scale "rest" - N.target)
  rule (scale "rest" + scale "room" + 1 - (length "root" + 1))
  pure (length, scale)
/-- A code has three bits under those that the features read. This is the code of 0. -/
def middle (bits : ℕ) : Tensor := 2 ^ (bits - 1) + 4
structure Stream where
  (carry x features : Atom)
  /-- Not 0 where the carry was capped. -/
  capped : Tensor
  (rest : Grid) (hashed : List Grid)
/-- The norm between layers (KL.Ten.Norm.row): the hashed code is m V / 2 ^ shift + middle, clamped. In the next sum carry x
stands for V, with carry = min(round(gain x (root + 1) / 2 ^ 32), 2 ^ 24 - 1). -/
def outerNorm (name : String) (V : Tensor) (N : Norm) : R Stream := do
  let K := M.settings.code; let bits := K.bits + 3; let cell := bits - N.top
  let (length, scale) ← normWords s!"{name}/outer" V N [("fraction", 32), ("carry", 24), ("over", N.spill)]
  scale.zeroProduct (scale "over") (2 ^ 24 - 1 - scale "carry")
  rule (N.gain * (length "root" + 1) + 2 ^ 31 - scale "fraction" - 2 ^ 32 * (scale "carry" + scale "over"))
  let stream ← byToken s!"{name}/stream" channels [("code", bits)] 0 (hashed := true)
  let code := stream "code"
  let t ← byToken s!"{name}/stream/rest" channels [("low", N.shift), ("top", N.top), ("excess", N.excess + 1)]
  let beyond := 2 ^ cell * (t "top" + (← clamp t (t "top") N.unsigned)) - middle bits
  t.rule (scale "m" * V - (t "low" + 2 ^ N.shift * beyond) - (code.slice 0 cell).scaled (2 ^ N.shift))
  rule (t "top" - code.from cell)
  pure ⟨← store s!"{name}/carry" (scale "carry") [], ← store s!"{name}/stream/x" (2 * (code - middle bits) + 1) channels,
    ← encoded s!"{name}/stream/features" K (code.from 3), added (scale "over").bits, t, [length, scale, stream]⟩

variable (name : String) (L : Layer)
structure Inner where
  /-- The input of each half, and the one-hot of the chosen expert. -/
  (inputs : List Atom) (chosen : Tensor := 0)
  (table : Grid) (hashed : List Grid)
/-- The norm ahead of the neurons. A router picks the first expert with the largest logit: all gaps to it, with ties broken by
number, are unsigned, and its own is 0. The expert's input is x times a sigmoid of that logit, rounded (KL.Ten.Router.input). -/
def innerNorm (V : Tensor) : R Inner := do
  let N := L.inner; let bits := L.code.bits + 3; let cell := bits - N.top
  let (length, scale) ← normWords s!"{name}/inner" V N
  let t ← byToken s!"{name}/inner" channels ([("low", N.shift), ("code", bits), ("excess", N.excess + 1)] ++
    L.router.toList.map fun R => ("routed", R.cut L.code + L.code.bits))
  let whole := t "code" + 2 ^ cell * (← clamp t ((t "code").from cell) N.unsigned) - middle bits
  t.rule (scale "m" * V - (t "low" + 2 ^ N.shift * whole))
  let input ← encoded s!"{name}/inner/features" L.code ((t "code").from 3)
  let some R := L.router | pure { inputs := [input], table := t, hashed := [length, scale] }
  let x : Tensor ← store s!"{name}/inner/x" (2 * (t "code" - middle bits) + 1) channels
  let logits := (x * (← weight s!"{name}/router")).summed channels
  let sigmoid ← words s!"{name}/share" [] (curveFields R.sigmoid R.far R.under)
  let (best, form) ← curveRules sigmoid R.sigmoid
  let E := share :: expert; let number : Tensor ← counting E
  let choice ← words s!"{name}/choice" E [("gap", R.gap), ("hot", 1)]
  choice.zeroProduct (choice "hot") (choice "gap")
  rule ((choice "hot").summed E - 1)
  rule (volume E * (best - logits) + number - (number * choice "hot").summed E - choice "gap")
  t.rule (form R.share * x + (2 ^ L.code.bits + 1) * 2 ^ (R.cut L.code - 1) - t "routed")
  let routed ← encoded s!"{name}/routed/features" L.code ((t "routed").from (R.cut L.code))
  pure ⟨[input, routed], ({ choice with table.name := s!"{name}/chosen" } "hot").rename [share] [owner], t,
    [length, scale, sigmoid, choice]⟩
end Readable.Model
