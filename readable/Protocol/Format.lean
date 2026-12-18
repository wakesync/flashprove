-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a commit proof states of committed tensors: ranges, and constraints that read limbs (spec/PROTOCOL.md, section 13).
The bounds on lengths are in functions/ints/FUNCTION.md, "F is total". Public patterns, an option, have no text. -/
import Protocol.Relation
import Protocol.Sets
namespace Readable
open KL List Model

/-- The axes, with the masks of the factor that has them first. -/
def Tensor.written (a : Tensor) : Axes := a.axes.map fun v => sizedBy ((a.terms.flatMap (·.factors)).find? (v ∈ ·.2)).toList v
structure Format where
  /-- The oracle of limbs that this proof commits (not the advice of section 9), and how many tensors it has so far. -/
  advice : ℕ
  parts : ℕ := 0
  /-- Tensors whose entries lie in a range, and tensors that are 0. -/
  members : Array (Atom × Values) := #[]
  rules : Array Tensor := #[]
namespace Format
abbrev Stating := StateT Format P
section
variable [M : Outline]
def member (w : Atom) (least most : ℤ) (unit : Option ℕ := none) : Stating Unit :=
  modify fun s => { s with members := s.members.push (w, ⟨least, most, unit⟩) }
def rule (a : Tensor) : Stating Unit := modify fun s => { s with rules := s.rules.push a.on }
/-- The cards share the rows, or else each has its own. -/
def adviceAxes (limb : Axis) (axes : Axes) : Axes := let (own, others) := axes.partition (·.isCard)
  (if own.isEmpty ∧ ¬M.cards ∣ volume (limb :: axes) then [card] else own) ++ limb :: others
/-- Committed numbers from 0 to most. -/
def limbs (limb : Axis) (axes : Axes) (most : ℤ) : Stating Tensor := do
  let axes := adviceAxes limb axes
  require ((bare axes).Nodup ∧ 0 < volume axes) "the axes of limbs"
  let some rows := (range' 1 axes.length).find? fun k => M.cards ∣ volume (axes.take k) ∧ volume (axes.drop k) ≤ 2 ^ 13
    | throw "limbs"
  let (oracle, part) ← modifyGet fun s => ((s.advice, s.parts), { s with parts := s.parts + 1 })
  let kind := .weight oracle part rows (axes.length - rows)
  let w := Atom.laid { id := ← fresh, name := "advice", axes, kind, reads := [oracle] }
  member w 0 most; pure w
def limbsFor (most : ℤ) : Axis := let count := ceilDiv (max most.toNat.size 1) 7; axis s!"limb{count}" count
/-- Committed numbers from 0 on, in as many limbs as most needs. They are under 128 ^ limbs. -/
def number (axes : Axes) (most : ℤ) : Stating Tensor := do
  let limb := limbsFor most; let w ← limbs limb axes 127
  underPrime (7 * limb.size)
  let worth : Tensor ← numbers [limb] ((range limb.size).map (128 ^ ·))
  pure ((worth * w).summed [limb])
/-- Each entry is such a number, so it isn't negative. Honest ones are at most so large. -/
def notNegative (a : Tensor) (most : ℤ) : Stating Unit := do rule (a - (← number a.written most))
def between (a : Tensor) (least most : ℤ) (room := most - least) : Stating Unit := do
  notNegative (a - least) room; notNegative (most - a) room
end

/-! ## The model (KL/TenBody) -/
section
variable [M : Model]
/-- Entries have so many bits, with their sign. -/
def ranged (w : Atom) (bits : ℕ) : Stating Unit :=
  if bits ≤ 16 then member w (-2 ^ (bits - 1)) (2 ^ (bits - 1) - 1) else
  between w (-2 ^ (bits - 1)) (2 ^ (bits - 1) - 1) (room := max (2 ^ bits - 1) (128 ^ 3))
/-- Each line of a matrix on features is short under the code's gauge, and shorter along its last row. Returns gauge x lines. -/
def short (w : Atom) (K : Ten.Coding) (cap : ℤ) (looser := 1) : Stating Tensor := do
  let feature :: columns := features K | throw "features"
  let [bar] := K.bars | throw "code"
  let gauge := axis s!"gauge{K.features}" K.features
  let lines := w.axes.take (w.axes.length - columns.length - 1)
  require (cap < 128 ^ 6) "cap"
  let G : Tensor ← numbers [gauge, feature] K.gauge.flatten
  let y : Tensor ← stored s!"{w.name}/gauged" ((G * w).summed [feature]) (lines ++ gauge :: columns)
  notNegative (cap - (y * y).summed (gauge :: columns)) (max cap (128 ^ 5))
  let across := y.fix [gauge] K.parts.length; let most : ℤ := 4096 * volume columns * bar * looser
  notNegative (most - (across * across).summed columns) most
  pure y
/-- A head's scaled sums are no longer than its reach. With gauged lines y, reach^2 - scale (often y y^T + first first^T) scale
has no negative eigenvalue: it is root root^T, plus a matrix of small entries, plus enough on the diagonal to outweigh these. -/
def withinReach (y : Tensor) (heads : Axes) (Q : Ten.Heads) (often : ℤ) (first : Tensor) : Stating Unit := do
  let rows := pair :: coordinate; let like (name : String) := rows.map fun a => axis (name ++ a.name) a.size
  let columns := like "column_"; let inner := like "inner_"; let all := heads ++ rows ++ columns
  let outer (x : Tensor) := x * x.rename rows columns; let inputs := y.axes.drop (heads ++ rows).length
  require (M.cards ∣ volume all ∧ (all ++ inner ++ inputs).Nodup) "the axes of heads"
  let scale ← numbers (heads ++ rows) ((range (128 * volume heads)).map fun i => Q.scale[64 * (i / 128) + i % 64]!)
  let squares := outer scale * ((outer y).summed inputs * often + outer first)
  let small : ℤ := 2 ^ (Q.bits + 4)
  let room : Tensor ← numbers heads (Q.reach.toList.map (· ^ 2 - 128 * small))
  let identity : Tensor ← marking (rows ++ columns) (129 ∣ ·)
  let root := (← number all (2 ^ (Q.bits + 1))) - (2 ^ Q.bits : ℤ)
  between (room * identity - squares - (outer (root.rename columns inner)).summed inner) (-small) (small - 1)
/-- **The model's format.** weight gives the committed tensors by name. -/
def model (weight : String → Atom) : Stating Unit := do
  let S := M.settings; let head := weight "head/lines"
  require (S.ok ∧ evenlyCut ∧ volume heads = dims.heads) "the settings"
  -- The head's lines past the vocabulary are 0.
  for (onRow, first) in [((· == dims.used / 32), dims.used % 32), ((· > dims.used / 32), 0)] do
    rule (↑(← marking headLines.dropLast onRow) * ↑(← marking [lane] (first ≤ ·)) * head)
  for (L, i) in S.layers.toList.zipIdx do
    require ((Ten.shorts S (i + 1)).isEmpty ∧ (Ten.columns S (i + 1)).isEmpty ∧ (Ten.spreads S (i + 1)).isEmpty) "further bounds"
    require (∀ Q ∈ [L.q, L.k], Q.bits ≤ 41 ∧ Ten.within Q.reach (2 ^ 41)) "reach"
    for (key, _, bits) in layerTensors L do
      let w := weight s!"layer{i}/{key}"
      ranged w bits
      for q in (Ten.caps S (i + 1)).find? (·.key = key) do
        let y ← short w (Ten.codeOf q.gauge) q.cap
        if key = "q" ∧ L.q.reach.size > 0 then withinReach y (Model.query :: heads) L.q (S.often (i + 1)) 0
        if key = "k" ∧ L.k.reach.size > 0 then withinReach y heads L.k (S.often (i + 1)) (weight s!"layer{i}/first_k")
  ranged (weight "embedding/lines") S.embedding
  ranged head 8
  discard (short head S.code S.headCap (looser := 4))
end

/-! ## The safeguards (KL.Ends.Model.Shaped) -/
/-- On one card, numbers of five words from this entry of a row on, less a tensor. Words lie on (card, row, place, word). -/
def figures (words : Atom) (onCard row first : ℕ) (token : Axis) (long := false) (less : Tensor := 0) : P Tensor := do
  let [card, rows, place, word] := words.axes | throw "words"
  let limb := axis "limb" 5; let entries := range' first (5 * token.size)
  let pick : Tensor ← if long then do pure ↑(← mapOf [token, limb] [place, word] entries) else do
    pure ((← mapOf [token, limb] [place] (entries.map (· / word.size))) *
      (← mapOf [token, limb] [word] (entries.map (· % word.size))))
  let value := ((← numbers [limb] ((range 5).map (65536 ^ ·))) * pick * Tensor.fix words [rows] row).summed [limb, place, word]
  pure ((← marking [card] (· = onCard)) * (value - less))
/-- **The safeguards' format**, on the committed rows: ranges (for words -128 x 257 to 127 x 257). The numbers of the question,
from the entry first on, and of a prompt are tokens, and the prompt begins with the token that the terms may name. -/
def safeguards [M : Outline] (steps words : Atom) (onCard row first : ℕ) : Stating Unit := do
  member steps (-128) 127; member words (-32896) 32639
  let q := M.terms.question; let prompt := first + 5 * (q + 1)
  let tokens (a : Tensor) := between a 0 (M.terms.vocabulary - 1) (room := max (M.terms.vocabulary - 1) (2 ^ 14))
  tokens (← figures words onCard row first (axis "token" q))
  for n in M.terms.prompted.toList do
    tokens (← figures words onCard row prompt (axis "prompt_token" n) true)
    for x in M.terms.start.toList do
      let one := axis "first_token" 1; rule (← figures words onCard row prompt one false (← numbers [one] [x]))
end Format
end Readable
