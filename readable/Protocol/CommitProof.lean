-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The commit proofs of the model and of the safeguards (spec/PROTOCOL.md, section 13). -/
import Protocol.Format
import Protocol.Sets
import Protocol.Layout
import Protocol.Descent
import Protocol.Circuit
namespace Readable
open List Model
section
variable [M : Outline]

/-- The rows that a card commits of a tensor, and their length. -/
def Atom.rowsOnCard (w : Atom) : ℕ × ℕ := match w.kind with
  | .weight _ _ rows _ => (volume (w.axes.take rows) / M.cards, volume (w.axes.drop rows)) | _ => default
/-- Entries of an oracle that sets count. Given the points by set, its trees come with the step that claims their leaves. -/
structure Counted extends Member where
  oracle : ℕ
  trees : (Values → SetPoints) → Products → P (List (Products × (Products → F Unit)))
def Atom.claimLeaves (w : Atom) (points : SetPoints) (t : Products) : F Unit := do
  let .weight oracle part .. := w.kind | throw "no weights"
  let onRow ← t.onEntries fun j _ => points.x (t.first + j); let onColumn := arr i < t.leaves; t.onLeaf i
  let some onLimb := points.onLimb | claimRows oracle part onRow onColumn none
  claimRows oracle part ⟨onRow.shape, fun i => -t.last.eq 0 i[0]! * t.onRow i[1]!⟩ onColumn
    (arr l < 4; sum j < t.points; t.last.eq 1 j * onLimb (t.first + j) l)
def Atom.counted (w : Atom) (range : Values) : Counted :=
  ⟨⟨w.rowsOnCard.1, w.rowsOnCard.2⟩, w.reads.head!, fun points t => pure (t.apart.map (·, w.claimLeaves (points range)))⟩
def Format.reading (x : Format) (oracle : ℕ) := x.members.toList.filter (·.1.reads = [oracle])
def Format.oracles (x : Format) : List ℕ := (x.members.toList.flatMap (·.1.reads)).eraseDups
abbrev Trees := List (ℕ × List (Products × (Products → F Unit)))
/-- Brings these constraints, and then the oracle's trees, down to claims on rows. -/
def bringToRows (trees : Trees) (afterRules : ℕ → F Unit) (oracle : ℕ) (due : List Tensor) : F Unit := do
  descend due []; afterRules oracle
  let own := (trees.filter (·.1 = oracle)).flatMap (·.2)
  ((← descendTrees (own.map (·.1))).zip own).forM fun (t, _, claimLeaves) => claimLeaves t
/-- Brings down all that reads the oracle, and opens it. Returns the other constraints. -/
def openKept (trees : Trees) (afterRules : ℕ → F Unit) (rules : List Tensor) (oracle : ℕ × Kept) : F (List Tensor) := do
  bringToRows trees afterRules oracle.1 (rules.filter (oracle.1 ∈ ·.reads))
  require ((← get).waiting.all fun t => t.factors.all (oracle.1 ∉ ·.1.reads)) "a term reads what has closed"
  oracle.2.close; discard (flush (wordsOnly := true)); pure (rules.filter (oracle.1 ∉ ·.reads))
def Format.sets (x : Format) : List Values := (x.members.toList.map (·.2)).eraseDups
/-- Commits the advice, batches in the sets and ties the copy. Then it goes oracle by oracle, with the advice last. -/
def prove (x : Format) (members : List Counted) (oracles : List (ℕ × Kept))
    (afterRules : ℕ → F Unit := fun _ => pure ()) : F Tie := do
  let all := x.advice :: oracles.map (·.1)
  require (all.Nodup ∧ members.all (·.oracle ∈ all)) "each member needs its oracle"
  let advice ← commitWords "advice" ((x.reading x.advice).map (·.1.rowsOnCard))
  registerRows x.advice (.inr (.inl advice))
  let (points, tops) ← batchInSets (members.map (·.toMember)) x.sets
  let trees ← (members.zip tops).mapM fun (m, t) => return (m.oracle, ← m.trees (points[x.sets.idxOf ·]!) t)
  let copy ← tie (← getThe Oracles).stack[0]!.oracle
  bringToRows trees afterRules x.advice (← oracles.foldlM (openKept trees afterRules) x.rules.toList)
  advice.forM (·.close); pure copy
/-- A proof on one stack. It delegates like a batch, against an index that has its circuit alone. -/
def toTheEnd (file : ℕ) (proof : F Tie) (words : Option (Leaf × Kept)) : I Tie := do
  let copy ← toDelegation proof (least := 0) (spare := 0)
  discard (flush (masks := 1024)); delegate file words; openAll; pure copy
def stackSteps (first : P Stack) (index : P (Stack × IndexState)) (file : ℕ) (proof : F Tie) (limbs : ℕ)
    (words : Option (Leaf × Kept)) : P Tie := do
  let stack := #[{ ← first with limbs }, default]
  let (index, held) ← index
  (toTheEnd file proof words).run' held |>.run' { stack := stack.push index }
def onStack (f : Frame) (width file : ℕ) (proof : F Tie) (limbs := 1) (words : Option (Leaf × Kept) := none)
    (index := startIndex file) : P Program :=
  stackSteps (f.stack 1 width) index file proof limbs words >>= Tie.finish
/-- The tensors of an oracle, by name. -/
def weightsOf (shapes : List Shape) (oracle : ℕ) : P (List (String × Atom)) := shapes.zipIdx.mapM fun (x, part) => do
  require (proper (x.rows ++ x.columns) ∧ M.cards ∣ volume x.rows) "weights"
  let kind := .weight oracle part x.rows.length x.columns.length
  pure (x.name, { id := ← fresh, name := x.name, axes := x.rows ++ x.columns, kind, reads := [oracle] : Atom })
def Format.byOracle (x : Format) : List (Atom × Values) := x.oracles.flatMap x.reading
/-- Numbers for the oracles, their tensors by name, and what is stated of these. -/
def stateFormat (oracles : List (List Shape × Kept)) (format : (String → Atom) → StateT Format P Unit) :
    P (List ℕ × (String → Atom) × Format) := do
  let numbers ← oracles.mapM fun _ => fresh; let advice ← fresh
  require (0 < advice ∧ (advice :: numbers).Nodup ∧ oracles.all fun (shapes, k) => !shapes.isEmpty ∧ k.stack = 0) "oracles"
  let weights ← (oracles.zip numbers).flatMapM fun ((shapes, _), oracle) => weightsOf shapes oracle
  let weight := (weights.lookup · |>.get!)
  return (numbers, weight, (← (format weight).run { advice }).2)
def proveFormat (f : Frame) (oracles : List (List Shape × Kept)) (format : (String → Atom) → StateT Format P Unit)
    (afterRules : (String → Atom) → ℕ → F Unit) : F Tie := do
  let (numbers, weight, x) ← stateFormat oracles format
  (oracles.zip numbers).forM fun ((shapes, kept), oracle) => registerRows oracle (.inl (kept, shapes))
  hint "format" (x, f, oracles.zip numbers)
  prove x (x.byOracle.map fun (w, range) => w.counted range) (numbers.zip (oracles.map (·.2))) (afterRules weight)
/-- **A commit proof** for a stack of these oracles. -/
def commitProof (f : Frame) (width : ℕ) (oracles : List (List Shape × Kept)) (format : (String → Atom) → StateT Format P Unit)
    (file : ℕ) (limbs := 1) (afterRules : (String → Atom) → ℕ → F Unit := fun _ _ => pure ()) : Text :=
  .mk (.seldom f.cards true true) <| onStack f width file (proveFormat f oracles format afterRules) limbs

/-- The line behind the probe's has a threshold, a count and then the question. -/
def guardFormat (w : String → Atom) : StateT Format P Unit :=
  let columns := guardLayout.parts[1]!.2; let lines := volume guardLines / M.cards
  let start := (layers + 1) % lines * volume channels
  Format.safeguards (w "step") (w "word") ((layers + 1) / lines) (start / columns) (start % columns + 2 * 5)
def guardProof (file : ℕ) : Text := commitProof guardFrame guardWidth [guardRows] guardFormat file
end
/-- The layers' oracles come first. -/
def modelRows [Model] := ((modelOracles.map (·.2)).zip modelLayout).rotateLeft 2
def modelProof [Model] (file : ℕ) := commitProof modelFrame 512 modelRows Format.model file
end Readable
