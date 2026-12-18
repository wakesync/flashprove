-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Where the function's tensors lie in the committed matrices, in the form of KL.Bridge.Layout.
This says what a commitment means. No step reads it. -/
import Protocol.Layout
import KL.Bridge
namespace Readable
open KL List Model

/-- The tensor of that number in a kept oracle, with the sizes of its axes and of the function's indices. The cards share its
rows (form 0), or the first axis is the card (1), and then its rows may be those of a part (2). Limbs lie in runs apart. -/
structure Spot where
  (name : Spec.Nm) (rows columns sizes : List ℕ) (form : ℕ) (kept : Kept) (number : ℕ) (limb : List ℕ := [])
/-- Runs of variables of these sizes. -/
def inRuns : List ℕ → List Var → List (List Var)
  | [], _ => []
  | n :: ns, vs => let k := (range vs.length).findIdx fun k => n ≤ KL.volume (KL.tops (vs.take k))
    vs.take k :: inRuns ns (vs.drop k)
namespace Spot
variable (x : Spot) (cards run : ℕ)
/-- The variables of the axes from first on. -/
def vars (sizes : List ℕ) (first : ℕ) : List Var := (sizes.mapIdx fun i n => ⟨n - 1, 2 ^ 44 + first + i⟩).filter (·.top ≠ 0)
def head := vars (x.rows.take 1) 0
def lines := vars x.rows.tail 1
def entries := vars x.columns x.rows.length
def limbs := vars x.limb (x.rows.length + x.columns.length)
def groups := inRuns x.sizes (x.head ++ x.lines ++ x.entries ++ x.limbs)
/-- An entry is the sum, over all places that meet the equations, of the matrix at (column, row). -/
def term : KL.Term :=
  let k := x.kept; let t := k.tensors[x.number]!; let (rows, columns) := k.parts[t.part]!
  let v (i n : ℕ) : Var := ⟨n - 1, x.rows.length + x.columns.length + x.limb.length + i⟩
  let inRow (i : ℕ) (card row column : Aff) : List KL.Factor :=
    [(.tie 0, [((k.parts.take t.part).map (·.1)).sum + row, k.rows * var (v i cards) + var (v (i + 1) k.rows)]),
      (.leaf (if x.name.kind = .weight then wts else guardWts),
        [run * (x.limb.prod * card + radix x.limbs) + column, k.first + cards * var (v (i + 1) k.rows) + var (v i cards)])]
  let inPart (i : ℕ) (card row : Aff) :=
    (.tie 0, [t.first + t.pitch * row + radix x.entries, columns * var (v i rows) + var (v (i + 1) columns)]) ::
      inRow (i + 2) card (var (v i rows)) (var (v (i + 1) columns))
  match x.form with
  | 0 => ⟨1, [v 0 cards, v 1 t.rows, v 2 rows, v 3 columns, v 4 cards, v 5 k.rows],
    (.tie 0, [t.rows * var (v 0 cards) + var (v 1 t.rows), radix (x.head ++ x.lines)]) ::
      inPart 2 (var (v 0 cards)) (var (v 1 t.rows))⟩
  | 1 => ⟨1, [v 0 rows, v 1 columns, v 2 cards, v 3 k.rows], inPart 0 (radix x.head) (radix x.lines)⟩
  | _ => ⟨1, [v 0 cards, v 1 k.rows], inRow 0 (radix x.head) (radix x.lines) (radix x.entries)⟩
def entry : Bridge.Entry := ⟨x.name, x.groups, [x.term cards run]⟩
end Spot
def spot (name : Spec.Nm) (x : Shape) (indices : List ℕ) (k : Kept) (number : ℕ) (form := x.rows.head!.isCard.toNat) : Spot :=
  ⟨name, sizes x.rows, sizes x.columns, indices, form, k, number, []⟩
/-- The tensors of these oracles, under the function's names and indices. -/
def spotsOf (names : List (String × Spec.Nm × List ℕ)) (oracles : List (String × List Shape)) (layout : List Kept)
    (limb : List ℕ := []) : List (String × Spot) :=
  (oracles.zip layout).flatMap fun ((_, shapes), k) => shapes.zipIdx.filterMap fun (x, i) =>
    (names.lookup x.name).map fun (name, indices) => (x.name, { spot name x indices k i with limb })

section
variable [M : Outline]
def guardSpots : List Spot :=
  [spot ⟨.guard, 0, "safeguard/steps"⟩ guardOracle[1]! [volume ownedLines, pattern.size, 64] guardLayout 1,
    spot ⟨.guard, 0, "safeguard/words"⟩ guardOracle[0]! [volume guardLines, volume channels] guardLayout 0]
def rawSpot (key : String) (i : ℕ) : Spot := let x := guardRows.1[i]!
  spot ⟨.guard, 0, key⟩ x [M.cards, volume (x.rows.tail ++ x.columns)] guardRows.2 i 2
def rawSpots : List Spot := [rawSpot "safeguard/step_rows" 0, rawSpot "safeguard/word_rows" 1]
def guardLaid : List Bridge.Entry := (guardSpots ++ rawSpots).map (·.entry M.cards (2 ^ 23 / M.cards))
end
variable [M : Model]
/-- The function's names and indices, by the text's names. -/
def weightNames : List (String × Spec.Nm × List ℕ) := let S := M.settings
  ("embedding/lines", ⟨.weight, 0, "embedding/lines"⟩, [dims.lines, dims.width]) ::
  ("head/lines", ⟨.weight, 0, "head/lines"⟩, [dims.lines, S.code.features * S.code.columns]) ::
  (range S.layers.size).flatMap fun i => (Ten.ranges S (i + 1)).map fun r =>
    (s!"layer{i}/{r.key}", ⟨.weight, i + 1, r.key⟩, r.axes.map (·.top + 1))
/-- The key's files give each card its heads. -/
def filedOracles := @modelOracles { M with heads := axis "home" M.cards :: splitAxis "own" (dims.heads / M.cards) [2, 2] }
def modelSpots := spotsOf weightNames filedOracles modelLayout
def modelLaid : List Bridge.Entry := (modelSpots.sortBy (·.1 ≤ ·.1)).map (·.2.entry M.cards (M.rowLength / M.cards))
def laidOut : Bridge.Layout := ⟨[], [modelLaid ++ guardLaid]⟩
end Readable
