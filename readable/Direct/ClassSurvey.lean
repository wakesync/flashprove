-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A class's words, tiles and pages in numbers, as its layout speaks of them. -/
import Direct.TilesCut
import Protocol.Hiding.Tests
import Direct.ClassBooking
import Lots.Survey
namespace Readable.Menu
open Model List
open KL.Spec (Nm)
open KL.Lots (Live Yard Book Rule Survey Where Sight)
local notation "Num" => KL.Lots.Num
/-- The number of the first word of each name, the words on a card, and their row. -/
structure Wording where
  (first : String → ℕ) (share row : ℕ)
def column (x : Stride) : ℕ := 2 ^ 25 * x.card + x.first
/-- Up to the entry top it stays on its card. -/
def stays (share : ℕ) (x : Stride) (top : ℕ) : Bool := x.card < 8 ∧ x.first + x.step * top < share
/-- The axes with their first bits, and the entries that a tile takes of each. -/
def spans (s : Tiled) : List (Axis × ℕ × ℕ) :=
  (s.places.zip (starts (s.places.map fun a => log2 (Axis.size a))) ++ (s.axes.removeAll s.places).map (·, 0)).map fun (a, bit) =>
    (a, bit, if a ∈ s.places then min a.size (2 ^ (s.tile - bit)) else a.size)
def setOf (sets : String → Option Values) (s : Tiled) := sets (s.name ++ if s.scale > 1 then "^" else "")
/-- Digits (weight, count) spell each number once. -/
def apart : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | m, q :: l => (q.2 ≤ 1 ∨ m < q.1) ∧ apart (m + q.1 * (q.2 - 1)) l
def most (sizes : List ℕ) : Num → ℕ
  | .digit j => sizes.getD j 0 - 1 | .num c => c | .add a b => most sizes a + most sizes b | .mul c a => c * most sizes a
  | .div a c => most sizes a / c | .mod a c => if c = 0 then most sizes a else c - 1
def Distinct (l : List ℕ) : Prop := l.Nodup
instance (l : List ℕ) : Decidable (Distinct l) :=
  if h : l.IsChain (· < ·) then isTrue (isChain_iff_pairwise.1 h).nodup else nodupDecidable l
namespace Wording
variable (w : Wording) (sets : String → Option Values)
def «at» (name : String) : ℕ := 2 ^ 25 * (w.first name / w.share) + w.first name % w.share
def room (name : String) (n : ℕ) : Bool := w.first name / w.share < 8 ∧ w.first name % w.share + n ≤ w.share
def live (s : Tiled) : Live := ⟨0, (spans s).map fun q => (2 ^ (q.2.1 - s.tile), ceilDiv q.1.size q.2.2),
  (spans s).zipIdx.flatMap fun (q, j) => q.1.masks.map fun m => (column m.words, m.words.step * q.2.2, j)⟩
def bare (T : Tree) (x : Area) : Yard :=
  ⟨T.first, T.rows, x.first, x.rows, x.tile, w.at s!"{x.name}/tensor", w.at s!"{x.name}/number", x.bits - x.tile, []⟩
def yard (T : Tree) (x : Area) : Yard := { w.bare T x with
  shapes := (T.on x).map fun q => (q.1.bits - x.tile, live q.1, (setOf sets q.1).map fun r => (r.least, r.most)) }
def book (x : Paged) : Book := ⟨w.at x.name, x.pages, x.bits, x.blank, x.members.map fun (first, y) =>
  ⟨first, ((y.bounds.map (2 ^ log2 ·)).tails.tail.map prod).zip y.bounds, y.masks.map fun (m, j) => (column m, m.step, j)⟩⟩
def wordRules (q : String × ℕ × ℕ) : List Rule := let r := rangeOf q.1; let c := w.at q.1
  (if r = (0, 1) then .bits c q.2.2 else .range c q.2.2 r.1 r.2) ::
    if q.1.startsWith "mask/" ∧ 1 < q.2.2 then [.first c q.2.2, .after c (q.2.2 - 1)] else []
/-- Public places lie in one row. -/
def placeRules (T : Tree) (x : Area) : List Rule := if x.tile ≠ 0 then [] else (T.on x).flatMap fun q =>
  (setOf sets q.1).toList.map fun r =>
    .places (T.first + 8 * (x.first % T.rows) + x.first / T.rows) (x.starts.1.lookup q.2).get! (2 ^ q.1.bits) r.least r.most
variable (p : Parameters) (trees : List Tree) (within : List (String × String))
def survey : Survey := ⟨w.row, (p.words.filter (·.1.startsWith "mask/")).map fun q => (w.at q.1, q.2.2),
  trees.flatMap fun T => (T.areas.filter (0 < ·.tile)).map (w.yard sets T), p.forms.map w.book,
  (tested p).flatMap w.wordRules ++ within.map (fun q => .within (w.at ("mask/" ++ q.1)) (w.at ("mask/" ++ q.2))) ++
    trees.flatMap fun T => T.areas.flatMap (placeRules sets T)⟩
def areaFits (T : Tree) (x : Area) : Bool := x.places = 2 ^ 16 ∧ x.tile ≤ 16 ∧
  x.tensors = (T.on x).map (.map (·.bits) id) ∧ (Distinct (x.tensors.map (·.2)) ∧ x.tensors.length < 2 ^ 20 ∧ x.tiles < 2 ^ 30) ∧
  if x.tile = 0 then x.rows = 1 ∧ ∀ q ∈ T.on x, (x.starts.1.lookup q.2).get! + 2 ^ q.1.bits ≤ 2 ^ 16 else
    (w.room s!"{x.name}/tensor" (x.tiles * x.tensors.length) ∧ w.room s!"{x.name}/number" (x.tiles * (2 * (x.bits - x.tile)))) ∧
    ∀ q ∈ T.on x, apart 0 (live q.1).axes ∧ ∀ y ∈ spans q.1, ∀ m ∈ y.1.masks, stays w.share m.words (y.2.2 * (ceilDiv y.1.size y.2.2 - 1))
def formFits (x : Paged) : Bool := (x.name.startsWith "pages" ∧ (x.name, w.first x.name, x.pages * x.bits * 2) ∈ p.words) ∧
  ∀ y ∈ x.members, ∀ m ∈ y.2.masks, stays w.share m.1 (y.2.bounds.getD m.2 0 - 1)
/-- Runs stay on their cards, names differ, and all labels of pages have forms. -/
structure Fits : Prop where
  sizes : p.cards = 8 ∧ p.share = w.share ∧ w.share ≤ 2 ^ 25
  first : w.first = fun name => ((p.words.lookup name).getD default).1
  words : ∀ q ∈ p.words, p.words.lookup q.1 = some q.2 ∧ w.room q.1 q.2.2 ∧ (q.1.startsWith "pages" → q.1 ∈ p.forms.map (·.name))
  within : ∀ q ∈ within, w.room ("mask/" ++ q.1) 1 ∧ w.room ("mask/" ++ q.2) 1
  areas : ∀ T ∈ trees, ∀ x ∈ T.areas, w.areaFits T x
  forms : ∀ x ∈ p.forms, w.formFits p x

/-! ## Tensors -/
def spell : List (Num × ℕ) → Num := foldl (fun high d => .add (.mul d.2 high) d.1) (.num 0)
def word (name : String) (i : Num) : Where := .at (.add (.num (w.at name)) i) (.num w.row)
/-- With the words that it reads of each name. -/
def reads (n : Nm) : Reading → Sight × List (String × ℕ)
  | .flat name shape swap => (⟨n, shape.map ([·]), [],
    [(1, none, w.word name (spell (swapped swap (shape.mapIdx fun j k => (.digit j, k)))))]⟩, [(name, shape.prod)])
  | .cycle name turns bound grain =>
    (⟨n, [[turns * bound * grain]], [], [(1, none, w.word name (((KL.Lots.Num.digit 0).div grain).mod bound))]⟩, [(name, bound)])
  | .dealt name a b =>
    (⟨n, [[a * b]], [], [(1, none, w.word name (.add (.mul a ((KL.Lots.Num.digit 0).mod b)) ((KL.Lots.Num.digit 0).div b)))]⟩, [(name, a * b)])
  | .single names => (⟨n, [[8]], [], names.zipIdx.map fun q => (2 ^ (48 * q.2), some (.digit 0, 0), w.word q.1 (.num 0))⟩, names.map (·, 1))
  | .last name => (⟨n, [[8192]], [], [(1, some (((KL.Lots.Num.digit 0).div 32).mod 16, 15), w.word name ((KL.Lots.Num.digit 0).div 512))]⟩, [(name, 16)])
section
variable (η : Axis → Num) (s : Tiled)
def address : Axes → (Axis → Num) → Num
  | [], _ => .num 0
  | a :: A, η => .add (.mul (2 ^ bitsOfAxes A) (η a.bare)) (address A η)
def card : Num := if s.byCard then η s.axes.head!.bare else s.shared.elim (.num 0) fun q => (η q.1).div q.2.size
def wide (v : Axis) : Num := if v ∈ Readable.bare s.axes then η v else if v ∈ Readable.bare s.above then (η s.inWord.head!.bare).div s.fit
  else s.shared.elim (η v) fun q => if v = q.2 then (η q.1).mod q.2.size else η v
def lies (T : Tree) (x : Area) (bits n : ℕ) : Where :=
  let place := address s.places.reverse (wide η s); let e := (address s.inWord η).mod 512
  if x.tile = 0 then let i := KL.Lots.Num.add (.num (x.starts.1.lookup n).get!) place; let r := KL.Lots.Num.add (.num x.first) (i.div x.places)
    .at (.add (.add (.mul (2 ^ 25) (card η s)) (.mul 512 (i.mod x.places))) e)
      (.add (.add (.num T.first) (.mul 8 (r.mod T.rows))) (r.div T.rows))
  else .tiled (w.bare T x) ((x.tensors.map (·.2)).idxOf n) (bits - x.tile) (card η s) place e
end
/-- Tensor j of the tree, on these groups of axes. -/
def sight (T : Tree) (j : ℕ) (n : Nm) (g : List Axes) : Sight :=
  let η (v : Axis) := KL.Lots.Num.digit ((Readable.bare g.flatten).idxOf v)
  ⟨n, g.map sizes, g.flatten.flatMap fun a => a.masks.map fun m => .add (.num (column m.words)) (.mul m.words.step (η a.bare)),
    (T.pieces j).flatMap fun q => T.areas.flatMap fun x => (x.tensors.filter (·.2 = q.2)).map fun y =>
      (q.1.scale, none, w.lies η q.1 T x y.1 q.2)⟩
def shapeFits (T : Tree) (j : ℕ) (axes : Axes) (cut : List ℕ) : Bool := cut.sum = axes.length ∧
  (T.pieces j).head!.1.axes = axes ∧ ∀ a ∈ axes, 0 < a.size ∧ ∀ m ∈ a.masks, stays w.share m.words (a.size - 1)
/-- All that reads words. -/
def readings [KL.Menu.Depth] : List (Sight × List (String × ℕ)) := modelReadings.map (fun q => w.reads ⟨.weight, 0, q.1⟩ q.2) ++
  (range KL.Menu.layers).flatMap fun i => (layerReadings s!"layer{i}").map fun q => w.reads ⟨.weight, i + 1, q.1⟩ q.2
/-- Its pieces have places in their tiles, and the sets r. -/
def piecesFit (T : Tree) (j : ℕ) (axes : Axes) (r : List (ℤ × ℤ)) : Bool := let η v := KL.Lots.Num.digit ((Readable.bare axes).idxOf v)
  (∀ q ∈ T.pieces j, most (sizes axes) (card η q.1) < 8 ∧ most (sizes axes) (address q.1.places.reverse (wide η q.1)) < 2 ^ q.1.bits) ∧
  (r ≠ [] → (T.pieces j).map (fun q => ((setOf sets q.1).map fun r => (r.least, r.most), q.1.scale)) = (r.map some).zip [1, 2 ^ 16]) ∧
  ∀ z ∈ r, z.1 ≤ 0 ∧ 0 ≤ z.2
end Wording
end Readable.Menu
