-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the families of a class share: bounded axes, kinds of blocks, streams (spec/HIDING.md, section 6;
functions/menu/FUNCTION.md). -/
import Protocol.Packed.Sharing
import Protocol.Attention
namespace Readable.Menu
open List Model

/-! ## Axes and words -/
/-- An axis with a public bound. Its mask tells the live entries. -/
def bounded (name : String) (bound : ℕ) (mask := name) : P Axis := return { axis name bound with masks := [← newMask mask bound] }
/-- Two axes for up to n entries: parts of at most 2 ^ 13 entries, and groups in a part. -/
def inParts (name : String) (n group : ℕ) (mask := name) : P Axes :=
  [("", n / 2 ^ 13), ("_groups", 2 ^ 13 / group)].mapM fun (ending, bound) =>
    if bound > 1 then bounded (name ++ ending) bound (mask ++ ending) else pure (axis (name ++ ending) 1)
/-- From all entries of an axis to the live ones. -/
def narrowed (a : Tensor) (on : Axis) : P Tensor := if on.masks.isEmpty then pure a else return a * (← marking [on] fun _ => true)
/-- Marks that count as large only if they are many. -/
def sparse (axes : Axes) (f : ℕ → Bool) : P Tensor :=
  return ↑{ ← marking axes f with bulk := (range (volume axes)).countP f : Atom }
/-- Words of so many bits. Long ones are given as two. -/
def wordsOf (name : String) (axes : Axes) (bits : ℕ) : P Tensor := if bits ≤ 48 then return ↑(← told name axes) else
  return (← told (name ++ "/low") axes) + 2 ^ 48 * (← told (name ++ "/high") axes)
def streamChannels : P Axes := return (← bounded "d0" 16) :: (range' 1 4).map (axis s!"d{·}" 2) ++ [axis "d" 32]
/-- The last axes are slots: a power of two of them, or 12, without bounds and in at most 256 rows. -/
def firstSlot (axes : Axes) (width : ℕ) : ℕ := axes.tails.findIdx fun on =>
  on.isEmpty || volume on * width ≤ 256 && (volume on = 2 ^ log2 (volume on) || volume on = 12) && on.all (·.masks.isEmpty)
variable [M : Outline]

/-! ## Kinds -/
/-- A kind of block in a layer. Its slots are all live or none, as its switch says. -/
structure View where
  (name : String) (switch : Mask) (slot : Axis)
deriving Inhabited
def view (layer family kind : String) : P View := do
  let name := s!"{layer}/{family}/{kind}"; let switch ← newMask name 1
  pure ⟨name, switch, { slot with masks := [← switchedBy switch.switch.get! M.slots] }⟩
namespace View
variable (m : View)
def tokens : Axes := card :: m.slot :: position
/-- A stored tensor of other kinds, but only where this one is live; the same for any tensor. -/
def own (a : Atom) : P Atom := a.localTo [m.slot]
def here (a : Tensor) : Tensor := if a.terms.isEmpty then a else
  a.named "local" (a.sized.map fun x => if x.name = "slot" then m.slot else x)
/-- 1 if the kind is on. -/
def on : Tensor := ones m.slot
/-- Weights that are empty if the kind is off. Vectors have no rows. -/
def shape (path : String) (rows columns : Axes) (bytes : ℕ) : P Shape := do
  let axes := rows ++ columns; let i := (axes.findIdx? (·.masks ≠ [])).getD 0
  let axes := axes.set i { axes[i]! with masks := axes[i]!.masks ++ [← switchedBy m.switch.switch.get! axes[i]!.size] }
  pure ⟨path, axes.take rows.length, axes.drop rows.length, 8 * bytes⟩
end View

/-! ## The causal triangle -/
def keySpan := spanAxis "keyspan"
def row := axis (if M.spans < 256 then "row" else "tile_row") M.spans
def fold := axis "fold" (M.spans / 2 + 1)
/-- The triangle of S spans is folded into S rows of S / 2 + 1 tiles. Row a keeps its distances up to S / 2. A row in the
first half then holds what row S - 1 - a has past that, and a spare tile of later keys. By tile: the spans of queries and keys. -/
def folded : List (ℕ × ℕ) := (range M.spans).flatMap fun a => (range fold.size).map fun d => let other := a / 2 * 4 + a % 2
  if d ≤ a then (a, a - d) else if d = M.spans / 2 then (other, other + 1) else (M.spans - 1 - a, M.spans / 2 - 1 - d)
/-- The public tensors of a batch. later marks the keys that a query doesn't see. -/
structure Common where
  (layout : Seating) (tiles rows later : Tensor)
def common (layout : Seating) : P Common := do
  let all := folded.toArray; let on (f : ℕ × ℕ → Bool) := sparse [row, fold] (f all[·]!)
  let tiles ← mapOf [row, fold] [span, keySpan] (folded.map fun (a, b) => a * M.spans + b)
  pure ⟨layout, tiles, ← mapOf [row, fold] [span] (folded.map (·.1)), (← on fun (a, b) => a = b) *
    (← marking [pos, key] fun i => i / 32 < i % 32) + (← on fun (a, b) => a < b) + (← layout.foreign tiles [row, fold] keySpan)⟩

/-! ## Streams and families -/
/-- The hashed code of 14 bits is common. What x and the features are depends on the family. -/
structure Stream where
  (table : Grid) (x features : Atom)
  /-- The tables that the next layer reads. -/
  tables : List Grid := []
  /-- The unit of x, as each family has it, and what was capped, for this probe and the next. -/
  (ints wide : Atom := default) (step caps capsLater : Tensor := 0)
deriving Inhabited
def streamTable (name : String) (tokens : Axes) : R Grid :=
  table s!"{name}/stream" [] tokens.tail (M.channels.take 1) M.channels.tail.dropLast M.channels.getLast! [("code", 14)] true 8
structure Family where
  owner : View
  /-- x and the features, and the head's input on an axis of bytes. -/
  (forms : Tensor → R (Tensor × Tensor)) (headForm : Tensor → Axis → R Tensor)
  start : (embedded : Atom) → Stream → R Stream
  block : ℕ → (before into : Stream) → R Stream
end Readable.Menu
