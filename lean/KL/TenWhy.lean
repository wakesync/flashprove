-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenWhy.lean: names for the checks that public settings in integers fail. Untrusted: only messages read it. -/
import KL.Lineup
namespace KL.Ten
open Spec Ints
def failing (at' : String) (l : List (String × Bool)) : List String := l.filterMap fun q => if q.2 then none else some (at' ++ q.1)
variable (S : Settings)
/-- Those against wrapping, for a layer as it is laid. -/
def Block.why (L : Block) (N : Norm) (i : ℕ) : List String := failing s!"layer {i}: " [("scale or shift of q", L.q.ok), ("scale or shift of k", L.k.ok), ("boost over 2^10", |L.boost| ≤ 2 ^ 10), ("bits of v", L.v.ok),
  ("softmax table or widths", L.soft.ok), ("scale of o over 2^60", within L.scale (2 ^ 60)), ("bits of o", L.bits ≤ 16), ("inner norm", L.inner.ok (L.code.bits + 3)), ("outer norm", L.outer.ok (S.code.bits + 3)),
  ("bounds on gate and up sums", L.bounded S), ("router", L.router.all (·.ok)), ("activation tables", L.halves.all fun q => q.1.ok (S.bound q.1)), ("attention's sum over 2^57", L.middle ≤ 2 ^ 57), ("a bound of the layer", L.ok S),
  ("plain rows", (shorts S (i + 1)).all (·.ok (ranges S (i + 1)))), ("bits of the norm before", L.before = N.less)]
/-- Those for planes enough on every text. -/
def Block.short [Reach] (L : Block) (N : Norm) (Z : Sizes) (i : ℕ) : List String := failing s!"layer {i}: planes for " [("q", L.q.suits Z.turn S.most), ("k", L.k.suits Z.turn S.most), ("v", L.v.suits (S.most * 2 ^ L.v.finer)),
  ("softmax", L.soft.full Z.most), ("the inner norm", L.inner.suits (L.code.bits + 3) (L.first N Z)), ("the router", L.router.all fun R => R.suits (R.most L.inner)), ("the outer norm", L.outer.closes (S.code.bits + 3) (L.second S N Z)), ("some table", L.fits S N Z)]
def Settings.why (block : ℕ → Block := S.block) : List String := failing "" [("sum over 2^28", S.sum ≤ 2 ^ 28), ("embedding over 27 bits", S.embedding ≤ 27), ("angles over 2^13", within S.cos (2 ^ 13) ∧ within S.sin (2 ^ 13)),
  ("first norm", S.start.ok (S.code.bits + 3)), ("unit, logit bound, signs or counts of scales", S.sane'), ("first temperature", S.even), ("marks of clamps", (Ends.tenLimits S).ticks ≠ 0)] ++
  (List.range S.layers.size).flatMap fun i => (block (i + 1)).why S (S.outer i) i
@[noinline] def Settings.short [Reach] (turn : ℤ) : List String :=
  failing "" [("rooms of the commit program", S.passes), ("reach of heads, or ranges", S.plain), ("planes for the first norm", S.start.closes (S.code.bits + 3) (Dims.root * 2 ^ (S.embedding - 1)))] ++
  (List.range S.layers.size).flatMap fun i => let L := S.block (i + 1); L.short S (S.outer i) (L.sizes turn) i
end KL.Ten
namespace KL.Ends.Lineup
open Spec Ten
def why (U : Lineup) (B : Batch) (honest : Bool) : String := let say (l : List String) := if l = [] then "" else ": " ++ ", ".intercalate (l.take 8)
  match U with
  | ten S => say (if honest then @Settings.short S ⟨1024 < S.rows⟩ (Every.spin S) else S.why ++ failing "" [("table of angles", S.sane), ("rows", holds S.rows B)])
  | every ⟨S, _⟩ P _ => say (if honest then let x := Every.spin S; @Settings.short S .far x ++ failing "planes past a chunk, layer " ((List.range S.layers.size).map fun i => (toString i, Every.roomyAt S P B x i))
    else S.why (Every.laid S P) ++ failing "" [("temperature or angles by chunk", S.warmed B.spans), ("segments, joins or cuts", Every.ok S P B), ("marks by heads: 8, 16 or 32 key heads", S.dims.heads ∈ [8, 16, 32])])
  | _ => ""
end KL.Ends.Lineup
