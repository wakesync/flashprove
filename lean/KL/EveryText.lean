-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryText.lean: the text of plans for requests of several chunks, and the planner's names. Both are untrusted. -/
import KL.EveryBody
import KL.TenText
namespace KL.Every
open Parse Spec Ints Ten
open Nemotron (Axis.limb Axis.keyspan)
/-- rest comes twice, and seam is 0 without pairs. Behind the word "lean": the mask, and whether marks aren't stored. -/
instance : Text Widths := ⟨do
    let (bound, ceiling, top, ties, m, rest, (_ : ℕ), far, seam, past, innerRoot, innerM, outerRoot, outerM, spill, own, earlier) ← Text.get; let (mask, direct) ← lean (0, true)
    pure { innerRoot, innerM, outerRoot, outerM, spill, top, far, mask, m, rest, seam := if seam = 0 then far else seam, past, ties, bound, ceiling, direct, own, earlier },
  fun x => s!"{put (x.bound, x.ceiling, x.top, x.ties, x.m, x.rest, x.rest, x.far, x.seam, x.past, x.innerRoot, x.innerM, x.outerRoot, x.outerM, x.spill, x.own, x.earlier)} lean {put (x.mask, x.direct)}"⟩
instance : Text Plan := ⟨do
    let (turns, layers) ← Text.get
    fun s => match Parse.word s with | .ok k s' => if k = keyOf "marks" then (do pure ⟨turns, layers, ← Text.get⟩ : P Plan) s' else .ok ⟨turns, layers, 0, []⟩ s | .error .. => .ok ⟨turns, layers, 0, []⟩ s,
  fun x => put (x.turns, x.layers) ++ if x.marks = (0, []) then "" else " marks " ++ put x.marks⟩
def naming (S : Settings) (P : Plan) (B : Batch) : Naming := let Z := site S B; let Y : Site := {B, spans := (longer S).chunk / 32}; let N := Ten.naming S B
  { name n := if n.kind = .cell ∧ n.key.startsWith "piece/" then let (i, k) := n.layer.unpair; let own := (P.at i).own.length
      some (s!"layer{i - 1}/" ++ (if k < own then s!"own{k}" else if k = own + (P.at i).earlier.length then "first" else (if (S.block i).rotary ∨ 32 * B.spans ≤ (longer S).chunk then "inner" else "earlier") ++ toString (k - own)) ++ (n.key.drop 5).toString, 0) else N.name n
    axes := [(B.span, "piece high in_chunk quarter0 quarter1"), (B.span, "card high in_chunk quarter0 quarter1"), (Axis.keyspan B, "keypiece key_high key_in_chunk key_quarter0 key_quarter1"), (B.span, "piece span"), (B.span, "card span"),
      (hA, "home own*"), (hA, "card own*"), (Z.tile true, "near*"), (Z.tile false, "key_span_of_chunk span_of_chunk"), (Z.row, "span_of_chunk"), (Y.tile true, "first_near"), (Y.row, "first_span")] ++
      ((grounds S P B).flatMap (·.2)).dedup.map (fun q => (q.entry, if q.own then "chunks%" else "pairs%")) ++ (List.range 18).map (fun n => (Axis.limb n, s!"limb{n}")) ++ N.axes }
end KL.Every
