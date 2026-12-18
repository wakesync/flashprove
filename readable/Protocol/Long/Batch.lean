-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A batch of long requests: slot i holds request i, and each card an equal run of its positions (spec/LONG.md, section 11). -/
import Protocol.Long.Pieces
import Protocol.Batch
import KL.EveryLimits
namespace Readable.Model.Long
open List

/-- Each card tells its share of a request's value under a mask of its own. The request has the totals of both. -/
def spread [M : Outline] : P Seating := do
  let firstCard : Tensor ← knownOn [card] (same ·[0]! 0)
  -- A card's first span reads the last one of the card before.
  let back (a : Tensor) (rows : ℕ) : P Tensor := do
    let along ← backInSlot id a rows
    if rows = 0 then return along
    require (rows ≤ 32) "too far back"
    let first := axis "first1" 1; let last := axis "last1" 1
    let before := cardAxis "card_before"; let earlier := earlierAxes [pos]
    let ending := (((← mapOf [last] M.spanAxes [M.spans - 1]) * a).summed M.spanAxes).rename [card, pos] (before :: earlier)
    let ending := ((← marking [card, before] fun i => i / M.cards = i % M.cards + 1) * ending).summed [before]
    let reach ← marking ([first, pos, last] ++ earlier) fun i => 32 + i / 32 = i % 32 + rows
    pure (along + ((← mapOf [first] M.spanAxes [0]) * (reach * ending).summed (last :: earlier)).summed [first])
  pure { names := [], rows := card :: position, apart := [], byPosition := (firstCard * ·), telling := firstCard, back
         pastStart := return 1 - firstCard * (← marking position fun i => i = 0 ∧ M.terms.start.isSome)
         total a := pure (a.summed (card :: position)), received _ _ _ told := sum c < M.cards; told c 0 }
/-- For proofs: the stage that closes a table with clamps, not counting the stages behind a layer's own. -/
def closesAt (ahead : ℕ → ℕ) (q : ℕ × ℕ) : ℕ := let n := ((range q.1).map (ahead · + 1)).sum; if q.2 = 0 then n - 1 else n + 1
/-- For proofs: the plan has a word for each stage that counts clamps. -/
def timed [M : Model] (plan : KL.Every.Plan) : Bool :=
  let time := closesAt fun i => if (M.settings.block (i + 1)).rotary then 0 else (plan.at (i + 1)).earlier.length - 1
  let sites := (KL.Ten.sites M.settings).filter fun q => (KL.Ten.site M.settings q.1 q.2).base ≠ 1
  let words (k : ℕ) := (range k).countP (· ∈ sites.map time)
  plan.marks.1 = words (time (layers, 1) + 1) ∧ ∀ q ∈ sites, plan.taker q = words (time q)
/-- The plan has the widths of the tables and the ends of the pieces. The longest requests have so many stages that each takes
more work. -/
def batchText [M : Model] (plan : KL.Every.Plan) (atOnce queryWork file : ℕ) : Readable.Text :=
  let G := KL.Every.longer M.settings; let length := M.cards * positions; let longest := if length = 2 ^ 18 then 1 else 0
  let short := M.settings; let weights := modelFrame; let guard := guardFrame
  let M : Model := { byTokens G with settings.layers := short.layers.mapIdx (plan.layers[·]!.block ·) }
  batchOf weights 512 spread (queryWork := queryWork) (file := file) (guard := guard)
      (work := 11 + 2 * longest) (lanesWork := 18 + longest) fun own => do
    require (M.terms.shut = 0 ∧ volume M.spanAxes = M.spans ∧ G.chunk ∣ length) "the plan"
    require (short.ok ∧ dims.heads = 8 ∧ plan.marking short ∧ timed plan) "the settings"
    modifyThe Stages ({ · with widest := 264, lastMasks := if length > 2 ^ 14 then 4096 else 2048 })
    stages (do schedule (attention G plan (← shared (M := byHeads) G plan)) atOnce) own
end Readable.Model.Long
