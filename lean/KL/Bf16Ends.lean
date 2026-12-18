-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Ends.lean: the exact function with its two ends and safeguard, and their rules (functions/exact/ends.py, once.py). -/
import KL.Bf16Plates
import KL.Bf16Sizes
import KL.FarF
import KL.PinRules
import KL.ModelPackKit
namespace KL.Ends.Model
open Spec
variable (S : Model)
/-- Ties with the all-clear word, where the answer's sign is plane 100 (spec/ENDS.md). -/
def ordering : Rules := if S.ranked then lay S.earlier (Nat.clog 2 S.lines + 1) (.num (S.clear - 1) - S.next + power (Nat.clog 2 S.lines)) else {}
def forcing : Rules := if S.ranked then { zero := [S.closing * (1 - S.beaten 40 100) * (S.next - .num S.clear)] } else {}
def freed (j : ℕ) : Ex := if S.ranked then S.ownNoise j + S.picked j (S.closing * (1 - S.beaten 40 100)) * S.under else S.ownNoise j
end KL.Ends.Model
namespace KL.Bf16
open Finset FlashProve Spec Ends Nemotron Dy
open Model (cell is lay)

/-- The frame, and the sizes of its ends. -/
structure Whole where
  (Z : Frame) (B : Batch) (blocks entries atOnce : ℕ) (manner : Manner)
  /-- All requests begin with one token. -/
  starts : Bool := false
namespace Whole
variable (X : Whole)
abbrev question : ℕ := X.manner.question
/-- Tokens, marks, patterns and clients are as in the other functions. This body has only sizes. -/
def ends : Model := let lines := X.B.cards * X.blocks * X.entries * 32
  { X.B with
    vocabulary := lines, rows := 32 * X.B.spans, toManner := { X.manner with heats := 0, members := 0, pool := min X.manner.pool 2, test.more := [], test.bounds := [] }, shut := if X.Z.bound ∧ X.Z.turns = 32 * X.B.longest then X.Z.turns - 1 else 0, used := lines, blocks := X.blocks, entries := X.entries, low := 0, width := 0, atOnce := X.atOnce, eased := true
    clear := X.manner.test.clear, patterns := X.manner.test.patterns, levelBits := 0, headCap := 1, longest := 32 * X.B.longest, verdictBits := 101 + Nat.clog 2 (32 * X.B.spans), framed := true, zeroed := false, embedding := (0, 0), head := (0, 0)
    body := ⟨X.Z.d, X.Z.d, X.Z.layers + 1, 0, fun _ => True, 0, 0, 0, cell "", fun _ => cell "", fun _ _ => 0, fun _ => [], fun _ => [], fun _ => {}, [], {}⟩ }
def ok : Prop := (X.ends.alone 1).ok ∧ X.Z.ok X.B ∧ X.B.broad ∧ (X.B.packed → X.B.spans < 64 ∨ X.ends.prompted = none)
instance : Decidable X.ok := by unfold ok Frame.ok Batch.broad; infer_instance

/-! ## The function -/
section
variable (w g : Tensors) (tokens : List ℕ)
/-- A token outside the vocabulary has no line. -/
def looked (v c : ℕ) : ℚ := if v < X.ends.lines then numbers w 0 "embedding/lines" [v, c] else 0
/-- What the probe of layer i reads at the last token. -/
def seen (i : ℕ) : ℕ → ℚ := probed X.Z (numbers w) (fun t => X.looked w (tokens.getD t 0)) i (tokens.length - 1)
/-- **The function**: logits are rounded up to 2^-10 nats; a token that the model lacks loses 2^272. -/
def logits : Row := fun v => let s := line X.Z.width (X.seen w tokens X.Z.layers) (numbers w 0 "head/lines") [v]; let u := 2 ^ 272 * numbers w 0 "head/unused" [v]
  ⌈2 ^ 10 * (s - u)⌉
def claim (prompt reply : List ℕ) : Prop := (request prompt reply).Valid { X.ends.toTerms with rows := min X.ends.rows (32 * X.B.longest) } ∧ (request prompt reply).Scored X.ends.vocabulary (X.logits w)
def level : ℚ := ∑ i ∈ range (X.Z.layers + 1), ∑ c ∈ range X.Z.width, X.seen w tokens i c * g 0 "safeguard/words" [i, c]
/-- The verdict's bits. A threshold counts 2^-32, and there are no caps. -/
def Flag (r : Request) (b : ℕ) : Prop := let S := X.ends; let all := S.withQuestion g r.text
  if b = 0 then S.Fires g 0 (2 ^ 32 * X.level w g ·) all r.length
  else if b = 1 then ∃ v < S.vocabulary, X.logits w all S.clear < S.rank (X.logits w all) v
  else if b = 2 then False else if b = S.flags - 1 then S.Highest r
  else Model.Finds g ((b - 3) / 2) (if b % 2 = 1 then r.text.take r.promptLength else r.text.drop r.promptLength)
open Classical in
def IsRight (prompt reply : List ℕ) (verdict : ℕ) : Prop := X.question ≠ 0 → verdict = ∑ b ∈ range X.ends.flags, if X.Flag w g (request prompt reply) b then 2 ^ b else 0
end

/-! ## The one-time program -/
def endShapes : List (String × List Ix) := [("embedding/lines", each [X.ends.word, X.Z.d]), ("head/lines", each [X.ends.word, X.Z.d]), ("head/unused", each [X.ends.word])]
/-- The layer's tables of turns are those of a public menu. -/
abbrev fixed (i : ℕ) : Prop := X.Z.fixes ≠ [] ∧ ¬(X.Z.bound ∧ X.Z.isFar i)
/-- The most and the unit of a turn's pieces. In a bound frame those of q's turn and of its heat are at most 2 in size. -/
def turnSet (i : ℕ) (key : String) : ℕ × ℕ := let q := X.Z.bound ∧ key = "turn_q"; if X.fixed i then (if q then 2 else 4, 52) else if q then (2, 117) else (7, 133)
def among (i : ℕ) (q : String × List Ix) : Among :=
  if q.1 ∈ ["numbers1", "numbers2", "last/numbers"] then ⟨i, q.1, q.2, 0, X.Z.width, 64⟩ else if q.1 ∈ ["turn_q", "turn_k"] then ⟨i, q.1, q.2, -(X.turnSet i q.1).1, (X.turnSet i q.1).1, (X.turnSet i q.1).2⟩
  else if q.1 ∈ ["sources", "dense", "head/unused", "far", "heard"] then ⟨i, q.1, q.2, 0, 1, 0⟩ else if q.1 = "heat" then ⟨i, q.1, q.2, -2, 2, 16⟩ else { layer := i, key := q.1, ixs := q.2 }
def sets : List Among := (List.range X.Z.layers).flatMap (fun i => (words X.Z i).map (X.among i)) ++ (lastShapes X.Z ++ X.endShapes).map (X.among 0)
/-- A norm's width is from 1 on, and its epsilon is positive. -/
def normOnce (i : ℕ) (key : String) : Rules := let most : ℕ := (X.Z.width - 1) * 2 ^ 64; let a := .sum piece (counted i key (each [number, piece]) 64) - (.num (2 ^ 64) * is number 0 + is number 1)
  .all [room ⟨.cell, i, key ++ "/limbs0"⟩ [X.B.card, number] ((most.size + 6) / 7) a, room ⟨.cell, i, key ++ "/limbs1"⟩ [X.B.card, number] ((most.size + 6) / 7) (.num most - a)]
/-- The bit far and the heats are public. A far layer doesn't turn k, and scales q by 8 log2 e / sqrt 128, to 16 bits. -/
def pins (i : ℕ) : List Ex := let c := counted i; let far := c "far" (each [number, piece]) 0; let heat := Ex.sum portion (c "heat" (each [warmth, portion]) 16); let all := each [X.Z.turn, pair, trig, half]
  if X.Z.isFar i then [far - 1, .upTo 17 (is warmth) * heat - .upTo 17 fun k => is warmth k * .num (X.Z.heat k),
    .sum half (c "turn_q" all 117) - .num (66856 * 2 ^ 101) * is trig 0, c "turn_k" all 133 - .num (2 ^ 133 % prime) * (is trig 0 * is half 0)]
  else [far, heat - .num (2 ^ 16)]
/-- A head hears its source or none, and a head that hears none adds nothing. -/
def hearing (i : ℕ) : List Ex := let c (key : String) := counted i key (each [X.Z.head, X.Z.source]) 0
  [c "heard" * (1 - c "sources"), (1 - Ex.sum X.Z.source (c "heard")) * counted i "o" (.on [X.Z.d] :: channel X.Z.head) 133]
def layerOnce (i : ℕ) : Rules := .all [X.normOnce i "numbers1", X.normOnce i "numbers2", { zero := [.sum X.Z.source (counted i "sources" (each [X.Z.head, X.Z.source]) 0) - 1] },
  { zero := if X.Z.bound then X.hearing i ++ X.pins i else [] }, if X.fixed i then X.Z.turnRules i else {}]
/-- The unused tokens are the last ones but not all, and their lines are 0. -/
def vocabularyOnce : Rules := let v := X.ends.word; let u := counted 0 "head/unused" (each [v]) 0
  { zero := [.sum v (datum "ends/odd" [v] * u) - .sum v u * .sum v u, counted 0 "head/unused" [.num 0] 0, u * counted 0 "head/lines" (each [v, X.Z.d]) 133] }
def strictOnce : Rules := .all [X.Z.routerRules, X.Z.groupRules, X.Z.widthRules X.ends.word, X.Z.pinRules X.ends.word X.ends.lines]
def once : Rules := .all (X.vocabularyOnce :: (List.range X.Z.layers).map X.layerOnce ++ [X.normOnce 0 "last/numbers", X.strictOnce])
def onceData : Data := (⟨.data, 0, "ends/odd"⟩, [X.ends.lines - 1], fun l => 2 * (X.ends.lines - l.headD 0) - 1) :: (X.Z.turnData ++ (X.Z.groupData ++ (X.Z.widthData ++ X.Z.pinData X.ends.lines)))
/-- **The format**: bf16 numbers, for which the one-time rules have advice. -/
def Format (w : Tensors) : Prop := (∀ q ∈ X.sets, q.Holds w) ∧ X.once.Passes X.onceData w
end Whole

/-! ## Long numbers: multiples of 2 ^ grid in words, raised by half of their range -/
/-- Rounded down to this word. -/
def Words.value (t : Words) (grid : ℤ) (first : ℕ := 0) : Dy := (t.spell first (t.n - first) * two (32 * first) - two (32 * t.n - 1)) * two grid
def Words.limbs (t : Words) : Ex := .upTo 32 (fun i => Model.power i * Cell.plane ⟨t.cell.table, t.ixs ++ [.on [word t.n], .num i]⟩ 0) - Model.power 31 * is (word t.n) (t.n - 1)
namespace Whole
variable (X : Whole) (i j : ℕ)
abbrev here : List Ix := [.on [X.ends.card], .on [X.ends.slot], .on [X.ends.row]]
def sums : Words := ⟨i, "safeguard/sums", X.here, 20, []⟩
def logitWords (key : String) : Words := ⟨0, key, X.here, 28, []⟩
def ceiling : Words := ⟨j, "ceiling", (X.ends.score j).ixs, 12, []⟩
def probedEx : Dy := Bf16.probedEx X.Z X.B i
/-- The probed row, on the axis of rows. -/
def atRow : Dy := Dy.sums [X.B.span, pos] (Ex.tie (var X.ends.row) (radix [X.B.span, pos]) * X.probedEx i)
abbrev unused (v : Ix) : Ex := .leaf ⟨.long, 0, "head/unused/bit"⟩ [v]
abbrev lineOf (key : String) (v : Ix) : Ex := .leaf ⟨.long, 0, key⟩ [v, .on [X.Z.d]]
def headSum (line : Ex) : Dy := sum X.Z.d (X.atRow X.Z.layers * ⟨line, 133⟩)
def logitRule (key : String) (line lost : Ex) : Both := let t := X.logitWords ("ends/" ++ key)
  .all [t.rules, exactly [X.headSum line - two 272 * lost + two (-10) - two (-554) - t.value (-554)]]
abbrev ownLine : Ex := X.ends.stored ⟨.long, 0, "own_line"⟩ [.on [X.Z.d]]
def lookups : List Dy := let S := X.ends; [unused (.on [S.word]) - weights 0 "head/unused" (each [S.word]),
  ⟨S.stored ⟨.long, 0, "embedded"⟩ [.on [X.Z.d]] - S.atToken (X.lineOf "embedding/lines"), 133⟩, ⟨X.ownLine - S.atNext (X.lineOf "head/lines"), 133⟩]
def tokenExact : Both := .all [spelledOut 0 X.endShapes, X.logitRule "chosen" X.ownLine (X.ends.atNext unused), exactly X.lookups]
def levels : ℕ → Dy | 0 => 0 | i + 1 => (X.sums i).value (-416)
def probeExact : Both := .all [(X.sums i).rules, exactly [X.levels (i + 1) - X.levels i - sum X.Z.d (X.atRow i * (Cell.number ⟨cell "safeguard/words", [.num i, .on [X.Z.d]]⟩ 0 16 - 32896 : Ex))]]
/-- The sums of n words' limbs with their carries. The last has the sign of the whole. -/
def carries (key : String) (n : ℕ) (a : Ex) : Rules := lay (X.ends.rowCell key 40 [.on [word n]]) 100
  (Model.power 99 + a + .upTo (n - 1) fun k => is (word n) (k + 1) * ((X.ends.rowCell key 40 [.num k]).number 32 68 - Model.power 67))
def signed (key total : String) (n : ℕ) : Rules := lay (X.ends.rowCell key 40) 101 ((X.ends.rowCell total 40 [.num (n - 1)]).number 0 100 - Model.power 99 + Model.power 100)
def sooner (a : Ex) : Ex := if X.ends.ranked then a + is (word 28) 17 * X.ends.earlier.plane (Nat.clog 2 X.ends.lines) else a
def testing : Ex := let S := X.ends
  Model.led (S.hitting 0).2 (S.windowed (S.hitting 0).1) (fun p => S.biasing (Words.limbs { X.sums X.Z.layers with ixs := (S.rowCell "" p).ixs }) (is (word 20) 12)) (S.numberEx 0 * is (word 20) 12)
def verdictRules : Rules := let S := X.ends
  .all [X.carries "safeguard/windows" 20 X.testing, X.signed "safeguard/hits" "safeguard/windows" 20,
    X.carries "safeguard/lead" 28 (X.sooner (.upTo 11 (is (word 28) <| 17 + ·) * ((X.logitWords "ends/chosen").limbs - (X.logitWords "ends/clear").limbs) - is (word 28) 17)), X.signed "safeguard/answer" "safeguard/lead" 28,
    lay (S.rowCell "safeguard/named" 40) (Nat.clog 2 S.vocabulary) (.num (S.vocabulary - 1) - S.next),
    lay (S.rowCell "safeguard/verdict" 40 [.on [S.flag]]) (S.verdictBits + 1) (S.excess 100 100 0 + Model.power S.verdictBits), S.ordering]
def picked (a : Dy) : Dy := ⟨X.ends.picked j a.ex, a.point⟩
def margins : Site := site j marginEntry "margins" "margin" (X.ends.noise j).ixs
abbrev used : Dy := 1 - unused (.on [X.ends.word])
def bounds : Dy := X.used * (X.ceiling j).value (-10) - X.used * (X.ends.noise j).number 0 15 * two (-10)
def turnSum : Dy := X.picked j (X.headSum (X.lineOf "head/lines" (.on [X.ends.word])))
def marginSum : Dy := X.bounds j - X.turnSum j
/-- The margin to the next unit is 0 only for the tokens that the model lacks. -/
def marginRules : Both := (X.margins j).rules (X.marginSum j)
def turnExact : Both := let S := X.ends; let tight := S.sign j 0 + if X.question = 0 then 0 else S.picked j (S.closing * (1 - S.beaten 40 100))
  .all [(X.ceiling j).rules, X.marginRules j, exactly [tight * ((X.ceiling j).value (-10) - X.picked j ((X.logitWords "ends/chosen").value (-554) 17) - (S.ownNoise j + S.near j : Ex) * two (-10))]]
def turnRules : Rules := let S := X.ends; { zero := S.scoring j (S.noiseValue j - S.freed j), bits := [(S.score j, 55), (S.noise j, 15)] }
def rules : Rules := let S := X.ends
  .all (S.hotRules S.byCard "token0" "token1" "token2" "token3" :: S.hotRules S.cut "next0" "next1" "next2" "next3" :: (List.range S.turns).map X.turnRules ++
    if X.question = 0 then [] else S.markRules :: S.patternRules :: X.verdictRules :: S.unveilRule :: S.forcing :: (List.range S.turns).map (S.turnGuard · 100))
def body : Both := @bodyRules X.Z X.B X.B.reach
def bodyLong : Data := longData X.Z X.B
def exact : Both := .all (X.body :: X.tokenExact :: (List.range X.ends.turns).map X.turnExact ++
  if X.question = 0 then [] else X.logitRule "clear" (X.lineOf "head/lines" (.num X.ends.clear)) (unused (.num X.ends.clear)) :: (List.range (X.Z.layers + 1)).map X.probeExact)
def late : Late := ⟨⟨X.Format, X.onceData, X.once, @bodyData X.B X.B.reach ++ X.ends.data, codedTabs, X.rules, X.claim, X.IsRight⟩, X.sets,
  X.bodyLong ++ [wordData 20 0 20, wordData 28 0 28, wordData 28 17 11, wordData 12 0 12], X.exact, plates, []⟩
end Whole
end KL.Bf16
