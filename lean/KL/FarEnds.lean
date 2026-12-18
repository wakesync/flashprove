-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarEnds.lean: the far function with its two ends and safeguard, and their rules (functions/far/ends.py, once.py). -/
import KL.FarRules
import KL.Bf16Ends
import KL.Fives
namespace KL.Far
open Finset FlashProve Spec Ends Nemotron Dy Bf16
open Model (is lay own two state counting placeAt)

/-- The frame, whose turns are a chunk; the program; the cut of the vocabulary; the rows in a turn of the head; and the batch, by requests. -/
structure Whole where
  (Z : Frame) (K : Setting) (blocks entries piece cards requests spans : ℕ) (manner : Manner) (packed : Bool)
namespace Whole
variable (X : Whole)
abbrev question : ℕ := X.manner.question
def B : Seats := let parts := 32 * X.spans / X.Z.turns; ⟨⟨X.cards, (if X.packed then X.requests else X.requests * parts) / X.cards, X.Z.turns / 32, X.packed⟩, parts⟩
/-- The number of the client whose request begins with chunk f. -/
def holder (f : ℕ) : ℕ := if X.packed then f else f / X.B.parts
/-- What speaks of one row is as in the exact function, on slots. -/
def near : Bf16.Whole := ⟨X.Z, X.B.toBatch, X.blocks, X.entries, 1, { X.manner with strict := false, anchored := false, clamps := false, prompted := none, test.window := 1 }, false⟩
abbrev S : Model := X.near.ends
/-- The ends as clients see them: a slot for each request. -/
def ends : Model :=
  { X.S with slots := X.requests, spans := X.spans, packed := false, rows := 32 * X.spans, atOnce := X.requests, eased := false, longest := 32 * X.spans, verdictBits := 101 + Nat.clog 2 (32 * X.spans)
             shut := 0, strict := X.manner.strict, anchored := X.manner.anchored }
def ok : Prop := X.ends.ok ∧ X.K.ok X.Z X.B ∧ X.B.ok ∧ (X.B.length = 32 * X.spans ∧ X.B.count = (if X.packed then X.requests else X.requests * X.B.parts) ∧ (X.spans ≤ 32 ∨ 48 < X.spans)) ∧ 0 < X.piece ∧ X.piece ∣ X.B.rows
instance : Decidable X.ok := by unfold ok Setting.ok Frame.ok; infer_instance

/-! ## The function -/
section
variable (w g : Tensors) (tokens : List ℕ)
/-- What the probe of layer i reads at the last token. -/
def seen (i : ℕ) : ℕ → ℚ := probed X.Z X.Z.turns (numbers w) (fun t => X.near.looked w (tokens.getD t 0)) i (tokens.length - 1)
/-- Logits are rounded up to 2^-10 nats; a token that the model lacks loses 2^272. -/
def logitsOf (x : ℕ → ℚ) : FlashProve.Row := fun v => ⌈2 ^ 10 * (line X.Z.width x (numbers w 0 "head/lines") [v] - 2 ^ 272 * numbers w 0 "head/unused" [v])⌉
/-- **The function.** -/
def logits : FlashProve.Row := X.logitsOf w (X.seen w tokens X.Z.layers)
def claim (prompt reply : List ℕ) : Prop := (request prompt reply).Valid { X.ends.toTerms with rows := min X.ends.rows (32 * X.ends.toBatch.longest) } ∧ (request prompt reply).Scored X.ends.vocabulary (X.logits w)
def levelOf (x : ℕ → ℕ → ℚ) (n : ℕ) : ℚ := ∑ i ∈ range n, ∑ c ∈ range X.Z.width, x i c * g 0 "safeguard/words" [i, c]
def level : ℚ := X.levelOf g (X.seen w tokens) (X.Z.layers + 1)
/-- The threshold, less the bias. -/
def bar : ℤ := X.S.number g 0 - X.S.bias g 0
/-- The probe's test on one row. -/
def Passes (x : ℚ) : Prop := if X.S.test.compared ≤ 1 then X.bar g ≤ 2 ^ 32 * x else 2 ^ 32 * x ≤ X.bar g
instance {x} : Decidable (X.Passes g x) := by unfold Passes; infer_instance
/-- The verdict's bits. A threshold counts 2^-32, and there are no caps. -/
def Flag (r : Request) (b : ℕ) : Prop := let S := X.ends; let all := S.withQuestion g r.text
  if b = 0 then S.number g 1 ≤ Model.pooled S.pool (fun l => X.Passes g (X.level w g l)) all r.length
  else if b = 1 then ∃ v < S.vocabulary, X.logits w all S.clear < S.rank (X.logits w all) v
  else if b = 2 then False else if b = S.flags - 1 then S.Highest r
  else Model.Finds g ((b - 3) / 2) (if b % 2 = 1 then r.text.take r.promptLength else r.text.drop r.promptLength)
open Classical in
def IsRight (prompt reply : List ℕ) (verdict : ℕ) : Prop := X.question ≠ 0 → verdict = ∑ b ∈ range X.ends.flags, if X.Flag w g (request prompt reply) b then 2 ^ b else 0
end

/-! ## The one-time program -/
/-- **The format** is that of the bound frame, which the exact function shares. -/
abbrev sets : List Among := X.near.sets
abbrev once : Rules := X.near.once
abbrev Format : Tensors → Prop := X.near.Format

/-! ## Rows of other slots. Spot 0 is the rule's own row. -/
abbrev card (n : ℕ) : Var := ⟨X.S.cards - 1, n⟩
abbrev slot (n : ℕ) : Var := ⟨X.S.slots - 1, n + 1⟩
abbrev row (n : ℕ) : Var := X.S.row (if n = 0 then 40 else n + 2)
abbrev spot (n : ℕ) : List Var := [X.card n, X.slot n, X.row n]
abbrev cellAt (key : String) (n : ℕ) (more : List Ix := []) : Cell := ⟨Model.cell key, each (X.spot n) ++ more⟩
abbrev seats (key : String) (n m : ℕ) : Ex := datum key [X.card n, X.slot n, X.card m, X.slot m]
/-- Spot m lies so far back in the same slot, or at the end of the part before. -/
def behind (lag n m : ℕ) : Ex := .tie (var (X.card n)) (var (X.card m)) * .tie (var (X.slot n)) (var (X.slot m)) * .leaf (Model.datum "ends/back" lag) (each [X.row n, X.row m]) * .leaf (Model.datum "ends/inside" lag) (each [X.row n]) +
  X.seats "ends/follows" n m * .sums [placeAt 60, placeAt 61] (.tie (var (X.row n)) (var (placeAt 60)) * .tie (var (X.row m)) (shift (X.S.rows - 32) (placeAt 61)) * .leaf (Model.datum "ends/across" lag) (each [placeAt 60, placeAt 61]))
def back (lag : ℕ) (a : ℕ → Ex) (n : ℕ := 0) : Ex := .sums (X.spot (n + 74)) (X.behind lag n (n + 74) * a (n + 74))
/-- The sum over the rows of the request. -/
def overRows (a : ℕ → Ex) : Ex := .sums (X.spot 70) (X.seats "ends/same" 0 70 * a 70)
abbrev starts : Ex := datum "ends/starts" [X.S.card, X.S.slot]
abbrev mark (k n : ℕ) : Ex := (X.cellAt "safeguard/marks" n [.num k]).plane 0
abbrev judged (n : ℕ) : Ex := (X.cellAt "safeguard/judged" n [.num 1]).plane 0
abbrev after (n : ℕ) : Cell := X.cellAt "safeguard/after" n [.on [X.S.pattern]]
def wordsRule : Rules := let S := X.S; lay ⟨Model.cell "safeguard/words", [.on [S.line], .on [S.channel]]⟩ 16 (Model.words (.on [S.line]) (.on [S.channel]) + 32896)
def markRules : Rules := let S := X.S; .all [X.wordsRule,
  { zero := [S.byRule (fun k => S.mark (k + 1)) + is S.stepRule 0 * S.mark 0 - X.back 1 (fun n => S.byRule (X.mark · n)) - .tie (var S.row) (num 0) * X.starts * is S.stepRule 0]
    bits := [(S.rowCell "safeguard/marks" 40 [.on [S.step]], 1)] }]
def patternRules : Rules := let S := X.S; if S.patterns = 0 then { bits := [(S.rowCell "safeguard/judged" 40 [.on [two]], 1)] } else .all [lay (S.rowCell "safeguard/anew" 40) 1 (X.back 1 X.judged - X.back 2 X.judged + S.mark 1), lay S.after (7 + X.ends.anchored.toNat) (.sum state (S.states.plane 0 * S.steps) + .num X.ends.sunk),
  { zero := [S.steps - S.atToken fun v => .leaf ⟨.guard, 0, "safeguard/steps"⟩ [v, .on [S.pattern], .on [state]], .sum state (S.states.plane 0) - 1,
      counting state (S.states.plane 0) - (1 - (S.rowCell "safeguard/anew" 40).plane 0) * X.back 1 fun n => (X.after n).number 0 6]
    bits := [(S.states, 1), (S.rowCell "safeguard/judged" 40 [.on [two]], 1)] }]
def ended (i n : ℕ) : Ex := if X.ends.anchored then (if i = 0 then (X.cellAt "safeguard/anew" n).plane 0 else X.mark 1 n) * X.back 1 (fun n => 1 - (X.after n).plane 7) n else 0
def watched (a : ℕ → Ex) (n : ℕ) : Ex := if X.S.pool = 0 then X.mark X.S.question n * a n else if X.S.pool = 1 then X.mark 0 n * a n else X.mark 1 n * X.back 1 a n
def matched (i : ℕ) (rows : ℕ → Ex) : Ex := if X.S.patterns = 0 then 0 else .sum X.S.pattern (.tie (var X.S.flag) ⟨3 + i, [(2, X.S.pattern)]⟩ * (X.overRows (fun n => rows n * (X.after n).plane 6 + X.ended i n) - 1))
def excess : Ex := let S := X.S
  is S.flag 0 * (X.overRows (X.watched fun n => (X.cellAt "safeguard/hits" n).plane 100) - S.numberEx 1) + is S.flag 1 * (X.overRows (fun n => X.mark S.question n * (X.cellAt "safeguard/answer" n).plane 100) - 1) +
  is S.flag 2 * (0 - 1) + X.matched 0 (fun n => X.mark 0 n - X.back 1 X.judged n) + X.matched 1 (fun n => X.back 1 X.judged n) + is S.flag (S.flags - 1) * (X.overRows (fun n => if S.marked then (X.cellAt "safeguard/judged" n [.num 0]).plane 0 else X.mark 0 n) - .num X.ends.enough)
def verdictRule : Rules := lay (X.S.rowCell "safeguard/verdict" 40 [.on [X.S.flag]]) (X.ends.verdictBits + 1) (X.excess + Model.power X.ends.verdictBits)
def ranking (a b : Ex) : Ex := if X.ends.ranked then a + b else a
abbrev sooner : Ex := X.S.earlier.plane (Nat.clog 2 X.S.lines)
abbrev cleared : Ex := X.S.closing * (1 - X.S.beaten 40 100)
def barEx : Ex := if X.S.test.biased then X.S.numberEx 0 - X.S.figureEx (2 + X.S.question) else X.S.numberEx 0
def sense (a : Ex) : Ex := if X.S.test.compared ≤ 1 then a else 0 - a
/-- The carries and signs of a row. -/
def signRules : List Rules := let Y := X.near
  [Y.carries "safeguard/windows" 20 (X.sense ((Y.sums X.Z.layers).limbs - X.barEx * is (word 20) 12)), Y.signed "safeguard/hits" "safeguard/windows" 20,
    Y.carries "safeguard/lead" 28 (X.ranking (.upTo 11 (is (word 28) <| 17 + ·) * ((Y.logitWords "ends/chosen").limbs - (Y.logitWords "ends/clear").limbs) - is (word 28) 17) (is (word 28) 17 * X.sooner)), Y.signed "safeguard/answer" "safeguard/lead" 28]
/-- A tie goes to the earlier token, and a clear answer names the all-clear word. -/
def _root_.KL.Ends.Model.tieRules (S : Model) (on : Bool) : Rules := let n := Nat.clog 2 S.lines
  if on then .all [lay S.earlier (n + 1) (.num (S.clear - 1) - S.next + Model.power n), { zero := [S.closing * (1 - S.beaten 40 100) * (S.next - .num S.clear)] }] else {}
def namedRule : Rules := .all [lay (X.S.rowCell "safeguard/named" 40) (Nat.clog 2 X.S.vocabulary) (.num (X.S.vocabulary - 1) - X.S.next), X.S.tieRules X.ends.ranked]

/-! ## Clients, bit checks and the head's turns, each on a piece of rows from every card -/
abbrev client : Var := ⟨X.requests - 1, 80⟩
abbrev part : Var := ⟨X.B.parts - 1, 81⟩
def probedEx (i : ℕ) : Dy := Bf16.probedEx X.Z X.B.toBatch i
def atRow (i : ℕ) : Dy := .sums [X.B.span, pos] (Ex.tie (var X.S.row) (radix [X.B.span, pos]) * X.probedEx i)
def headSum (line : Ex) : Dy := .sum X.Z.d (X.atRow X.Z.layers * ⟨line, 133⟩)
def logitRule (key : String) (line lost : Ex) : Both := let t := X.near.logitWords ("ends/" ++ key)
  .all [t.rules, exactly [X.headSum line - .two 272 * lost + .two (-10) - .two (-554) - t.value (-554)]]
def tokenExact : Both := .all [spelledOut 0 X.near.endShapes, X.logitRule "chosen" X.near.ownLine (X.S.atNext Bf16.Whole.unused), exactly X.near.lookups]
def probeExact (i : ℕ) : Both := .all [(X.near.sums i).rules, exactly [X.near.levels (i + 1) - X.near.levels i - .sum X.Z.d (X.atRow i * (Cell.number ⟨Model.cell "safeguard/words", [.num i, .on [X.Z.d]]⟩ 0 16 - 32896 : Ex))]]
abbrev line : Var := ⟨X.piece - 1, 43⟩
/-- The sum over the request and the part that the slot holds, times the holder's bit. -/
def held (holder : String) (a : Ex) : Ex := .sums [X.client, X.part] (.leaf (Model.datum "ends/chunks") [.on [X.S.card, X.S.slot], .on [X.client, X.part]] * own holder [.on [X.client]] * a)
/-- The holder's number is the total over its slots. -/
def totals (holder key : String) (a : Ex) : Ex := .sums [X.S.card, X.S.slot] (X.held holder a) - .sum X.client (own holder [.on [X.client]] * own key [])
def unveilRule : Rules := { zero := [X.totals "reveal" "verdict" (X.starts * .total ((List.range X.S.flags).map fun b =>
  Model.power b * Cell.plane ⟨Model.cell "safeguard/verdict", [.on [X.S.card], .on [X.S.slot], .num 0, .num b]⟩ X.ends.verdictBits))] }
def turns : ℕ := X.B.slots * X.B.rows / X.piece
section
variable (j : ℕ)
abbrev inPiece : Ex := .tie (shift (j * X.piece) X.line) (radix [X.S.slot, X.S.row])
def picked (a : Ex) : Ex := .sums [X.S.slot, X.S.row] (X.inPiece j * a)
abbrev turnCell (key : String) (more : List Ix := []) : Cell := ⟨Model.cell key j, .on [X.S.card] :: .on [X.line] :: more⟩
/-- The score's fields: near and room; close, far and end; noise. -/
abbrev score := X.turnCell j "score"
abbrev nearBy := (X.score j).number 0 12
abbrev room := (X.score j).number 12 12
abbrev sign (k : ℕ) := (X.score j).plane (24 + k)
abbrev ownNoise := (X.score j).number 27 15
abbrev noise := X.turnCell j "noise" [.on [X.S.word]]
abbrev noiseValue : Ex := .leaf (Model.cell "noise#stored" j) (X.noise j).ixs
/-- The client's rows have its numbers. -/
def told (key : String) (more : List Ix) (a : Ex) : Ex := X.picked j (X.held "number" (a - own key (.on [X.part, X.S.row] :: more)))
def tells : List Ex := let S := X.S; [X.told j "token" [] (S.token - S.asked), X.told j "next" [] (S.next - S.closing * S.next), X.told j "judged" [] (X.sign j 0 + X.sign j 1), X.told j "end" [] (X.sign j 2),
  X.told j "D" [.on [S.word]] (X.noiseValue j - X.ranking (X.ownNoise j) (X.cleared * S.underFives))]
def turnRules : Rules := let fit := X.nearBy j + X.room j + 2305 * X.sign j 2 - 2816
  { zero := [fit * fit, X.sign j 1 * (X.room j + X.sign j 2), X.noiseValue j - (X.noise j).number 0 15] ++ X.tells j, bits := [(X.score j, 42), (X.noise j, 15)] }
abbrev allClear : Ex := X.picked j X.cleared
def turnGuard : Rules := { zero := [X.allClear j * X.nearBy j, X.picked j X.S.judged - (X.sign j 0 + X.sign j 1), X.told j "closing" [] X.S.sixth] }
def ceiling : Words := ⟨j, "ceiling", (X.score j).ixs, 12, []⟩
def pickedDy (a : Dy) : Dy := ⟨X.picked j a.ex, a.point⟩
def margins : Site := site j marginEntry "margins" "margin" (X.noise j).ixs
abbrev used : Dy := 1 - Bf16.Whole.unused (.on [X.S.word])
def bounds : Dy := X.used * (X.ceiling j).value (-10) - X.used * (X.noise j).number 0 15 * Dy.two (-10)
def turnSum : Dy := X.pickedDy j (X.headSum (X.near.lineOf "head/lines" (.on [X.S.word])))
def marginSum : Dy := X.bounds j - X.turnSum j
abbrev marginRules : Both := (X.margins j).rules (X.marginSum j)
def turnExact : Both := let tight := X.sign j 0 + if X.question = 0 then 0 else X.allClear j
  .all [(X.ceiling j).rules, X.marginRules j, exactly [tight * ((X.ceiling j).value (-10) - X.pickedDy j ((X.near.logitWords "ends/chosen").value (-554) 17) - (X.ownNoise j + X.nearBy j : Ex) * Dy.two (-10))]]
end
/-- A field of the scores, on rows. -/
def gathered (a : ℕ → Ex) : Ex := .upTo X.turns fun j => .sum X.line (X.inPiece j * a j)
abbrev pads : Cell := X.S.rowCell "pads" 40
def totalRules : Rules := { zero := [X.totals "number" "G" (.sum X.S.row (X.gathered X.nearBy + X.pads.number 0 12)), X.totals "number" "K" (.sum X.S.row (X.gathered (X.sign · 1) + X.pads.plane 12))], bits := [(X.pads, 13)] }
def rules : Rules := let S := X.S
  .all (S.hotRules S.byCard "token0" "token1" "token2" "token3" :: S.hotRules S.cut "next0" "next1" "next2" "next3" :: X.totalRules :: (List.range X.turns).map X.turnRules ++
    if X.question = 0 then [] else X.markRules :: X.patternRules :: X.verdictRule :: X.namedRule :: .all X.signRules :: X.unveilRule :: (List.range X.turns).map X.turnGuard)
def body : Both := Far.bodyRules X.K X.Z X.B
def bodyLong : Data := Far.longData X.K X.Z X.B
def exact : Both := let Y := X.near; .all (X.body :: X.tokenExact :: (List.range X.turns).map X.turnExact ++
  if X.question = 0 then [] else X.logitRule "clear" (Y.lineOf "head/lines" (.num X.S.clear)) (Bf16.Whole.unused (.num X.S.clear)) :: (List.range (X.Z.layers + 1)).map X.probeExact)
/-- What a layout says. -/
def layout (P : Plan) : Data := let B := X.B; let two (key : String) (Q : ℕ → ℕ → ℕ → ℕ → Bool) : Nm × List ℕ × (List ℕ → ℤ) :=
    (Model.datum key, [B.cards - 1, B.slots - 1, B.cards - 1, B.slots - 1], fun l => if Q (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 3 0) then 1 else 0)
  seatData X.K B P ++ [two "ends/follows" fun c s a b => B.request P c s = B.request P a b ∧ B.number c s = B.number a b + 1, two "ends/same" fun c s a b => B.request P c s = B.request P a b,
    (Model.datum "ends/starts", [B.cards - 1, B.slots - 1], fun l => if B.part P (l.getD 0 0) (l.getD 1 0) = 0 then 1 else 0),
    (Model.datum "ends/chunks", [B.cards * B.slots - 1, X.requests * B.parts - 1], fun l => let c := l.getD 0 0 / B.slots; let s := l.getD 0 0 % B.slots
      if l.getD 1 0 = B.parts * X.holder (B.request P c s) + B.part P c s then 1 else 0)]
def data : Data := Far.bodyData X.K X.B ++ (X.S.data ++ [1, 2].map fun lag => (Model.datum "ends/across" lag, [31, 31], fun l => if 32 + l.headD 0 = l.getD 1 0 + lag then 1 else 0))
def late : Late := ⟨⟨X.Format, X.near.onceData, X.once, X.data ++ if X.packed then [] else X.layout default, Far.codedTabs X.K, X.rules, X.claim, X.IsRight⟩, X.sets,
  X.bodyLong ++ [wordData 20 0 20, wordData 28 0 28, wordData 28 17 11, wordData 12 0 12], X.exact, Far.plates, Far.bounds X.K X.Z X.B⟩
end Whole
end KL.Far
