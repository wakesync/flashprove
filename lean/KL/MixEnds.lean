-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixEnds.lean: the two ends and the safeguard of the exact function around any body. After Bf16Ends. -/
import KL.Bf16Ends
import KL.ModelBlank
import KL.SpecLateTotal
namespace KL.Bf16.Mix
open Finset FlashProve Spec Ends Nemotron Dy _root_.KL.Bf16.Whole
open Model (cell is lay)

/-- A body with exact sums: its function on the embedded rows, its format and its rules. -/
structure Core where
  /-- What the probe of a layer reads at a position; after the last layer also the head. -/
  probed : Tensors → (ℕ → ℕ → ℚ) → (layer position : ℕ) → ℕ → ℚ
  probedEx : Batch → ℕ → Dy
  /-- Beside those of the exact function's frame. -/
  (sets : List Among) (once : Rules) (onceKeys : List String)
  (data long : Batch → Data) (tabs : List Tab) (plates : List Plate) (rules more : Batch → Both)
  (tags : Tags) (longKeys : List String) (blank : Blank) (naming : Batch → Naming)
  /-- The frame's names that a layer lacks, if any. -/
  lacking : Option (ℕ → List String) := none
/-- No layer lacks these. -/
def lastingKeys : List String := ["embedding/lines", "head/lines", "head/unused", "ends/odd", "last/gain", "last/numbers", "last/numbers/limbs0", "last/numbers/limbs1", "numbers1"]
def Core.lacks (C : Core) (n : Nm) : Bool := C.lacking.any fun f => n.key ∈ f n.layer ∧ n.key ∉ lastingKeys
/-- The rules that read no such name. -/
def _root_.KL.Spec.Rules.without (R : Rules) (p : Nm → Bool) : Rules := ⟨R.zero.filter (·.names.all (!p ·)), R.bits.filter (!p ·.1.table), R.within.filter (!p ·.1)⟩
def Core.present (C : Core) (X : Bf16.Whole) : List Among := match C.lacking with | none => X.sets | some _ => X.sets.filter fun q => !C.lacks ⟨.weight, q.layer, q.key⟩
def Core.kept (C : Core) (X : Bf16.Whole) : Rules := match C.lacking with | none => X.once | some _ => X.once.without C.lacks
/-- The format of the exact function on the names that the layers have, with further numbers and rules. -/
def Core.Format (C : Core) (X : Bf16.Whole) (w : Tensors) : Prop := (∀ q ∈ C.present X ++ C.sets, q.Holds w) ∧ (Rules.all [C.kept X, C.once]).Passes X.onceData w
/-- **What a body owes for soundness**, under any layout: a row's values are those of its own request. -/
structure Core.Forced (C : Core) (X : Bf16.Whole) : Prop where
  tabs : ∀ D, ∀ t ∈ C.tabs, t.One D (C.Format X)
  plates : ∀ t ∈ C.plates, t.Wide
  powers : powers 31 ∈ C.long X.B
  forces : ∀ S W L (u : ℕ → ℕ → ℚ) e n, X.B.admits S → Ok e → Based (C.data X.B ++ X.B.layout S) W → C.Format X W.weights → Beside (C.long X.B) W L → (C.rules X.B).Hold L → n ≤ 32 * X.B.spans →
    (∀ t < n, ∀ c < X.Z.width, L ⟨.long, 0, "embedded"⟩ [e X.B.card, e X.B.slot, t, c] / 2 ^ 133 = u t c) →
    let o := X.B.start S (e X.B.card) (e X.B.slot) (row X.B e); row X.B e < n → ∀ i ≤ X.Z.layers, (C.probedEx X.B i).val L e = C.probed W.weights (fun r => u (o + r)) i (row X.B e - o) (e X.Z.d)
  short : ∀ w u i t (y : ℕ → ℚ) A, C.Format X w → (∀ c < X.Z.width, |y c| ≤ A) → |∑ c ∈ range X.Z.width, C.probed w u i t c * y c| ≤ 2 ^ 142 * A

/-- The exact function's frame and ends, around another body. -/
structure Whole extends Bf16.Whole where
  core : Core
namespace Whole
variable (X : Whole)
def ok : Prop := (X.ends.alone 1).ok ∧ (0 < X.Z.width ∧ X.Z.width < 2 ^ 14 ∧ X.core.Forced X.toWhole) ∧ X.B.broad ∧ (X.B.packed → X.B.spans < 64 ∨ X.ends.prompted = none)

/-! ## The function -/
section
variable (w g : Tensors) (tokens : List ℕ)
/-- What the probe of layer i reads at the last token. -/
def seen (i : ℕ) : ℕ → ℚ := X.core.probed w (fun t => X.looked w (tokens.getD t 0)) i (tokens.length - 1)
/-- **The function**: logits are rounded up to 2^-10 nats; a token that the model lacks loses 2^272. -/
def logits : FlashProve.Row := fun v => ⌈2 ^ 10 * (line X.Z.width (X.seen w tokens X.Z.layers) (numbers w 0 "head/lines") [v] - 2 ^ 272 * numbers w 0 "head/unused" [v])⌉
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
/-- **The format**: bf16 numbers, for which the one-time rules have advice. -/
def Format (w : Tensors) : Prop := X.core.Format X.toWhole w

/-! ## The exact rules -/
variable (i j : ℕ)
/-- The probed row, on the axis of rows. -/
def atRow : Dy := Dy.sums [X.B.span, pos] (Ex.tie (var X.ends.row) (radix [X.B.span, pos]) * X.core.probedEx X.B i)
def headSum (line : Ex) : Dy := sum X.Z.d (X.atRow X.Z.layers * ⟨line, 133⟩)
def logitRule (key : String) (line lost : Ex) : Both := let t := X.logitWords ("ends/" ++ key)
  .all [t.rules, exactly [X.headSum line - two 272 * lost + two (-10) - two (-554) - t.value (-554)]]
def tokenExact : Both := .all [spelledOut 0 X.endShapes, X.logitRule "chosen" X.ownLine (X.ends.atNext unused), exactly X.lookups]
def probeExact : Both := .all [(X.sums i).rules, exactly [X.levels (i + 1) - X.levels i - sum X.Z.d (X.atRow i * (Cell.number ⟨cell "safeguard/words", [.num i, .on [X.Z.d]]⟩ 0 16 - 32896 : Ex))]]
def turnSum : Dy := X.picked j (X.headSum (X.lineOf "head/lines" (.on [X.ends.word])))
def marginSum : Dy := X.bounds j - X.turnSum j
def marginRules : Both := (X.margins j).rules (X.marginSum j)
def turnExact : Both := let S := X.ends; let tight := S.sign j 0 + if X.question = 0 then 0 else S.picked j (S.closing * (1 - S.beaten 40 100))
  .all [(X.ceiling j).rules, X.marginRules j, exactly [tight * ((X.ceiling j).value (-10) - X.picked j ((X.logitWords "ends/chosen").value (-554) 17) - (S.ownNoise j + S.near j : Ex) * two (-10))]]
def exact : Both := .all (X.core.rules X.B :: X.tokenExact :: (List.range X.ends.turns).map X.turnExact ++
  if X.question = 0 then [] else X.logitRule "clear" (X.lineOf "head/lines" (.num X.ends.clear)) (unused (.num X.ends.clear)) :: (List.range (X.Z.layers + 1)).map X.probeExact)
def marginPlate : Plate := let s := site 0 marginEntry "margins" "margin" []; single s.relaid s.given
def late : Late := ⟨⟨X.Format, X.onceData, .all [X.core.kept X.toWhole, X.core.once], X.core.data X.B ++ X.ends.data, X.core.tabs, X.rules, X.claim, X.IsRight⟩, X.core.present X.toWhole ++ X.core.sets,
  X.core.long X.B ++ [wordData 20 0 20, wordData 28 0 28, wordData 28 17 11, wordData 12 0 12], X.exact, marginPlate :: X.core.plates, []⟩
end Whole
end KL.Bf16.Mix
