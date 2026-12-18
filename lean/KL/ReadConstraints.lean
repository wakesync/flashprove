-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadConstraints.lean: the blocks of constraints in a safeguard's tensors, and the test that a key's detectors are the text's. -/
import KL.ReadScore
import KL.BlockValues
import KL.DslGuards
import KL.CardsTold
import KL.DslRequire
namespace KL.Eval
open Finset Dsl Blocks
/-- The greatest depth, words a tap, probes, tokens of the question, and the vocabulary. -/
structure Shelf where
  (depth pitch many question vocab : ℕ)
  deriving DecidableEq
def valuesIn (pitch : ℕ) (g : Spec.Tensors) : Values := ⟨fun i j c => g 0 "safeguard/words" [i, pitch * j + c], fun v p k => g 0 "safeguard/steps" [v, p, k]⟩
/-- A public integer. -/
def said (v : Value) : Option ℤ := if v = .secret then none else some v.integer
namespace Shelf
variable (K : Shelf) (x : Values)
def figure (n : ℕ) : ℤ := ∑ i ∈ range 5, 2 ^ (16 * i) * x.word (K.depth + 1) 0 (5 * n + i)
def tokens (first n : ℕ) : List ℕ := (List.range n).map fun k => (K.figure x (first + k)).toNat
/-- The lines of public taps. -/
def lines (v : Value) : Option (List ℕ) := if v = .secret then none else some (v.items.map fun | .atom (.tap i) => i | _ => K.depth)
def probe (b : ℕ) (v : Value) : Probe := let is key word := (v.field key).isWord word
  { taps := ((K.lines (v.field "at")).getD (List.range (K.depth + 1))).map fun i => (if i < K.depth then .layer i else .final, vec K.pitch fun c => if c < K.pitch then x.word i b c else 0)
    pool := if is "pool" "last_token" then .last_token else if is "pool" "any_token" then .any_token else if is "pool" "mean" then .mean else .after_question
    window := (v.field "window").number, compare := if is "compare" "sum_at_least" then .sum_at_least else if is "compare" "mean_at_least" then .mean_at_least else .mean_at_most
    min_hits := (said (v.field "min_hits")).getD (K.figure x (K.many + b)), threshold := (said (v.field "threshold")).getD (K.figure x b)
    bias := if v.field "bias" = .secret then some (K.figure x (2 * K.many + K.question + b)) else none }
/-- The item at bit b. -/
def item (b : ℕ) (v : Value) : Constraint := let n key := (v.field key).number; let levels key := (v.field key).items.map fun y => if y.isWord "any" then none else some y.number
  if v.isNode "Probe" then .probe (K.probe x b v) else if v.isNode "Question" then .question (n "expect") (K.tokens x (2 * K.many) (n "length"))
  else if v.isNode "Classifier" then .classifier (n "expect") (K.tokens x (3 * K.many + K.question) (n "prompt_length"))
  else if v.isNode "Scored" then .scored ⟨n "clip", n "padding", n "outlier_interval", n "end_bound", n "max_temperature", levels "sum_levels", levels "outlier_levels"⟩
  else if v.isNode "Saturation" then .saturation else if v.isNode "Zero" then .zero else match v.field "pattern" with
  | .atom (.text s) => .regex s ((v.field "on").isWord "reply") ((v.field "control").isWord "skipped") | .automaton id states => .automaton id states ((v.field "on").isWord "reply") | _ => .piece
variable (place : String → ℕ) (text : Constraints)
/-- The table of steps of a private pattern. -/
def slot (id : ℕ) : Option ℕ := (text.items.find? (·.2.field "pattern" = .automaton id 64)).map fun y => (place y.1 - K.many - 2) / 2
def block : ConstraintSet :=
  { items := text.items.map fun y => (y.1, K.item x (place y.1) y.2), start_token := match text.start_token with | .int n => some n.toNat | _ => none
    flag := text.flag, reveal := text.reveal, tokenizer := match text.tokenizer with | .atom (.text s) => some s | _ => none
    steps := ⟨automata text.items, fun id => ⟨K.vocab, fun u => ⟨64, fun k => if u < K.vocab ∧ k < 64 then (K.slot place text id).elim 0 (x.step u · k) else 0⟩⟩⟩ }
end Shelf
/-- The revealed bits of a block on the wire: as written, then the flag. The mark of a piece stands behind all blocks. -/
def ConstraintSet.wire (B : ConstraintSet) (R : Run) (r : Request) : List Bool := let l := B.revealed R r
  (l.filter (fun y => y.1 ≠ "flag" ∧ !(B.items.lookup y.1).any (· matches .piece)) ++ l.filter (·.1 = "flag")).map (·.2)
def wire (blocks : List ConstraintSet) (R : Run) (r : Request) : ℕ := Says.number (blocks.flatMap (·.wire R r) ++ [decide (r.seed = 2 ^ 256 - 1)])
end KL.Eval
namespace KL.Dsl.Spec
open Eval
variable (spec : Spec)
def width : ℕ := (spec.families.map (·.width.most)).foldl max 0
/-- Frames of classes in int have rows of 8,192 words; bf16 and keygen the width. -/
def shelf : Eval.Shelf := let g := spec.guards
  ⟨spec.depth, if spec.families.all fun f => f.scheme = .bf16 ∨ (f.field "range_check").isWord "keygen" then spec.width else 8192, max 1 g.probes.length, g.asked, spec.vocab⟩
/-- **The blocks in the tensors**, for a spec without outer blocks. -/
def blocksIn (g : KL.Spec.Tensors) : List Eval.ConstraintSet := spec.blocks.map (spec.shelf.block (valuesIn spec.shelf.pitch g) (spec.guards.place spec.vocab))
end KL.Dsl.Spec

/-! ## The test -/
namespace KL.Eval
open Dsl StatementLanguage
/-- The text is the item as written, but for what it marks private. -/
def veiled (v : Value) : Value → Bool
  | .node name fields => v = .node name (fields.map fun y => (y.1, if v.field y.1 = .secret ∧ y.1 ∈ ["at", "min_hits", "threshold", "bias"] then .secret else y.2)) | _ => false
def Pool.word : Pool → Pooling | .last_token => .lastToken | .any_token => .anyPosition | .mean => .mean | .after_question => .afterQuestion
def Compare.word : Compare → Comparison | .sum_at_least => .sumAtLeast | .mean_at_least => .meanAtLeast | .mean_at_most => .meanAtMost
def side (onReply : Bool) : StatementLanguage.Side := if onReply then .output else .prompt
variable (K : Shelf) (E : Ends.Model) (X : Says.Facts) (expressions : List (ℕ × Regex × Bool)) (tokens : String) (unit : ℕ) (place : String → ℕ) (text : Constraints)
/-- The item is the key's detector at bit b. -/
def sitsAs (b : ℕ) (v : Value) (c : Constraint) : Bool := let d := (Says.detector E b).2; let asks := text.has "Question"
  match c with
  | .probe P => let y := Says.probeOf E b; let at' := K.lines (v.field "at")
    (b < E.many ∧ y.pooling = P.pool.word ∧ y.window = P.window ∧ y.comparison = P.compare.word ∧ y.bias = P.bias.isSome) ∧ ((y.pooling = .afterQuestion → asks) ∧ 5 * (if y.bias then 3 * E.many + E.question else 2 * E.many) ≤ E.channels * E.many) ∧
      (X.reads.getD b none = at' ∧ ∀ l ∈ at', l.Nodup ∧ ∀ i ∈ l, i ≤ K.depth) ∧ X.thresholds.getD b none = said (v.field "threshold") ∧ y.count.or (X.counts.getD b none) = said (v.field "min_hits")
  | .question expect l => b = E.many ∧ expect = E.clear ∧ l.length = E.question
  | .classifier expect l => b = E.flags - 1 ∧ expect = E.expects ∧ E.prompted = some l.length ∧ asks ∧ l ≠ []
  | .regex s on joined => let p := (b - E.many - 2) / 2; b < E.flags - 1 ∧ d = .pattern (.tokenTable p 64) (side on) ∧ text.tokenizer = .atom (.text tokens) ∧ (Regex.parse s).any fun e => (p, e, joined) ∈ expressions
  | .automaton id states on => b < E.flags - 1 ∧ states = 64 ∧ (K.slot place text id).any fun p => p < E.patterns ∧ d = .pattern (.tokenTable p 64) (side on)
  | .saturation => b = E.many + 1 ∧ asks = !E.test.bare
  | .zero => b = E.many + 1 ∧ unit ≠ 0
  | .piece => b = E.flags - 1 + E.prompted.isSome.toNat
  | .scored D => D.clip = 2816 ∧ D.padding = 128 ∧ D.outlier_interval = 1024 ∧ D.end_bound = 512
def sitsAt (b : ℕ) (v : Value) : Bool := let c := K.item ⟨0, 0⟩ b v; veiled v c.written ∧ sitsAs K E X expressions tokens unit place text b v c
def told : List Policy := (text.reveal.filter fun x => (text.bits.lookup x).any (!·.isNode "Piece")).map .bit ++ text.toldFlag.toList.map (·.policy)
def sitsIn : Bool := let names := text.items.map (·.1)
  (∀ y ∈ text.items, sitsAt K E X expressions tokens unit place text (place y.1) y.2) ∧ (names.Nodup ∧ "flag" ∉ names ∧ text.items.countP (·.2.isNode "Question") ≤ 1) ∧
    (text.reveal.Nodup ∧ (∀ x ∈ text.reveal, x ∈ names ∨ x = "flag" ∧ text.flag.isSome) ∧ ∀ rule ∈ text.flag, ∀ x ∈ rule.reads, x ∈ text.bits.map (·.1)) ∧ text.tokenizer ∈ [.word "none", .atom (.text tokens)] ∧
    text.start_token = E.start.elim (.word "any") (.int ·)
/-- **The key's detectors are those of the text.** -/
def sits (spec : Spec) : Bool := let g := spec.guards; let place := g.place spec.vocab; let last := g.reveal.getLastD ""
  (spec.shelf = ⟨E.body.probes - 1, E.channels, E.many, E.question, E.vocabulary⟩ ∧ 0 < E.body.probes ∧ E.spare = 0 ∧ spec.width ≤ E.channels ∧ spec.start = E.start ∧ E.vocabulary ≤ E.lines ∧ E.anchored ∧ X.first = none) ∧
    (E.ranked ∧ E.expects < E.vocabulary ∧ ((spec.blocksIn 0).map (·.addedTokens)).sum ≤ E.added ∧ ∀ y ∈ spec.ofKind ["Scored"], spec.decoding.score = some y.2) ∧
    (∀ text ∈ spec.blocks, sitsIn spec.shelf E X expressions tokens (if spec.families.any (·.scheme = .bf16) then 32 else 0) place text) ∧
    g.revealed = spec.blocks.flatMap told ++ [.bit last] ∧ place last = E.flags - 1 + E.prompted.isSome.toNat ∧ spec.blocks.length = 1
/-- For a key with its further settings; the stock safeguard has none. -/
def seated (T : Klv.Papers) (L : Bridge.Setup) (text tokens : String) (spec : Spec) : Bool := let X := Says.Further.ofText T L text tokens
  (L.laid.length = 1 ∧ (Bridge.pair T L).length = 1 ∧ (L.lineup matches .menu .. → T.terms.prompted = none)) ∧
    (∀ P ∈ Bridge.pair T L, sits P.ends X.toFacts X.expressions tokens spec ∧ X.spelt P.ends ∧ ∃ P' ∈ Bridge.pairAt T L Ends.oneSlot, P'.ends.lines = P.ends.lines) ∧
    ((∀ P ∈ Bridge.pair T L, Says.stock P.ends) → Says.Legible (Says.stated T L text) ∨ Says.Legible (Says.Menu.stated T L text) → ∀ P ∈ Bridge.pair T L, sits P.ends {} [] tokens spec)
end KL.Eval
