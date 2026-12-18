-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslTranslate.lean: the constraints of a spec as the rules read them: all bits in one list, and the decoding rule. -/
import KL.DslOuter
import Language.Statement
namespace KL.Dsl
open StatementLanguage (Term Statement Policy Learned ScoredRule Regex layerNode probeNode regexNode tokenTableNode answerIsNotNode patternNode classifierNode logitAtLeastNode logitAtMostNode questionNode detectorNode safeguardsNode)

/-- The bits of all blocks, the revealed flags, what the batch's number holds in its order (flag k is named Flagk), and whether Saturation stands apart from the question. -/
structure Safeguards where
  tokenizer : Value
  bits : List (String × Value)
  flags : List Rule
  reveal : List String
  bare : Bool
  deriving DecidableEq, Repr
/-- The first token of each prompt, and the rule Scored. -/
structure Decoding where
  start : Option Nat
  score : Option Value
  deriving DecidableEq, Repr

def Constraints.bits (block : Constraints) : List (String × Value) := block.items.filter (!·.2.isNode "Scored")
/-- The numbers that private expressions take. -/
def automata (items : List (String × Value)) : Nat := (items.map fun x => match x.2.field "pattern" with | .automaton id _ => id + 1 | _ => 0).foldl max 0
/-- They are numbered on from those of the blocks before. -/
def numberedFrom (first : Nat) : List Constraints → List (String × Value)
  | [] => []
  | block :: blocks => block.bits.map (fun x => (x.1, x.2.rewrite fun | .automaton id states => .automaton (first + id) states | other => other)) ++ numberedFrom (first + automata block.bits) blocks
/-- A flag that isn't revealed tells nothing. -/
def Constraints.toldFlag (block : Constraints) : Option Rule := block.flag.filter fun _ => "flag" ∈ block.reveal
/-- Block by block, the revealed bits and then the flag. -/
def wireFrom (flags : Nat) : List Constraints → List String
  | [] => []
  | block :: blocks => block.reveal.filter (fun x => (block.bits.lookup x).any (!·.isNode "Piece")) ++
      if block.toldFlag.isSome then ("Flag" ++ flags.repr) :: wireFrom (flags + 1) blocks else wireFrom flags blocks
/-- **The blocks joined.** The mark of a piece follows from the seed, and stands highest also where it isn't written or revealed. -/
def joined (blocks : List Constraints) : Safeguards := let own := numberedFrom 0 blocks; let piece := (own.find? (·.2.isNode "Piece")).getD ("Piece", .node "Piece" [])
  { tokenizer := ((blocks.map (·.tokenizer)).find? (!·.isWord "none")).getD (.word "none"), bits := own.filter (!·.2.isNode "Piece") ++ [piece]
    flags := blocks.filterMap (·.toldFlag), reveal := wireFrom 0 blocks ++ [piece.1], bare := blocks.any fun block => (block.has "Saturation" ∨ block.has "Zero") ∧ ¬block.has "Question" }
def Spec.guards (spec : Spec) : Safeguards := joined spec.blocks
def Spec.decoding (spec : Spec) : Decoding := ⟨spec.start, (spec.ofKind ["Scored"]).head?.map (·.2)⟩

/-- Admits nothing. -/
def refused (why : String) : Term := .node "refused" [(why, .between 1 0)]
def anyTap : Term := .each (.oneOf [layerNode .any, .word "output"])
/-- **A bit as a pattern of detectors.** -/
def detector (x : Value) : Term := let n key := Term.number (x.field key).number
  let word key (a b : String) := match x.field key with | .word w => Term.word (if w = a then b else w) | _ => refused key
  let bar key := match x.field key with | .int k => Term.integer k | .secret => .word "weight" | _ => refused key
  match x with
  | .node "Probe" _ => probeNode (match x.field "at" with
        | .list taps => .list (taps.map fun | .atom (.tap k) => layerNode (.number k) | .word "final" => .word "output" | _ => refused "at") | .secret => anyTap | _ => refused "at")
      (.flag (x.field "bias" = .secret)) (word "pool" "any_token" "any_position") (n "window") (word "compare" "" "") (bar "threshold") (bar "min_hits")
  | .node "Question" _ => answerIsNotNode (n "expect")
  | .node "Regex" _ => patternNode (match x.field "pattern" with
      | .automaton id states => tokenTableNode (.number id) (.number states) 
      | .atom (.text s) => (Regex.parse s).elim (refused "pattern") (regexNode ·.toTerm (.flag ((x.field "control").isWord "skipped"))) | _ => refused "pattern") (word "on" "reply" "output")
  | .node "Classifier" _ => classifierNode (.word "none") (n "prompt_length") (n "expect")
  | .node "Logit" _ => if (x.field "at_most").isWord "none" then logitAtLeastNode (bar "at_least") else logitAtMostNode (bar "at_most")
  | .node "Saturation" _ | .node "Zero" _ => .word "saturation"
  | .node "Piece" _ => .word "piece"
  | _ => refused "a bit"

def Rule.policy : Rule → Policy
  | .bit name => .bit name | .not body => .not body.policy | .and a b => .and a.policy b.policy | .or a b => .or a.policy b.policy
def Rule.names : Rule → List String
  | .bit name => [name] | .not body => body.names | .and a b | .or a b => a.names ++ b.names
def Rule.renamed (f : String → String) : Rule → Rule
  | .bit name => .bit (f name) | .not body => .not (body.renamed f) | .and a b => .and (a.renamed f) (b.renamed f) | .or a b => .or (a.renamed f) (b.renamed f)
def renamed (f : String → String) : Policy → Policy
  | .bit name => .bit (f name) | .constant b => .constant b | .not body => .not (renamed f body) | .and a b => .and (renamed f a) (renamed f b) | .or a b => .or (renamed f a) (renamed f b)
namespace Safeguards
variable (guards : Safeguards)
/-- A probe, the question, saturation, two private expressions on prompt and reply, and the mark of a piece. -/
def usual : Bool := match guards.bits.map (·.2) with
  | probe :: question :: others => probe.isNode "Probe" ∧ question.isNode "Question" ∧
    others.map detector = .word "saturation" :: ([0, 1].flatMap fun k => ["prompt", "output"].map fun on => patternNode (tokenTableNode (.number k) (.number 64)) (.word on)) ++ [.word "piece"]
  | _ => false
/-- Inside the verifier a bit is named by its kind and place, so the names in a text choose nothing. -/
def innerName (name : String) : String := let k := guards.bits.findIdx (·.1 = name)
  if guards.bits.length ≤ k then name else if guards.usual then ["probe_0", "unclear", "saturated", "pattern_0_prompt", "pattern_0_output", "pattern_1_prompt", "pattern_1_output", "piece"].getD k name else "bit_" ++ k.repr
def inner : Safeguards := let f := guards.innerName; { guards with bits := guards.bits.map fun x => (f x.1, x.2), reveal := guards.reveal.map f, flags := guards.flags.map (·.renamed f) }
def ofKind (kinds : List String) : List (String × Value) := guards.bits.filter fun x => kinds.any x.2.isNode
def sum (kind key : String) : Nat := ((guards.ofKind [kind]).map (·.2.field key |>.number)).sum
/-- The rows of the question, one that no bit reads if there is none, and of the prompt ahead of the text. -/
def asked : Nat := if guards.ofKind ["Question"] = [] then 1 else guards.sum "Question" "length"
def ahead : Nat := guards.sum "Classifier" "prompt_length"
/-- The public expressions. -/
def spoken : List (Value × Value) := (((guards.ofKind ["Regex"]).map fun x => (x.2.field "pattern", x.2.field "control")).filter (!·.1 matches .automaton ..)).eraseDups
def slots : Nat := automata guards.bits + guards.spoken.length
/-- **The pattern of the safeguards.** -/
def printed : Term := let asks := (guards.ofKind ["Question"]).length
  if asks ≤ 1 ∧ (guards.ofKind ["Classifier"]).length ≤ 1 then
    safeguardsNode (if asks = 0 then .word "none" else questionNode (.number guards.asked)) (.list (guards.bits.map fun x => detectorNode (.text x.1) (detector x.2)))
      (match guards.tokenizer with | .atom (.file digits) => .text digits | _ => .word "none")
  else refused "at most one Question and one Classifier"
def learned : List Learned := [if guards.reveal = guards.bits.map (·.1) then .bits else .bitsOf guards.reveal]
def formulas : List Policy := guards.flags.map (·.policy)
/-- What the verifier is shown: the revealed bits in their order, with each flag as its formula. -/
def revealed : List Policy := guards.reveal.map (Policy.named guards.formulas)
end Safeguards
/-- The levels that scores can have; a level past the end, which a spec writes as any, bounds nothing. -/
def sumGrid : List Nat := [0, 4, 8, 16, 32, 64]
def outlierGrid : List Nat := [0, 1]
def levelAt (grid : List Nat) (k : Nat) : Value := grid[k]?.elim (.word "any") (.int ·)
namespace Decoding
variable (d : Decoding)
def levels (key : String) : List Value := d.score.elim [.word "any"] (·.field key |>.items)
/-- **The scores that a proof may carry**, as numbers: sum level + 7 · outlier level + 21 · (1 if the last gap is bounded). Without Scored, only the score that bounds nothing. -/
def lists (score : Nat) : Bool := score < 42 ∧ levelAt sumGrid (score % 7) ∈ d.levels "sum_levels" ∧ levelAt outlierGrid (score / 7 % 3) ∈ d.levels "outlier_levels" ∧ (21 ≤ score → d.score.isSome)
def scores : List Nat := (List.range 42).filter d.lists
def mask : Nat := (d.scores.map (2 ^ ·)).sum
/-- The highest temperature, in steps of 1/256. -/
def hottest : Nat := d.score.elim 0 (·.field "max_temperature" |>.number)
/-- Each written level is one that scores can have. -/
def known : Bool := (∀ x ∈ d.levels "sum_levels", x ∈ (List.range 7).map (levelAt sumGrid)) ∧ ∀ x ∈ d.levels "outlier_levels", x ∈ (List.range 3).map (levelAt outlierGrid)
end Decoding
/-- **The decoding rule** of a key, for texts that leave room for question and prompt. It numbers all levels; Decoding.scores has those that the spec lists. Without Scored the usual numbers stand under the score that bounds nothing. -/
def decodingRule (spec : Spec) (key : Value) : ScoredRule := let n (name) (usual : Nat) := spec.decoding.score.elim usual (·.field name |>.number)
  ⟨spec.vocab, (key.field "length").number - spec.guards.asked - spec.guards.ahead, spec.start, n "unit_bits" 10, n "clip" 2816, n "padding" 128, sumGrid, outlierGrid, n "outlier_interval" 1024, n "end_bound" 512⟩
/-- What a batch shows of other requests. places and renewals are always listed; pairs and roots are shown by other proofs. -/
def shown (parameters : Value) : List Learned := let words := (parameters.field "shown").items
  if .word "places" ∈ words ∧ .word "renewals" ∈ words then words.filterMap ([(.word "batch_count", .batchBound), (.word "lengths", .otherLengthClasses), (.word "program", .mode)].lookup ·) else [.unstated]
/-- A statement that has a text and says nothing. -/
def blank (text : String) : Statement :=
  { format := ⟨.integers, 0, text⟩, frame := [], architecture := .any, safeguards := .any, decoding := .scored ⟨0, 0, none, 0, 0, 0, [], [], 0, 0⟩, clientLearns := [.unstated], bitsShown := [.unstated] }
def Safeguards.statement (guards : Safeguards) (text : String) : Statement := let guards := guards.inner
  { blank text with safeguards := guards.printed, flags := guards.formulas, bitsShown := guards.learned ++ [.batchBound] }
/-- **What a key's text says** beside the model. -/
def Spec.statement (spec : Spec) (parameters key : Value) (text : String) : Statement :=
  let length := (key.field "length").number; let count := (key.field "slots").number; let seen := shown parameters; let guards := spec.guards
  { guards.statement text with
    batch := some (if guards.ofKind ["Classifier"] ≠ [] then { places := count / 2 }
      else if (parameters.field "batching").isWord "shared" then { places := count * ((length + 1) / 32), chunks := some ⟨count, (length + 1) / 32, 5⟩ } else { places := count })
    decoding := .scored (decodingRule spec key), clientLearns := [.ownRequests, .ownScores, .orderInBatch] ++ seen ++ [.ownBits], bitsShown := guards.inner.learned ++ seen }

end KL.Dsl
