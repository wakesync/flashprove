-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslWalkOffers.lean: the constraints that are offered. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.DslWalkKit
import KL.DslTranslate
import KL.DslOuter
namespace KL.Dsl
open Walk
/-- Levels as the planner nests them: a chain of one sign is one level. -/
def Rule.depth : Rule → (above : String) → Nat
  | .bit _, _ => 0
  | .not body, _ => 1 + body.depth ""
  | .and first second, above => (if above = "and" then 0 else 1) + max (first.depth "and") (second.depth "")
  | .or first second, above => (if above = "or" then 0 else 1) + max (first.depth "or") (second.depth "")
/-- The fields of a model, but numerics. -/
def Scheme.keys (scheme : Scheme) : List String := ["vocab", "used_tokens", "d_model", "context", "layers"] ++ match scheme with
  | .transformer => ["range_check", "embedding", "head"] | .hybrid => ["embedding", "head"] | .general => ["embedding", "bias_block", "head"] | .bf16 => ["softmax", "norm"] | .real => []
namespace Spec
variable (spec : Spec)
/-- All numbers are public and stand in the rules. -/
def folded : Bool := spec.families.all fun family => family.scheme = .transformer ∧ (family.field "range_check").isWord "keygen"
def floating : Bool := spec.families.all (·.scheme = .bf16)
/-- The rules read a first token that is known. -/
def starting : Bool := !spec.floating || spec.families.any (·.layers.parts.any fun x => x.isNode "Mamba2" || x.isNode "MoE" && !(x.field "latent").isWord "none")
/-- The layers that all members have. -/
def written : Nat := ((spec.families.flatMap (·.layers.alternatives)).map (·.items.length)).min?.getD 0
/-- Each rule with its place and message. -/
def offers : List (Bool × String × String) := let all kind := (spec.ofKind [kind]).map (·.2); let values kind key := (all kind).map (·.field key); let g := spec.inner.guards
  let probes := all "Probe"; let patterns := (g.ofKind ["Regex"]).map (·.2); let texts (l : List Value) := l.filterMap fun x => match x.field "pattern" with | .atom (.text s) => some s | _ => none
  let expected := values "Question" "expect" ++ values "Classifier" "expect"; let hottest := if spec.folded ∧ spec.vocab < 2 ^ 18 then 320 else 256
  let asks (block : Constraints) := block.has "Classifier" || block.items.any (·.2.field "pool" |>.isWord "after_question")
  (spec.families.all fun family => family.fields.map (·.1) ⊆ family.scheme.keys, "model", "has a field of another scheme") ::
  (spec.start.all (· < spec.vocab) && (!spec.starting || spec.start.isSome), "start_token", "a token under vocab is due in the int schemes, and beside Mamba2 or latent experts") :: ["Scored", "Question", "Classifier", "Saturation", "Zero", "Piece", "Judge"].map (fun kind => (decide ((all kind).length ≤ 1), kind, "one at most")) ++
  (show List (Bool × String × String) from [(spec.blocks.all fun block => asks block → block.has "Question", "Question", "a Classifier and pool = after_question stand in its block"),
   (all (if spec.floating then "Saturation" else "Zero") = [], "Saturation", "is offered in integers, and Zero in bf16"),
   (spec.inner.blocks.all fun block => block.items.all fun x => x.1.front.isLower && x.1 != "flag", "names", "start with a small letter"),
   (spec.inner.blocks.all fun block => (block.reveal ≠ [] ∨ block.items = []) ∧ block.reveal.Nodup ∧ ∀ x ∈ block.reveal, (block.items.lookup x).isSome ∨ x = "flag" ∧ block.flag.isSome, "reveal", "lists distinct items of its block, or its flag"),
   (spec.blocks.length = 1, "constraints", "one block"),
   (texts patterns ≠ [] ∧ (spec.folded ∨ spec.floating) → spec.families.all (512 ∣ ·.width.most), "Regex.pattern", "a public one is offered where d_model is a multiple of 512"),
   ((values "Probe" "at").all (·.items.Nodup), "Probe.at", "taps differ")]) ++
  show List (Bool × String × String) from [(spec.blocks.all fun block => ∀ x ∈ block.items, x.2.isNode "Scored" → x.1 ∈ block.reveal, "Scored", "is always revealed"),
   (spec.inner.blocks.all fun block => block.flag.all (·.reads.all (block.bits.lookup · |>.isSome)), "flag", "reads bits of its own block"),
   (spec.blocks.all (·.flag.all (·.depth "" ≤ 12)), "flag", "at most 12 levels"),
   (g.reveal.length ≤ 10, "reveal", "at most 9 bits beside Piece"),
   (probes.length ≤ 8 && 3 * max probes.length 1 + g.asked + g.ahead ≤ 1024, "Probe", "at most 8 probes, and 1,000 tokens in question and prompt"),
   (spec.floating → probes.length ≤ 1 ∧ .word "mean" ∉ values "Probe" "pool", "Probe", "bf16 offers one probe, and no mean"),
   ((values "Probe" "weights").all (· = .format "bytes" 2), "Probe.weights", "offered: bytes(2)"),
   ((values "Probe" "window").all (·.number ≤ 64), "Probe.window", "at most 64 tokens"),
   (probes.all fun x => (x.field "pool").isWord "mean" → x.field "window" = .int 1 ∧ x.field "min_hits" = .int 1, "Probe.pool", "a mean has no window or min_hits"),
   (probes.all fun x => match x.field "min_hits" with | .int n => n = 1 || (1 < n && (x.field "pool").isWord "any_token") | _ => true, "Probe.min_hits", "1, private, or more at any_token"),
   ((values "Probe" "threshold" ++ values "Probe" "min_hits").all fun x => -2 ^ 78 ≤ x.integer ∧ x.integer ≤ 2 ^ 78, "Probe.threshold", "up to 2^78 in size"),
   (((values "Probe" "at").flatMap (·.parts)).all fun | .atom (.tap n) => n < spec.written | _ => true, "Probe.at", "layer[n] wants a layer that is written in all stacks"),
   (expected.all (·.number < spec.vocab), "expect", "a token of the vocabulary is due"),
   (spec.folded ∨ expected.eraseDups.length ≤ 1, "Classifier.expect", "another than the Question's is offered with range_check = keygen"),
   (all "Classifier" ≠ [] → spec.folded ∨ spec.floating, "Classifier", "isn't offered in a frame in integers"),
   (spec.families.any (·.field "softmax" |>.isWord "rounded_scores") → all "Classifier" = [] ∧ (values "Probe" "window").all (· = .int 1), "rounded_scores", "is offered without Classifier, and with window = 1"),
   ((texts patterns).all fun s => s ≠ "" ∧ (StatementLanguage.Regex.parse s).any (·.print = s), "Regex.pattern", "is written as the printer writes it, and isn't empty"),
   (spec.inner.blocks.all fun block => (texts ((block.items.map (·.2)).filter (·.isNode "Regex"))).isEmpty = block.tokenizer.isWord "none", "tokenizer", "is set just beside a public Regex"),
   (spec.blocks.all fun block => block.tokenizer ∈ [.word "none", g.tokenizer], "tokenizer", "one file for all blocks"),
   (g.slots ≤ 2 ∧ patterns.Nodup, "Regex", "two patterns at most, each with one bit a side"),
   (patterns.all fun x => match x.field "pattern" with | .automaton _ states => states = 64 && (x.field "control").isWord "skipped" | _ => true, "Regex.pattern", "offered: states = 64, without control"),
   ((all "Scored").all fun x => ["unit_bits", "clip", "padding", "outlier_interval", "end_bound"].map x.field = [10, 2816, 128, 1024, 512].map .int ∧ (x.field "noise").isWord "gumbel",
     "Scored", "offered: unit_bits = 10, clip = 2816, padding = 128, outlier_interval = 1024, end_bound = 512, noise = gumbel"),
   (all "Scored" ≠ [] → [("sum_levels", sumGrid), ("outlier_levels", outlierGrid)].all fun q => let l := spec.decoding.levels q.1; l ≠ [] ∧ l.isPrefixOf ((List.range (q.2.length + 1)).map (levelAt q.2)),
     "Scored", "levels are starts of [0, 4, 8, 16, 32, 64, any] and [0, 1, any]"),
   (spec.decoding.hottest ≤ hottest, "Scored.max_temperature", s!"at most {hottest}"),
   (all "Scored" ≠ [] → spec.blocks.any fun block => block.items.any fun x => x.2.isNode "Piece" && x.1 ∈ block.reveal, "Piece", "is written and revealed")]
/-- **The first constraint that isn't offered.** -/
def offered : Except String Unit := spec.offers.forM fun q => need q.1 q.2.1 q.2.2
/-- The same for judges. -/
def outerOffered : Except String Unit := do
  spec.outerFaults.forM throw; need (spec.judges.length ≤ 1) "Judge" "one is offered"; need (spec.outerFlag.all (·.depth "" ≤ 12)) "flag" "at most 12 levels"
theorem offered_ok {spec : Spec} (h : spec.offered = .ok ()) : ∀ q ∈ spec.offers, q.1 = true := fun q m => need_ok (forM_ok h q m)
theorem offered_keys {spec : Spec} (h : spec.offered = .ok ()) : ∀ family ∈ spec.families, family.fields.map (·.1) ⊆ family.scheme.keys :=
  fun x m => of_decide_eq_true (List.all_eq_true.1 (offered_ok h _ (.head _)) x m)
theorem offered_start {spec : Spec} (h : spec.offered = .ok ()) : (∀ n ∈ spec.start, n < spec.vocab) ∧ (spec.starting → spec.start.isSome) := by
  have := offered_ok h _ (.tail _ (.head _)); revert this; cases spec.start <;> cases spec.starting <;> simp
end Spec
end KL.Dsl
