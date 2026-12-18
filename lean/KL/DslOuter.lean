-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslOuter.lean: judge models, which have proofs of their own, and a flag over their bits. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.DslValue
import Language.RegexText

namespace KL.Dsl

/-! **Public fields of judge models.** A _judge model_ is a second model whose answer gives a bit. Its public fields are a digest, which names its spec, possibly a start token, a greatest length of its input, the lengths of its prompt and its question, and an expected token. They are read from the fields (`Dsl.Value.field`) of a `Judge` whose model is a file, and whose lengths and expected token are integers. A negative integer counts as $0$, and a start token that is no integer as none. -/
structure Judge where
  model : String
  start_token : Option Nat
  (max_input prompt_length question_length expect : Nat)
  deriving DecidableEq, Repr
def Judge.read (x : Value) : Option Judge := do
  let n key : Option Nat := match x.field key with
    | .int k => some k.toNat | _ => none
  let .atom (.file digits) := x.field "model" | none
  guard (x.isNode "Judge")
  pure ⟨digits, n "start_token", ← n "max_input", ← n "prompt_length",
    ← n "question_length", ← n "expect"⟩

/-! **Value of a formula.** A bit for each name gives a formula (`Dsl.Rule`) its truth value. A formula _reads_ the names that occur in it. -/
def Rule.holds (bit : String → Bool) : Rule → Bool
  | .bit name => bit name
  | .not body => !body.holds bit
  | .and a b => a.holds bit && b.holds bit
  | .or a b => a.holds bit || b.holds bit
def Rule.reads : Rule → List String
  | .bit name => [name]
  | .not body => body.reads
  | .and a b | .or a b => a.reads ++ b.reads

/-! **Steps.** -/
theorem Rule.holds_congr {f g : String → Bool} : ∀ {rule : Rule}, (∀ x ∈ rule.reads, f x = g x) → rule.holds f = rule.holds g
  | .bit _, h => h _ (.head _)
  | .not body, h => congrArg (!·) (holds_congr (rule := body) h)
  | .and .., h | .or .., h => by simp only [holds, holds_congr fun x m => h x (List.mem_append_left _ m), holds_congr fun x m => h x (List.mem_append_right _ m)]

namespace Constraints
variable (block : Constraints)

/-! **The inner part of a block.** The judge models of a constraint block (`Dsl.Constraints`) are the items that can be read as such (`Dsl.Judge`). Its formula is _outer_ if it reads the name of one (`Dsl.Rule.holds`). The _inner part_ is the block without its judge models and its outer formula. The names of the judge models are dropped from the names to reveal, and so is `flag` if the formula is outer. -/
def judges : List (String × Judge) :=
  block.items.filterMap fun (name, x) => (Judge.read x).map (name, ·)
def judgeNames : List String := block.judges.map fun (name, _) => name
def outerFlag : Option Rule :=
  block.flag.filter (·.reads.any (· ∈ block.judgeNames))
def inner : Constraints :=
  let outer := block.outerFlag.isSome
  { block with
    items := block.items.filter fun (_, x) => Judge.read x = none
    flag := if outer then none else block.flag
    reveal := block.reveal.filter fun x =>
      x ∉ block.judgeNames ∧ ¬(outer ∧ x = "flag") }

/-! **Steps.** -/
def has (kind : String) : Bool := block.items.any (·.2.isNode kind)

/-! **Blocks for a judge model alone.** A constraint block is _for a judge model alone_ if its one item is a judge model (`Dsl.Judge`), which is all that it reveals, and it has no formula and no tokenizer. -/
def judge : Option (String × Judge) := match block.items, block.judges with
  | [_], [x] => if block.flag = none ∧ block.reveal = [x.1] ∧ block.tokenizer.isWord "none" then some x else none
  | _, _ => none

/-! **Steps.** -/
/-- The names of the revealed bits. -/
def shown : List String := block.reveal.filter fun x => !(block.items.lookup x).any (·.isNode "Scored")

end Constraints

namespace Spec
variable (spec : Spec)

/-! **The inner spec.** The _inner spec_ is the spec (`Dsl.Spec`) with each constraint block replaced by its inner part (`Dsl.Constraints.inner`). The judge models of a spec are those of its blocks, and its outer formula is the first among theirs. The names of the judge models are the _outer bits_. -/
def inner : Spec := { spec with blocks := spec.blocks.map (·.inner) }
def judges : List (String × Judge) := spec.blocks.flatMap (·.judges)
def outerBits : List String := spec.judges.map fun (name, _) => name
def outerFlag : Option Rule := spec.blocks.findSome? (·.outerFlag)

/-! **Specs for a judge model alone.** These have one constraint block, which is for a judge model alone (`Dsl.Constraints.judge`). -/
def judging : Option (String × Judge) := match spec.blocks with | [block] => block.judge | _ => none

/-! **Steps.** -/
/-- What isn't offered, by name. -/
def outerFaults : List String := let shown := spec.inner.blocks.flatMap (·.shown) ++ spec.outerBits
  (if spec.blocks.all fun block => block.items.countP (·.2.isNode "Judge") = block.judges.length ∧ block.judges.all (·.1 ∈ block.reveal) ∧ (block.outerFlag.isSome → "flag" ∈ block.reveal) then []
    else ["a Judge names its model by a file and is revealed, and so is a flag that names it"]) ++
  (if spec.outerFlag.all (·.reads.all (shown.count · = 1)) ∧ spec.blocks.countP (·.outerFlag.isSome) ≤ 1 then [] else ["a flag that names a Judge reads revealed bits alone"]) ++
  if (spec.blocks.flatMap (·.items.map (·.1))).Nodup ∧ spec.outerBits.Nodup then [] else ["names differ"]
theorem outerBits_apart {spec : Spec} (fine : spec.outerFaults = []) : spec.outerBits.Nodup :=
  Decidable.by_contra fun no => by simp [outerFaults, no] at fine
theorem outerFlag_reads {spec : Spec} (fine : spec.outerFaults = []) : ∀ rule ∈ spec.outerFlag, ∀ x ∈ rule.reads, (spec.inner.blocks.flatMap (·.shown) ++ spec.outerBits).count x = 1 := fun rule m x k => by
  simp only [outerFaults, List.append_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not] at fine
  have := fine.1.2.1; rw [m] at this; exact of_decide_eq_true (List.all_eq_true.1 this x k)

end Spec
end KL.Dsl
