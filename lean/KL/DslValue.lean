-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslValue.lean: values of an elaborated spec. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.DslSyntax

namespace KL.Dsl

/-! **Atoms.** An _atom_ is an integer, a decimal number (`Dsl.Decimal`), a digest, a file named by its digest, a string, a word, or the input of a layer. -/
inductive Atom where
  | int (value : Int)
  | real (value : Decimal)
  | digest (digits : String)
  | file (digits : String)
  | text (value : String)
  | word (name : String)
  | tap (layer : Nat)  -- layer[i].input
  deriving DecidableEq, Repr

/-! **Values of the spec language.** A _value_ is a parsed expression of the spec language.

It may be an atom (`Dsl.Atom`), a constructor with named fields, a list, or a value marked as _entries by layer_.
Or it leaves something open: a variable with bounds and a step, bounds and a step alone, the mark `private`, a variable with a value, an automaton with an identifier and a number of states, a choice between two values, or a repeated layer, whose number of repetitions is a variable with bounds and a step. -/
inductive Value where
  | atom (value : Atom)
  | node (name : String) (fields : List (String × Value))
  | list (items : List Value)
  | byLayer (entries : Value)  -- by_layer(entries)
  | size (name : String) (low high step : Nat)
  | upTo (low high step : Nat)  -- private low <= high step g
  | secret  -- private
  | once (name : String) (body : Value)  -- private name = body
  | automaton (id states : Nat)  -- private(id, states)
  | choice (first second : Value)  -- first | second
  | times (name : String) (low high step : Nat) (layer : Value)
  deriving Repr

namespace Value

/-! **Integers and words as values.** Integers and words are values. The default value is the empty list. -/
instance : Inhabited Value := ⟨.list []⟩
@[match_pattern] abbrev int (n : Int) : Value := .atom (.int n)
@[match_pattern] abbrev word (name : String) : Value := .atom (.word name)

/-! **The test of equality.** Two values pass the test if they have the same form, and their components pass it or are equal. -/
mutual
def same : Value → Value → Bool
  | .atom a, .atom b => a == b
  | .node f a, .node g b => f == g && sameFields a b
  | .list a, .list b => sameList a b
  | .byLayer a, .byLayer b => same a b
  | .size x l h g, .size y m k f => x == y && (l == m && (h == k && g == f))
  | .upTo l a g, .upTo m b f => l == m && (a == b && g == f)
  | .secret, .secret => true
  | .once x a, .once y b => x == y && same a b
  | .automaton l h, .automaton m k => l == m && h == k
  | .choice a b, .choice c d => same a c && same b d
  | .times x l h g a, .times y m k f b =>
    x == y && (l == m && (h == k && (g == f && same a b)))
  | _, _ => false
termination_by structural a => a
def sameList : List Value → List Value → Bool
  | [], [] => true
  | a :: as, b :: bs => same a b && sameList as bs
  | _, _ => false
termination_by structural as => as
def sameFields : List (String × Value) → List (String × Value) → Bool
  | [], [] => true
  | (key, a) :: as, (key', b) :: bs =>
    key == key' && same a b && sameFields as bs
  | _, _ => false
termination_by structural as => as
end

/-! **Steps.** -/
mutual
theorem same_iff : (a b : Value) → (same a b = true ↔ a = b)
  | .atom _, b | .size .., b | .upTo .., b | .secret, b | .automaton .., b => by cases b <;> simp [same]
  | .list as, b => by cases b <;> simp [same, sameList_iff as]
  | .node _ as, b => by cases b <;> simp [same, sameFields_iff as]
  | .times _ _ _ _ a, b | .byLayer a, b | .once _ a, b => by cases b <;> simp [same, same_iff a]
  | .choice a c, b => by cases b <;> simp [same, same_iff a, same_iff c]
theorem sameList_iff : (as bs : List Value) → (sameList as bs = true ↔ as = bs)
  | [], bs => by cases bs <;> simp [sameList]
  | a :: as, bs => by cases bs <;> simp [sameList, same_iff a, sameList_iff as]
theorem sameFields_iff : (as bs : List (String × Value)) → (sameFields as bs = true ↔ as = bs)
  | [], bs => by cases bs <;> simp [sameFields]
  | (_, a) :: as, bs => by
    rcases bs with _ | ⟨⟨key, b⟩, bs⟩ <;> simp [sameFields, same_iff a, sameFields_iff as, and_assoc]
end

/-! **Decidable equality.** The test (`Dsl.Value.same`) decides equality of values. -/
instance : DecidableEq Value := fun a b => decidable_of_iff _ (same_iff a b)

/-! **Parts of a value.** The _parts_ of a value are the value itself and all values within it, in order. -/
mutual
def parts : Value → List Value
  | .node name fields => .node name fields :: partsOfFields fields
  | .list items => .list items :: partsOfItems items
  | .choice first second =>
    .choice first second :: (first.parts ++ second.parts)
  | .times name low high step layer =>
    .times name low high step layer :: layer.parts
  | .byLayer entries => .byLayer entries :: entries.parts
  | .once name body => .once name body :: body.parts
  | other => [other]
def partsOfItems : List Value → List Value
  | [] => []
  | item :: items => item.parts ++ partsOfItems items
def partsOfFields : List (String × Value) → List Value
  | [] => []
  | (_, value) :: fields => value.parts ++ partsOfFields fields
end

/-! **Rewriting.** _Rewriting_ applies a map on values to each part of a value, from the inside out. -/
mutual
def rewrite (rule : Value → Value) : Value → Value
  | .node name fields => rule (.node name (rewriteFields rule fields))
  | .list items => rule (.list (rewriteItems rule items))
  | .choice first second =>
    rule (.choice (first.rewrite rule) (second.rewrite rule))
  | .times name low high step layer =>
    rule (.times name low high step (layer.rewrite rule))
  | .byLayer entries => rule (.byLayer (entries.rewrite rule))
  | .once name body => rule (.once name (body.rewrite rule))
  | other => rule other
def rewriteItems (rule : Value → Value) : List Value → List Value
  | [] => []
  | item :: items => item.rewrite rule :: rewriteItems rule items
def rewriteFields (rule : Value → Value) :
    List (String × Value) → List (String × Value)
  | [] => []
  | (key, value) :: fields =>
    (key, value.rewrite rule) :: rewriteFields rule fields
end

/-! **Steps.** -/
/-- The alternatives of a choice; another value stands alone. -/
def alternatives : Value → List Value
  | .choice first second => first.alternatives ++ second.alternatives
  | other => [other]

/-! **Public values.** A value is _public_ if none of its parts (`Dsl.Value.parts`) leaves something open. -/
def isPublic (value : Value) : Bool := value.parts.all fun
  | .atom _ | .node .. | .list _ | .byLayer _ => true
  | _ => false

/-! **Reading a value.** The _field_ of a constructor under a name is the first one of this name. If there is none, or the value is no constructor, it is the word `none`.
A value may be a given word, or a constructor of a given name. Read as an integer, a natural number or a list, a value of another kind gives $0$ or the empty list, and a negative integer gives the natural number $0$. A list of integers is read item by item.
An index selects an item of a list, or the empty list past its end, and leaves another value as it is. Several indices select in turn. The _width_ of a value is the number in its field `width`. -/
def field (value : Value) (key : String) : Value :=
  match value with
  | .node _ fields => (fields.lookup key).getD (.word "none")
  | _ => .word "none"
def isWord (value : Value) (name : String) : Bool := value = .word name
def isNode (value : Value) (name : String) : Bool :=
  match value with | .node own _ => own = name | _ => false
def integer : Value → Int | .int n => n | _ => 0
def number (value : Value) : Nat := value.integer.toNat
def items : Value → List Value | .list items => items | _ => []
def integers (value : Value) : List Int := value.items.map integer
def entry (value : Value) (path : List Nat) : Value := path.foldl
  (fun | .list items, i => items.getD i (.list []) | other, _ => other) value
def width (format : Value) : Nat := (format.field "width").number

/-! **Bounds of values.** The _bound_ of an integer $n$ is $\max(n, 0)$, that of a value with bounds is the upper one, and that of a list is its length. A choice has the larger bound of its sides, and a variable with a value has the bound of this value. Any other value, also `private`, has the bound $0$. -/
def most : Value → Nat
  | .atom (.int n) => n.toNat
  | .size _ _ high _ | .upTo _ high _ | .times _ _ high _ _ => high
  | .list items => items.length
  | .choice a b => max a.most b.most
  | .once _ body => body.most
  | _ => 0

/-! **Values in a layer.** The value _in layer $i$_ has each list of entries by layer replaced (`Dsl.Value.rewrite`) by entry $i$, or by the empty list if there is none. -/
def inLayer (i : Nat) : Value → Value := rewrite fun
  | .byLayer (.list entries) => entries.getD i (.list [])
  | other => other

/-! **Substitution of files.** Take a list of names of files, each with a value. Each file in a value is replaced by the first value of its name, if it has one (`Dsl.Value.rewrite`). A field that the spec source leaves out is a file too: its name is the digest of the file of constants, a slash and the field's path. If the field may be missing, it is the constructor `optional` with a mark and a value, and becomes the word `none` if the mark remains a file, else the value.
In a list of layers, also within a choice, lists of entries by layer in item $i$ are moreover replaced as in layer $i$ (`Dsl.Value.inLayer`). This holds for those written in the item and for those that are the value of a file. -/
def chosen : Value → Value
  | .node "optional" [(_, .atom (.file _)), _] => .word "none"
  | .node "optional" [_, (_, value)] => value
  | other => other
def filled (files : List (String × Value)) : Value → Value := rewrite fun
  | .atom (.file digits) => (files.lookup digits).getD (.atom (.file digits))
  | other => other.chosen
def placed (files : List (String × Value)) (i : Nat) : Value → Value :=
  rewrite fun
    | .byLayer (.list entries) => entries.getD i (.list [])
    | .atom a => match filled files (.atom a) with
      | .byLayer (.list entries) => entries.getD i (.list [])
      | other => other
    | other => other.chosen
def stacked (files : List (String × Value)) : Value → Value
  | .list layers => .list (layers.mapIdx (placed files))
  | .choice first second => .choice (first.stacked files) (second.stacked files)
  | other => other.filled files

/-! **Steps.** -/
def keys (value : Value) : List String := value.parts.filterMap fun | .atom (.file digits) => some digits | _ => none
/-- The digest in the name of a file or of an entry. -/
def _root_.KL.Dsl.base (key : String) : String := .ofList (key.toList.takeWhile (· ≠ '/'))
def files (value : Value) : List String := value.keys.map base

mutual
/-- **The second value fixes the sizes, choices and depth that the first leaves open**, at the values σ of the variables. The word private stays, and so does the name of a value that is made once. -/
def Fixes (σ : String → Value) : (spec fixed : Value) → Prop
  | .node name fields, fixed => ∃ own, fixed = .node name own ∧ FieldsFix σ fields own
  | .list items, fixed => ∃ own, fixed = .list own ∧ ItemsFix σ items own
  | .choice first second, fixed => first.Fixes σ fixed ∨ second.Fixes σ fixed
  | .size name low high step, fixed => fixed = σ name ∧ ∃ n : Nat, fixed = .int n ∧ low ≤ n ∧ n ≤ high ∧ step ∣ n
  | .upTo low high step, fixed => ∃ n : Nat, fixed = .int n ∧ low ≤ n ∧ n ≤ high ∧ step ∣ n
  | .times _ low high step layer, fixed => ∃ own, fixed = .list own ∧ (low ≤ own.length ∧ own.length ≤ high ∧ step ∣ own.length) ∧ ∀ item ∈ own, layer.Fixes σ item
  | .once name body, fixed => fixed = .once name (σ name) ∧ body.Fixes σ (σ name)
  | .atom a, fixed => fixed = .atom a
  | .byLayer entries, fixed => fixed = .byLayer entries
  | .secret, fixed => fixed = .secret
  | .automaton id states, fixed => fixed = .automaton id states
termination_by structural spec => spec
def ItemsFix (σ : String → Value) : List Value → List Value → Prop
  | [], own => own = []
  | item :: items, own => ∃ first rest, own = first :: rest ∧ item.Fixes σ first ∧ ItemsFix σ items rest
termination_by structural items => items
def FieldsFix (σ : String → Value) : List (String × Value) → List (String × Value) → Prop
  | [], own => own = []
  | (key, value) :: fields, own => ∃ first rest, own = (key, first) :: rest ∧ value.Fixes σ first ∧ FieldsFix σ fields rest
termination_by structural fields => fields
end

end Value

/-! **Names of schemes.** These are, in this order, the values of the field `numerics`: `real`, which names no quantization scheme, `int_transformer`, `int_hybrid`, `int_general` and `bf16`. -/
inductive Scheme | real | transformer | hybrid | general | bf16
  deriving DecidableEq, Repr

/-! **Steps.** -/
def Scheme.word : Scheme → String
  | real => "real" | transformer => "int_transformer" | hybrid => "int_hybrid" | general => "int_general" | bf16 => "bf16"
def Scheme.whole (scheme : Scheme) : Bool := scheme ∈ [transformer, hybrid, general]

/-! **Model blocks.** A _model block_ has the name of a scheme (`Dsl.Scheme`), named fields (`Dsl.Value`), _requirements_ on sizes, and _variants_, which are lists of further fields. -/
structure Model where
  scheme : Scheme
  fields : List (String × Value)
  requires : List Value := []
  variants : List (List (String × Value)) := []
  deriving DecidableEq, Repr

namespace Model
variable (model : Model)

/-! **Fields of a model block.** Fields are read as those of a constructor (`Dsl.Value.field`). The _number of tokens_ and the _context_ are the natural numbers in `vocab` and `context`. The width and the used tokens are the fields `d_model` and `used_tokens`.
The _greatest depth_ is the bound (`Dsl.Value.most`) of the field `layers`. The _residual blocks_ of layer $i$ are the items of its entry $i$, taken in layer $i$ (`Dsl.Value.inLayer`). A name and a map $f$ give the largest bound of $f(x)$ over the parts $x$ of this field that are constructors of this name, or $0$. -/
def value : Value := .node "model" model.fields
def field (key : String) : Value := model.value.field key
def vocab : Nat := (model.field "vocab").number
def context : Nat := (model.field "context").number
def width : Value := model.field "d_model"
def usedTokens : Value := model.field "used_tokens"
def layers : Value := model.field "layers"
def depth : Nat := model.layers.most
def blocks (i : Nat) : List Value :=
  ((model.layers.entry [i]).inLayer i).items
def most (name : String) (number : Value → Value) : Nat :=
  ((model.layers.parts.filter (·.isNode name)).map
    (number · |>.most)).foldl max 0

/-! **Files and variants in a model block.** Files are substituted in all fields (`Dsl.Value.filled`), in `layers` as in a list of layers, and the fields `constants` and `scales` are dropped. Variant $k \ge 0$ of a model block has the fields of this variant appended, if it exists, and no variants. -/
def filled (files : List (String × Value)) : Model :=
  let own := model.fields.filter fun (key, _) => key ∉ ["constants", "scales"]
  { model with fields := own.map fun (key, value) =>
      (key, if key = "layers" then value.stacked files
        else value.filled files) }
def variant (k : Nat) : Model := { model with
  fields := model.fields ++ model.variants.getD k [], variants := [] }

/-! **Steps.** -/
/-- The second fixes what the family leaves open on the text. -/
def Fixes (family : Model) (σ : String → Value) (fixed : Model) : Prop := (fixed.scheme = family.scheme ∧ fixed.requires = family.requires ∧ fixed.variants = family.variants) ∧ family.value.Fixes σ fixed.value

end Model

/-! **Formulas.** A _formula_ is built from names by negation, conjunction and disjunction. -/
inductive Rule where
  | bit (name : String)
  | not (body : Rule)
  | and (first second : Rule)
  | or (first second : Rule)
  deriving DecidableEq, Repr

/-! **Constraint blocks.** A _constraint block_ has values for the start token and the tokenizer, named values called _items_, possibly a formula (`Dsl.Rule`), and a list of names to reveal. -/
structure Constraints where
  start_token : Value := .word "any"
  tokenizer : Value := .word "none"
  items : List (String × Value)
  flag : Option Rule
  reveal : List String
  deriving DecidableEq, Repr

/-! **Secret constraint blocks.** A constraint block is _secret_ if some item isn't public (`Dsl.Value.isPublic`) or is a probe, question, classifier or judge model. -/
def Constraints.secret (block : Constraints) : Bool :=
  block.items.any fun (_, item) => !item.isPublic ||
    ["Probe", "Question", "Classifier", "Judge"].any item.isNode

/-! **Parsed specs.** A _parsed spec_ has model blocks (`Dsl.Model`), requirements on all of them, possibly the number of a variant, and a list of constraint blocks (`Dsl.Constraints`). -/
structure Spec where
  families : List Model
  requires : List Value := []
  proves : Option Nat := none
  blocks : List Constraints := []
  deriving DecidableEq, Repr

namespace Spec
variable (spec : Spec)

/-! **The model part of a spec.** The _model part_ of a spec keeps its model blocks and requirements. It names no variant and has no constraint blocks. -/
def modelAlone : Spec := { spec with proves := none, blocks := [] }

/-! **Files and variants in a spec.** Each model block is replaced by the variant that the spec names, if any. Files are substituted in model blocks (`Dsl.Model.filled`) and tokenizers. The result names no variant. -/
def filled (files : List (String × Value)) : Spec :=
  { spec with
    families := spec.families.map fun family =>
      (spec.proves.elim family family.variant).filled files, proves := none
    blocks := spec.blocks.map fun block =>
      { block with tokenizer := block.tokenizer.filled files } }

/-! **Steps.** -/
/-- The digests of these files. -/
def files : List String := ((spec.families.flatMap fun family => (spec.proves.elim family family.variant).value.files) ++ spec.blocks.flatMap (·.tokenizer.files)).eraseDups

/-! **Sizes and start token of a spec.** The number of tokens and the context of a spec are those of its first model block (`Dsl.Model.field`), or $0$. Its start token is $\max(n, 0)$ if its first constraint block has an integer $n$ there; otherwise it has none. -/
def vocab : Nat := spec.families.head?.elim 0 (·.vocab)
def context : Nat := spec.families.head?.elim 0 (·.context)
def start : Option Nat := spec.blocks.head?.bind fun block =>
  match block.start_token with | .int n => some n.toNat | _ => none

/-! **Items of given kinds.** -/
def ofKind (kinds : List String) : List (String × Value) :=
  (spec.blocks.flatMap (·.items)).filter fun (_, item) =>
    kinds.any item.isNode

/-! **Steps.** -/
/-- **An instance of a spec**: one architecture of one of its families. What the require lines ask of it isn't said here. -/
def Instance (model : Model) : Prop := ∃ family ∈ spec.families, ∃ σ, family.Fixes σ model

end Spec

end KL.Dsl
