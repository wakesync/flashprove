-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslCanonical.lean: the canonical form as a syntax tree (spec/LANGUAGES.md). -/
import KL.DslElaborate
namespace KL.Dsl

def Atom.toExpr : Atom → Expr
  | .int n => .int n
  | .real d => .real d
  | .digest digits => .digest digits
  | .file digits => .call "file" [(none, .digest digits)]
  | .text string => .text string
  | .word name => .name name
  | .tap layer => .tap layer

/-- It was left to the file of constants, as its expression shows for a constructor. -/
def Field.left (f : Field) (value : Value) (e : Expr) : Bool := match value, e with
  | .atom (.file key), _ => pathed key
  | .node name (_ :: _), e => name = "optional" || (f.default.isNone && !f.either && f.forms.length = 1 && e matches .name _)
  | _, _ => false
/-- Leaves out the fields that equal their default or are left to the file, and writes a flag as its name. Formats have no names of fields. -/
def Constructor.written (c : Constructor) (fields : List (String × Value)) (exprs : List Expr) : List (Option String × Expr) :=
  (fields.zip exprs).filterMap fun ((key, value), e) => match c.fields.find? (·.key == key) with
    | some f => if f.default = some value ∨ f.left value e then none else if f.flag then some (none, .name key) else some (if c.name ∈ "range" :: formatNames then none else some key, e)
    | none => some (some key, e)

section
variable (language : List Constructor)
mutual
def Value.toExpr : Value → Expr
  | .atom a => a.toExpr
  | .node name fields => match (Catalog.find language name).written fields (fieldsToExpr fields) with | [] => .name name | given => .call name given
  | .list items => .list (itemsToExpr items)
  | .byLayer entries => .call "by_layer" [(none, entries.toExpr)]
  | .size v .. | .once v _ => .name v
  | .upTo low high step => .secretUpTo low high step
  | .secret => .secret
  | .automaton id states => .secretOf [(some "id", .int id), (some "states", .int states)]
  | .choice first second => match second.toExpr with
    | .choice others => .choice (first.toExpr :: others)
    | other => .choice [first.toExpr, other]
  | .times v _ _ _ layer => .times (.name v) (.list [layer.toExpr])
def itemsToExpr : List Value → List Expr
  | [] => []
  | item :: items => item.toExpr :: itemsToExpr items
def fieldsToExpr : List (String × Value) → List Expr
  | [] => []
  | (_, value) :: fields => value.toExpr :: fieldsToExpr fields
end

def Constructor.lines (c : Constructor) (fields : List (String × Value)) : List Entry :=
  (c.written fields (fieldsToExpr language fields)).map fun (key, e) => .binding (key.getD "") e
end

mutual
/-- The layers with a name for each block. -/
def Value.named (name : Value → String) : Value → Value
  | .list items => .list (namedItems name items)
  | .choice first second => .choice (first.named name) (second.named name)
  | .times v low high step layer => .times v low high step (layer.named name)
  | block => .word (name block)
def namedItems (name : Value → String) : List Value → List Value
  | [] => []
  | item :: items => item.named name :: namedItems name items
end

def requireLines (lines : List Value) : List Entry := lines.map (.require <| ·.toExpr Catalog.requires)

/-- Variables, fields, each block once, layers, require lines and variants. -/
def Model.toBlock (model : Model) (name : String) (family : Bool := false) : Block :=
  let language := Catalog.of model.scheme; let variables := model.variables; let kinds := model.kinds
  let c := Catalog.model model.scheme (family || variables ≠ [])
  .model name ((variables.map fun
      | (v, .size _ low high step) => .bounded low v high step
      | (v, .once _ body) => .once v (if body = .secret then none else body.toExpr language)
      | (v, _) => .once v none) ++
    [.binding "numerics" (.name model.scheme.word)] ++ c.lines language (model.fields.filter (·.1 ≠ "layers")) ++
    kinds.mapIdx (fun i block => .binding s!"b{i + 1}" (block.toExpr language)) ++
    .binding "layers" ((model.layers.named fun block => s!"b{kinds.idxOf block + 1}").toExpr language) :: requireLines model.requires)
    (model.variants.mapIdx fun i fields => (s!"V{i + 1}", c.lines language fields))

def Rule.toFormula : Rule → Formula
  | .bit name => .bit name
  | .not body => .group (.not body.toFormula)
  | .and first second => .group (.and [first.toFormula, second.toFormula])
  | .or first second => .group (.or [first.toFormula, second.toFormula])

def Constraints.toBlock (block : Constraints) : Block := .constraints "C" none <|
  (if block.start_token = .word "any" then [] else [.binding "start_token" (block.start_token.toExpr [])]) ++
  (if block.tokenizer = .word "none" then [] else [.binding "tokenizer" (block.tokenizer.toExpr [])]) ++
    block.items.map (fun (name, value) => .binding name (value.toExpr Catalog.constraints)) ++ block.flag.toList.map (.flag ·.toFormula) ++
    [.binding "reveal" (.list (block.reveal.map .name))]

/-- **The canonical tree** of a spec. -/
def Spec.toSource (spec : Spec) : Source :=
  (match spec.families with
    | [model] => [model.toBlock "M"]
    | families => families.mapIdx (fun i family => family.toBlock s!"M{i + 1}" true) ++ [.union "M" (families.mapIdx fun i _ => s!"M{i + 1}") (requireLines spec.requires)]) ++
  spec.proves.toList.map (fun k => .prove "M" s!"V{k + 1}") ++ spec.blocks.map (·.toBlock)

def protocolSource (fields : List (String × Value)) : Source := [.protocol "P" (Catalog.protocol.lines Catalog.parameters fields)]

end KL.Dsl
