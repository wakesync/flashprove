-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslElaborate.lean: from the syntax tree to typed values (spec/LANGUAGES.md). Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). Cf. Mathlib (Copyright (c) 2018 Johannes Hölzl; Apache-2.0) for a part. -/
import KL.DslCatalog
import KL.DslParser
namespace KL.Dsl

def need (yes : Bool) (why : String) : Except String Unit := if yes then .ok () else .error why

/-- Common names of what the prover doesn't take. -/
def lackingNames : List (String × String) := [("softcap", "soft-capped scores or logits"), ("logit_softcap", "soft-capped logits"),
  ("sinks", "attention sinks"), ("gate", "gated attention"), ("kv_lora_rank", "latent attention"), ("q_lora_rank", "latent attention"),
  ("MLA", "latent attention"), ("bidirectional", "bidirectional attention"), ("LayerNorm", "LayerNorm"), ("ALiBi", "linear biases on scores"),
  ("dt_min", "a least step of Mamba2"), ("xielu", "this activation"), ("relu", "this activation"), ("fp8", "this number format"),
  ("Logit", "bounds on logits"), ("Search", "a search of records"),
  ("near", "a value near another"), ("lookup", "a table near a curve"), ("bf16_long", "this word (write bf16 with softmax = rounded_scores)")]

def lacking (name otherwise : String) : String :=
  match lackingNames.lookup name with
  | some feature => s!"{name}: {feature} can't be proved"
  | none => otherwise

/-! ## Names and lists -/

/-- Names of values, names of sizes with their bounds and steps, and names that stand for themselves. A value that is made once stands under the empty name. -/
structure Scope where
  values : List (String × Expr) := []
  variables : List (String × Nat × Nat × Nat) := []
  words : List String

def shortList (items : List Expr) : Except String Expr := do
  need (items.length ≤ 256) "a list has over 256 items"
  return .list items

def repeated (n : Int) : Expr → Except String Expr
  | .list items => do
    need (1 ≤ n && n < 2 ^ 40) "a list is repeated by a number of at least 1, or a variable"
    need (n.toNat * items.length ≤ 256) "a list has over 256 items"
    return .list (if items.isEmpty then [] else (List.replicate n.toNat items).flatten)
  | _ => .error "only a list can be repeated"

mutual
/-- Puts in named values, works out lists and flattens choices. An argument without a name that can't be a flag gets the empty name, and the value that is copied the name =. -/
def Scope.expand (scope : Scope) : Expr → Except String Expr
  | .name x => match scope.values.lookup x with
    | some value => .ok value
    | none => if (scope.variables.lookup x).isSome || x ∈ scope.words then .ok (.name x) 
      else .error (lacking x s!"{x} is neither a word nor a name that stands above")
  | .group body => scope.expand body
  | .call name arguments => do
    let named := arguments matches (none, .name _) :: _
    match ← scope.expandArguments arguments with
    | (key, .call own inner) :: rest => return .call name ((if named ∧ own = name then some "=" else key, .call own inner) :: rest)
    | other => return .call name other
  | .secretOf arguments => .secretOf <$> scope.expandArguments arguments
  | .list items => scope.expandItems items >>= shortList
  | .times count body => do
    let body ← scope.expand body
    match count with
    | .number n => repeated n body
    | .name x => match scope.values.lookup x with
      | some (.int n) => repeated n body
      | some (.name v) => need (scope.variables.lookup v).isSome s!"{x} is no number" *> pure (.times (.name v) body)
      | some _ => .error s!"{x} is no number"
      | none => need (scope.variables.lookup x).isSome s!"{x} is no number" *> pure (.times (.name x) body)
  | .join parts => do
    let parts ← scope.expandAll parts
    shortList (← parts.mapM fun | .list items => .ok items | _ => .error "+ joins lists").flatten
  | .choice alternatives => do
    let alternatives ← scope.expandAll alternatives
    let flat := alternatives.flatMap fun | .choice inner => inner | other => [other]
    need (flat.length ≤ 256) "a choice has over 256 alternatives"
    return .choice flat
  | other => .ok other
def Scope.expandAll (scope : Scope) : List Expr → Except String (List Expr)
  | [] => .ok []
  | item :: items => do return (← scope.expand item) :: (← scope.expandAll items)
def Scope.expandItems (scope : Scope) : List Expr → Except String (List Expr)
  | [] => .ok []
  | item :: items => do
    let spliced := item matches .times ..
    let value ← scope.expand item
    let rest ← scope.expandItems items
    match spliced, value with
    | true, .list inner => return inner ++ rest
    | _, value => return value :: rest
def Scope.expandArguments (scope : Scope) : List (Option String × Expr) → Except String (List (Option String × Expr))
  | [] => .ok []
  | (key, value) :: rest => do
    let bare := match value with | .name x => (scope.values.lookup x).isNone | _ => false
    return (if bare then key else some (key.getD ""), ← scope.expand value) :: (← scope.expandArguments rest)
end

mutual
/-- The names that an expression uses. -/
def Expr.names : Expr → List String
  | .name x => [x]
  | .group body | .times (.number _) body => body.names
  | .times (.name x) body => x :: body.names
  | .call _ arguments | .secretOf arguments => namesOfArguments arguments
  | .list items | .join items | .choice items => namesOfList items
  | _ => []
def namesOfList : List Expr → List String
  | [] => []
  | item :: items => item.names ++ namesOfList items
def namesOfArguments : List (Option String × Expr) → List String
  | [] => []
  | (_, value) :: rest => value.names ++ namesOfArguments rest
end

/-! ## Types -/

def choiceOf : List Value → Except String Value
  | [] => .error "an empty choice"
  | [only] => .ok only
  | first :: others => do
    need (first ∉ others) "a choice has two equal alternatives"
    return .choice first (← choiceOf others)

/-- The default is -. -/
def Field.optional (f : Field) : Bool := f.default = some (.word "none") && .word "none" ∉ f.forms
/-- What stands for a field that is left out beside a file of constants. above: its digest, a slash and the path to the constructor, with a dot, or without a path in the model. -/
def leftOut (language : List Constructor) : Nat → String → Field → Option Value
  | 0, _, _ => none
  | room + 1, above, f =>
    let perhaps (path : String) (value : Value) : Value := if f.optional then .node "optional" [("mark", .atom (.file (path ++ "?"))), ("value", value)] else value
    if f.default.isSome ∧ ¬f.optional ∨ f.either then f.default else match f.forms, above.endsWith "/" with
    | [.node name], root => let path := above ++ if root then name else f.key
      ((Catalog.find language name).fields.mapM fun g => (leftOut language room (path ++ ".") g).map (g.key, ·)).map (perhaps path <| .node name ·) |>.or f.default
    | forms, root => if root ∨ .size ∈ forms ∨ .real ∈ forms ∨ f.key ∈ ["head_dim", "top_k", "state", "conv", "latent", "tile", "chunk", "block"] ∨ forms.any (fun form => form matches .node _ && !form.layered) then f.default else some (perhaps (above ++ f.key) (.atom (.file (above ++ f.key))))
/-- All fields in the catalog's order, with defaults. -/
def Constructor.arrange (c : Constructor) (given : List (String × Value)) (missing : Field → Option Value := (·.default)) : Except String (List (String × Value)) := do
  need (given.map (·.1)).Nodup s!"{c.name}: a field is given twice"
  c.fields.mapM fun f => match (given.lookup f.key).or (missing f) with
    | some value => .ok (f.key, value)
    | none => .error s!"{c.name}: {f.key} is missing"

def small (n : Nat) : Except String Unit := need (n < 2 ^ 40) s!"{n} isn't below 2^40"

def Form.takes (name : String) : Form → Bool
  | .word w => w == name
  | .among names => name ∈ names
  | .level => name = "any"
  | _ => false

def Form.holds (bare : Bool) (n : Int) : Form → Bool
  | .nat | .level => 0 ≤ n && n < 2 ^ 40
  | .pos => 1 ≤ n && n < 2 ^ 40
  | .number signed _ => signed || 0 ≤ n
  | .array item _ => bare && item.holds bare n
  | _ => false

def tapList : Form := .list .tap true true
def bounded (name : String) (low high step : Nat) : Except String Unit := do
  small high
  need (low ≤ high) s!"{name} has no value between its bounds"
  need (1 ≤ step && low % step = 0 && high % step = 0) s!"{name}: the bounds are multiples of the step"

/-- file("name", digest) or file(digest). The name has no force. -/
def filed (place : String) (forms : List Form) : Arguments → Except String Value
  | [(some "", .digest s)] => need (.file ∈ forms) s!"{place} takes no file" *> pure (.atom (.file s))
  | [(some "", .text name), (some "", .digest s)] => do
    let letter (c : Char) := c.isAlphanum || c = '_'
    need (name.toList.head?.any letter && name.all fun c => letter c || c = '.' || c = '-') "a file's name has letters, digits, dots and dashes"
    need (.file ∈ forms) s!"{place} takes no file" *> pure (.atom (.file s))
  | _ => .error "file takes a name, which may be left out, and a digest"

/-- What a reader of values knows: the constructors, and the sizes with their bounds. -/
structure Reader where
  language : List Constructor
  variables : List (String × Nat × Nat × Nat) := []
  /-- by_layer may stand here. -/
  layered : Bool := false
  /-- An array may be a file, or one integer for all entries. -/
  (filed bare : Bool := false)
  depth : Nat := 0
  /-- The digest of the file of constants, and the path to this place. -/
  constants : Option String := none
  path : String := ""
def Reader.find (r : Reader) (name : String) : Option Constructor := r.language.find? (·.name == name)
/-- The path of a constructor at this place. -/
def Reader.at (r : Reader) (name : String) : String := if r.path = "" then name else r.path
def Reader.missing (r : Reader) (name : String) (f : Field) : Option Value := match r.constants with
  | some digits => if name ∈ "range" :: formatNames then f.default else leftOut r.language 8 s!"{digits}/{r.at name}." f
  | none => f.default

mutual
/-- The value of an expanded expression at a place that takes these forms. -/
def typed (r : Reader) (place : String) (forms : List Form) (choices : Bool) : Expr → Except String Value
  | .int n =>
    if forms.any (·.holds r.bare n) then .ok (.int n)
    else if .real ∈ forms && 0 < n then .ok (.atom (.real (.of false n.toNat)))
    else .error s!"{place} doesn't take {n}"
  | .real d => need (.real ∈ forms && !d.negative && d.mantissa != 0) s!"{place} doesn't take {(Atom.real d).brief}" *> pure (.atom (.real d))
  | .text s => need (.text ∈ forms) s!"{place} takes no string" *> pure (.atom (.text s))
  | .digest s => need (.digest ∈ forms) s!"{place} takes no digest" *> pure (.atom (.digest s))
  | .name x => match r.variables.lookup x with
    | some (low, high, step) => need (.size ∈ forms && (1 ≤ low || .nat ∈ forms)) s!"{place} doesn't take a variable from {low} to {high}" *> pure (.size x low high step)
    | none =>
      if forms.any (·.takes x) then .ok (.word x)
      else if x = "final" && .tap ∈ forms then .ok (.word x)
      else if x = "final" && tapList ∈ forms then .ok (.list [.word x])
      else if .node x ∈ forms && ((r.find x).any (·.fields.isEmpty) || r.constants.isSome && x ∉ "range" :: formatNames) then .node x <$> (Catalog.find r.language x).arrange [] (r.missing x)
      else .error s!"{place} doesn't take {x}"
  | .secret => need (.secret ∈ forms) s!"{place} can't be private" *> pure .secret
  | .secretUpTo low high step => do
    need (.upTo ∈ forms && (1 ≤ low || .nat ∈ forms)) s!"{place} doesn't take private {low} <= {high}"
    bounded place low high step
    return .upTo low high step
  | .secretOf arguments => do
    need (.automaton ∈ forms) s!"{place} doesn't take private(..)"
    let value := Value.node "" (← Catalog.automaton.arrange (← typedArguments r Catalog.automaton [] arguments))
    return if value.field "id" = .word "none" then value else .automaton (value.field "id").number (value.field "states").number
  | .tap layer => do
    small layer
    if .tap ∈ forms then return .atom (.tap layer)
    else if tapList ∈ forms then return .list [.atom (.tap layer)]
    else .error s!"{place} takes no tap"
  | .call name arguments =>
    if name = "" then typedOnce r place forms choices arguments
    else if name = "file" then filed place (if r.filed && forms.any (· matches .array ..) then [.file] else forms) arguments
    else if name = "by_layer" then typedLayers r place forms arguments
    else match r.find name with
    | none => .error (lacking name s!"{name} isn't in the language of {place}")
    | some c => do
      need (.node name ∈ forms) s!"{place} doesn't take {name}"
      return .node name (← c.arrange (← typedArguments { r with depth := 0, layered := r.layered && name ∉ "range" :: formatNames } c (c.fields.filter (·.first)) arguments) (r.missing name))
  | .list items => match forms.findSome? fun
      | .list (.nodes names) nonempty distinct => some (names.map .node, nonempty, distinct) | .list item nonempty distinct => some ([item], nonempty, distinct)
      | .array item axes => some ([item, .array item axes], false, false) | .entries => some (.word "none" :: (forms.erase .entries).erase .file, false, false) | _ => none with
    | none => .error s!"{place} takes no list"
    | some (item, nonempty, distinct) => do
      let depth := if .entries ∈ forms then 0 else r.depth + 1
      need (depth ≤ 8) s!"{place}: an array is at most 8 deep"
      let values ← typedList { r with layered := false, filed := false, depth } place item items
      need (!nonempty || !values.isEmpty) s!"{place} is empty"
      need (!distinct || values.Nodup) s!"{place} has an item twice"
      return .list values
  | .choice alternatives => do
    need choices s!"{place} is public and takes no choice"
    choiceOf (← typedChoices r place forms alternatives)
  | _ => .error s!"{place} takes no repetition by a variable"
def typedList (r : Reader) (place : String) (forms : List Form) : List Expr → Except String (List Value)
  | [] => .ok []
  | item :: items => do return (← typed r place forms false item) :: (← typedList r place forms items)
def typedChoices (r : Reader) (place : String) (forms : List Form) : List Expr → Except String (List Value)
  | [] => .ok []
  | item :: items => do return (← typed r place forms true item) :: (← typedChoices r place forms items)
def typedOnce (r : Reader) (place : String) (forms : List Form) (choices : Bool) : List (Option String × Expr) → Except String Value
  | [(some name, body)] => do
    need choices s!"{place} is public and can't be the variable {name}"
    let value ← typed { r with layered := false, constants := none } place forms true body
    need (!(value matches .upTo .. | .size .. | .once ..) && value.parts.any (· matches .secret | .choice .. | .upTo ..)) s!"{name}: a variable has bounds, or a value with a choice or private in it"
    return .once name value
  | _ => .error "a variable has one value"
def typedLayers (r : Reader) (place : String) (forms : List Form) : List (Option String × Expr) → Except String Value
  | [(some "", entries)] => do
    let own := forms.filter (·.layered)
    need (r.layered && own ≠ [] && .size ∉ forms) s!"{place} doesn't take by_layer"
    need (entries matches .list _ | .call "file" _) "by_layer takes a list or a file"
    return .byLayer (← typed r place (.entries :: (if own.any (·.numeric) then [.file] else []) ++ own) false entries)
  | _ => .error "by_layer takes a list or a file"
/-- leading: the fields that may still be given without their names. -/
def typedArguments (r : Reader) (c : Constructor) (leading : List Field) : List (Option String × Expr) → Except String (List (String × Value))
  | [] => .ok []
  | (some "=", .call _ copied) :: rest => do
    let own ← typedArguments r c [] rest
    return (← typedArguments r c leading copied).filter (·.1 ∉ own.map (·.1)) ++ own
  | (key, value) :: rest => do
    let flag := match key, value with
      | none, .name x => c.fields.find? fun (f : Field) => f.flag && f.key == x
      | _, _ => none
    let key := key.getD ""
    let others ← typedArguments r c (if key = "" ∧ flag.isNone then leading.tail else []) rest
    match flag with
    | some f => return (f.key, .word "true") :: others
    | none =>
      let found := if key = "" then leading.head? else c.fields.find? fun (f : Field) => !f.flag && f.key == key
      match found with
      | none => .error (if key = "" then s!"{c.name}: an argument lacks its name" else lacking key s!"{c.name} has no field {key} in this language")
      | some f => return (f.key, ← typed { r with path := r.at c.name ++ "." ++ f.key } s!"{c.name}.{f.key}" f.forms f.free value) :: others
end

/-! ## Layers -/

section
variable (r : Reader)
def slotOf (e : Expr) : Except String Value := do
  let value ← typed r "a layer" Catalog.blocks true e
  need (value.alternatives.all (· matches .node ..)) "a variable doesn't stand for a block"
  return value
def slotsOf : Expr → Except String Value
  | .list items => do
    need (!items.isEmpty) "a layer is empty"
    return .list (← items.mapM (slotOf r))
  | other => do return .list [← slotOf r other]
def layerOf : Expr → Except String Value
  | .choice alternatives =>
    if alternatives.all (· matches .list _) then alternatives.mapM (slotsOf r) >>= choiceOf else slotsOf r (.choice alternatives)
  | other => slotsOf r other
def stackOf : Expr → Except String Value
  | .list (item :: items) => .list <$> (item :: items).mapM (layerOf r)
  | .times (.name v) (.list [item]) => match r.variables.lookup v with
    | some (low + 1, high, step) => .times v (low + 1) high step <$> layerOf r item
    | _ => .error s!"{v} is no variable from 1 on"
  | _ => .error "layers is a list of layers, v * [layer], or a choice of these"
def stacks : Expr → Except String Value
  | .choice alternatives => alternatives.mapM (stackOf r) >>= choiceOf
  | other => stackOf r other
end

/-! ## Models -/

def Scope.fresh (scope : Scope) (name : String) : Except String Unit := do
  need (name ∉ scope.words) s!"{name} is a word of the language"
  need ((scope.values.lookup name).isNone && (scope.variables.lookup name).isNone) s!"{name} is bound twice"

mutual
/-- What is left of a budget after one for each value within; it stops at 0. -/
def Expr.spend : Expr → Nat → Nat
  | .call _ arguments, left | .secretOf arguments, left => spendArguments arguments (left - 1)
  | .list items, left | .choice items, left => spendList items (left - 1)
  | .times _ body, left => body.spend left
  | _, left => left - 1
def spendList : List Expr → Nat → Nat
  | [], left => left
  | item :: items, left => if left = 0 then 0 else spendList items (item.spend left)
def spendArguments : List (Option String × Expr) → Nat → Nat
  | [], left => left
  | (_, value) :: rest, left => if left = 0 then 0 else spendArguments rest (value.spend left)
end

def Scope.bind (scope : Scope) (name : String) (value : Expr) (wrap : Expr → Expr := id) : Except String Scope := do
  scope.fresh name
  let value ← scope.expand value
  need (value.spend (2 ^ 18 + 1) ≠ 0) s!"{name} is too large when it is written out"
  return { scope with values := (name, wrap value) :: scope.values }
def Scope.read (scope : Scope) : Entry → Except String Scope
  | .bounded low name high step => do
    scope.fresh name
    bounded name low high step
    return { scope with variables := (name, low, high, step) :: scope.variables }
  | .once name value => scope.bind name (value.getD .secret) fun body => .call "" [(some name, body)]
  | .binding name value => scope.bind name value
  | .require _ => .ok scope
  | .flag _ => .error "flag stands in constraints"

def Model.map (model : Model) (f : Value → Value) : Model := let each := List.map fun x : String × Value => (x.1, f x.2)
  { model with fields := each model.fields, requires := model.requires.map f, variants := model.variants.map each }
/-- Variables get the names v1, v2, .. by their first use. -/
def Model.numbered (model : Model) : Model :=
  let names := model.variables.map (·.1)
  let name (v : String) : String := s!"v{names.idxOf v + 1}"
  model.map <| Value.rewrite fun
    | .size v low high step => .size (name v) low high step
    | .times v low high step body => .times (name v) low high step body
    | .once v body => .once (name v) body
    | other => other

/-- In the order of the catalog, and by length. -/
def requiresOf (entries : List Entry) : Except String (List Value) := do
  let rank (x : Value) := 2 ^ 64 * Catalog.requires.findIdx (x.isNode ·.name) + 2 ^ 20 * (x.field "head_weight").number + (x.field "causal_weight").number + (x.field "length").number
  let lines ← entries.filterMapM fun
    | .require value => do
      typed { language := Catalog.requires } "require" (Catalog.requires.map (.node ·.name)) false
        (← Scope.expand { words := Catalog.words Catalog.requires } value)
    | _ => pure none
  need (lines.map rank).Nodup "a require line stands twice"
  return lines.foldr (fun x l => l.takeWhile (rank · < rank x) ++ x :: l.dropWhile (rank · < rank x)) []

def schemeOf (entries : List Entry) : Except String Scheme :=
  match (entries.findSome? fun | .binding "numerics" value => some value | _ => none : Option Expr) with
  | none | some (.name "real") => .error "numerics = real only describes a model (fp lower writes a spec from a source)"
  | some (.name word) => ([Scheme.transformer, .hybrid, .general, .bf16].find? (·.word = word)).elim
      (.error (lacking word s!"numerics is int_transformer, int_hybrid, int_general or bf16, not {word}")) .ok
  | _ => .error "numerics is a word"

def elaborateModel (entries : List Entry) (variants : List (String × List Entry)) (family : Bool := false) : Except String Model := do
  let scheme ← schemeOf entries
  let language := Catalog.of scheme
  let scope ← entries.foldlM Scope.read { words := Catalog.words language }
  let used := (entries ++ variants.flatMap (·.2)).flatMap fun | .binding _ value | .once _ (some value) => value.names | _ => []
  let values := scope.variables.map (fun (name, _) => (name, Expr.name name)) ++ scope.values
  let c := Catalog.model scheme (family || entries.any (· matches .bounded .. | .once ..))
  for (name, _) in values do
    need (name ∈ used || name = "numerics" || c.fields.any (·.key == name)) (lacking name s!"{name} is no field of a model in {scheme.word}, and isn't used")
  need (entries.all fun | .binding "constants" (.name x) => x = "none" | _ => true) "constants = file(..) is written in place"
  let constants ← (values.lookup "constants").mapM (typed { language } "constants" [.word "none", .file] false)
  let r : Reader := { language, variables := scope.variables, filed := scheme.whole, bare := true, constants := constants.bind (·.keys.head?) }
  let given ← c.fields.filterMapM fun f => (values.lookup f.key).mapM fun e => do
    let r := { r with layered := scheme.whole && f.key = "layers" }
    return (f.key, ← (if f.key = "layers" then stacks r e else typed r f.key f.forms f.free e))
  let (moved, own) := c.fields.partition fun f => f.varies && variants ≠ []
  need (variants.length ≠ 1 && (variants.map (·.1)).Nodup) "variants are two or more, with different names"
  need (variants = [] || 2 ≤ moved.length) s!"{scheme.word} has no variants"
  need (moved.all fun f => (given.lookup f.key).isNone) "what variants set, the model leaves out"
  let part : Constructor := { name := "variant", fields := moved }
  let variants ← variants.mapM fun (_, lines) => do
    part.arrange (← typedArguments r part [] (← scope.expandArguments (lines.filterMap fun | .binding key value => some (some key, value) | _ => none)))
  let model : Model := { scheme, fields := ← Constructor.arrange { c with fields := own } given fun f => r.constants.elim f.default (leftOut language 8 s!"{·}/" f), requires := ← requiresOf entries, variants }
  let parts := model.value.parts
  let counts := parts.filterMap fun | .times v .. => some v | _ => none
  need counts.Nodup "a variable that counts layers has one use"
  for part in parts do
    if let .size v .. := part then need (v ∉ counts) s!"{v} counts layers and has another use"
  for entry in entries do
    match entry with | .bounded _ v .. | .once v _ => need (v ∈ model.value.variables) s!"{v} isn't used" | _ => pure ()
  need variants.Nodup "two variants are equal"
  let readers := (parts.flatMap fun
    | .node name fields => fields.flatMap fun x => x.2.alternatives.filterMap fun | .once v _ => some (v, name, x.1) | _ => none
    | _ => []).eraseDups
  need (readers.map (·.1)).Nodup "a variable without bounds is read by fields of one constructor and name"
  return model.numbered

/-! ## Constraints and protocols -/

mutual
def ruleOf (bits : List String) : Formula → Except String Rule
  | .bit name => need (name ∈ bits) s!"flag: {name} is no bit that stands before" *> pure (.bit name)
  | .not body => .not <$> ruleOf bits body
  | .group body => ruleOf bits body
  | .and parts => do match ← rulesOf bits parts with | first :: others => return others.foldl .and first | [] => .error "an empty formula"
  | .or parts => do match ← rulesOf bits parts with | first :: others => return others.foldl .or first | [] => .error "an empty formula"
def rulesOf (bits : List String) : List Formula → Except String (List Rule)
  | [] => .ok []
  | part :: parts => do return (← ruleOf bits part) :: (← rulesOf bits parts)
end

def onlyOne {α : Type} (name : String) : List α → Except String (Option α)
  | [] => .ok none
  | [value] => .ok (some value)
  | _ => .error s!"{name} is given twice"

/-- Written words that the short forms would overrule. -/
def overruled : Expr → Bool
  | .call "Probe" given => let at' (key : String) := given.lookup (some key)
    (at' "pool" matches some (.call ..) && (at' "window" ≠ none || at' "min_hits" ≠ none)) || (at' "pool" = some (.name "mean") && at' "compare" = some (.name "sum_at_least"))
  | _ => false
/-- The pool's own fields go to the probe, and a mean is compared as a mean. -/
def pooled : Value → Except String Value
  | .node "Probe" fields => do
    let own := Value.node "" fields
    let (pool, inner) : Value × List (String × Value) := match own.field "pool" with | .node name inner => (Value.word name, inner.filter (·.2 ≠ .int 1)) | other => (other, [])
    need (inner.all fun x => own.field x.1 = .int 1) "Probe: window or min_hits is set twice"
    let mean := if pool = .word "mean" ∧ own.field "compare" = .word "sum_at_least" then [("compare", Value.word "mean_at_least")] else []
    return .node "Probe" (fields.map fun x => (x.1, ((("pool", pool) :: inner ++ mean).lookup x.1).getD x.2))
  | other => .ok other

/-- A private expression without id takes the least number that is free. -/
def withIds (used : List Nat) : List (String × Value) → List (String × Value)
  | (name, .node "Regex" ((key, .node _ own) :: fields)) :: bits =>
    let id := ((List.range (used.length + 1)).find? (· ∉ used)).getD 0
    (name, .node "Regex" ((key, .automaton id ((Value.node "" own).field "states").number) :: fields)) :: withIds (id :: used) bits
  | bit :: bits => bit :: withIds used bits
  | [] => []

def bitNames (items : List (String × Value)) : List String := (items.filter fun x => !x.2.isNode "Scored").map (·.1)

def elaborateConstraints (entries : List Entry) : Except String Constraints := do
  let words := Catalog.words Catalog.constraints
  let r : Reader := { language := Catalog.constraints }
  let mut items : List (String × Value) := []
  let mut flags : List Rule := []
  for entry in entries do
    match entry with
    | .flag formula => flags := flags ++ [← ruleOf (bitNames items) formula]
    | .binding name value =>
      if name ∉ ["start_token", "tokenizer", "reveal"] then
        need (name.front.isLower && name ∉ words) s!"{name} can't name an item"
        need (items.lookup name).isNone s!"{name} is bound twice"
        let value ← Scope.expand { words } value
        need (!overruled value) s!"{name}: window and min_hits stand in any_token(..) or beside it, and a mean isn't compared as a sum"
        items := items ++ [(name, ← typed r name Catalog.items false value >>= pooled)]
    | _ => throw "constraints have no variables"
  let flag ← onlyOne "flag" flags
  let field (key : String) := onlyOne key (entries.filterMap fun | .binding name value => if name = key then some value else none | _ => none)
  let tokenizer ← match ← field "tokenizer" with
    | some value => typed r "tokenizer" [.word "none", .file] false (← Scope.expand { words } value)
    | none => pure (.word "none")
  let start ← (← field "start_token").mapM fun value => do typed r "start_token" [.nat, .word "any"] false (← Scope.expand { words } value)
  let names := items.map (·.1) ++ if flag.isSome then ["flag"] else []
  let some shown ← field "reveal" | throw "reveal is missing"
  let .list shown ← typed r "reveal" [.list (.among names) false true] false (← Scope.expand { words := names } shown) | throw "reveal is a list"
  let used := items.filterMap fun x => match x.2.field "pattern" with | .automaton id _ => some id | _ => none
  return { start_token := start.getD (.word "any"), tokenizer, items := withIds used items, flag, reveal := shown.map (·.brief) }

/-- The fields of a protocol text, in the catalog's order. -/
def elaborateProtocol : Source → Except String (List (String × Value))
  | [.protocol _ entries] => do
    let arguments ← entries.mapM fun
      | .binding name value => do return (some name, ← Scope.expand { words := Catalog.words Catalog.parameters } value)
      | _ => .error "a protocol has fields only"
    Catalog.protocol.arrange (← typedArguments { language := Catalog.parameters } Catalog.protocol [] arguments)
  | _ => .error "one protocol block is due"

/-! ## Files -/

def Model.outer (model : Model) : Option Scheme × List Value :=
  (if model.scheme.whole then none else some model.scheme, ["vocab", "used_tokens", "context"].map model.field)

/-- The model's name, the names of its variants, and the spec without constraints. -/
def elaborateModels (blocks : List Block) : Except String (String × List String × Spec) := do
  match blocks.getLast?, blocks.dropLast with
  | some (.model name entries variants), [] => return (name, variants.map (·.1), { families := [← elaborateModel entries variants] })
  | some (.union name members lines), others =>
    let others ← others.mapM fun | .model name entries [] => .ok (name, entries) | _ => .error "a family is no union, and has no variants"
    need (name :: others.map (·.1)).Nodup "two models have one name"
    need (members.Nodup && 2 ≤ members.length && others.all (·.1 ∈ members)) "each family is named once in the union"
    let families ← members.mapM fun member => match others.lookup member with
      | some entries => (elaborateModel entries [] true).mapError (s!"{member}: " ++ ·)
      | none => .error s!"{member} is no model"
    need (families.all fun family => families.head?.map (·.outer) == some family.outer)
      "families have the same vocab, used_tokens and context, and only those in integers differ in numerics"
    return (name, [], { families, requires := ← requiresOf lines })
  | _, _ => .error "a spec has one model, or families and their union"

/-- **Elaboration** of one block of constraints. The names in its head have no force. -/
def elaborateBlock : Source → Except String Constraints
  | [.constraints _ _ entries] => elaborateConstraints entries
  | _ => .error "one block is due: constraints NAME { .. }"
/-- **Elaboration** of a spec: its models, the line prove and the block of constraints. -/
def elaborate (source : Source) : Except String Spec := do
  let (models, others) := source.partition (·.isModel)
  let (lines, blocks) := others.partition (· matches .prove ..)
  let (name, variants, spec) ← elaborateModels models
  let proves ← (← onlyOne "prove" lines).mapM fun line => (variants.findIdx? (line = .prove name ·)).elim (.error "prove names the model and one of its variants") pure
  need (blocks.all fun | .constraints _ (some served) _ => served = name | _ => true) "the constraints are for another model"
  let blocks ← blocks.mapM (elaborateBlock [·])
  need (blocks.length ≤ 1) "a spec has one block of constraints"
  need ((spec.families.flatMap (·.value.files) ++ blocks.flatMap fun block => block.tokenizer.files ++ (Value.node "" block.items).files).eraseDups.length ≤ 56) "a spec names at most 56 files"
  return { spec with proves, blocks }

end KL.Dsl
