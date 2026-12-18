-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Language/Grammar.lean: grammars as data, and the normal form of a term: all fields, in the order of the grammar, with the short forms
written out.
-/
import Language.Codec
import Language.RegexText

set_option autoImplicit false

namespace StatementLanguage

/-- What a field contains. A category is a named set of nodes. -/
inductive FieldKind
  | number | integer | decimal | text | flag | range
  | category (name : String) | optional (kind : FieldKind) | list (item : FieldKind) | pair (first second : FieldKind)
  deriving DecidableEq, Repr, Inhabited

structure Field where
  key : String
  kind : FieldKind
  default : Option Term := none
  deriving DecidableEq, Repr, Inhabited

structure Node where
  name : String
  fields : List Field := []
  deriving DecidableEq, Repr, Inhabited

structure Category where
  name : String
  nodes : List Node
  /-- Whether decimals are values of the category. -/
  decimals : Bool := false
  /-- Whether integers are values of the category. -/
  integers : Bool := false
  /-- A node and one of its keys: a value of this field alone stands for the node with the other fields at their defaults. -/
  short : Option (String × String) := none
  deriving DecidableEq, Repr, Inhabited

abbrev Grammar : Type := List Category

def Node.field (node : Node) (key : String) : Option Field := node.fields.find? (·.key == key)
def Category.node (category : Category) (name : String) : Option Node := category.nodes.find? (·.name == name)

/-- The node with the given fields, and the others at their defaults. -/
def Node.complete (node : Node) (given : List (String × Term)) : Except String Term :=
  if (given.map (·.1)).Nodup then
    .node node.name <$> node.fields.mapM fun field =>
      match given.lookup field.key, field.default with
      | some value, _ | none, some value => pure (field.key, value)
      | none, none => throw (node.name ++ ": the field " ++ field.key ++ " is missing")
  else throw (node.name ++ ": a field is given twice")

/-- The node with a hole for each field that has no default. -/
def Node.skeleton (node : Node) : Term := .node node.name (node.fields.map fun field => (field.key, field.default.getD .any))

/-- What surrounds a short form: a list of one item, or a node. -/
inductive Context | single | field (node : Node) (key : String)
  deriving DecidableEq, Repr

def Context.apply (context : Context) (value : Term) : Except String Term :=
  match context with
  | .single => pure (.list [value])
  | .field node key => node.complete [(key, value)]

def Context.applyAll : List Context → Term → Except String Term
  | [], value => pure value
  | context :: contexts, value => do context.apply (← applyAll contexts value)

def FieldKind.present : FieldKind → FieldKind
  | .optional kind => kind
  | kind => kind

def FieldKind.describe : FieldKind → String
  | .number => "number" | .integer => "integer" | .decimal => "decimal" | .text => "text" | .flag => "flag" | .range => "range"
  | .category name => name
  | .optional kind => "optional " ++ kind.describe
  | .list item => "list of " ++ item.describe
  | .pair first second => "pair of " ++ first.describe ++ " and " ++ second.describe

def Decimal.wholePart (value : Decimal) : Nat := value.mantissa * 10 ^ value.exponent.toNat

namespace Grammar
variable (grammar : Grammar)

def category (name : String) : Option Category := grammar.find? (·.name == name)

def hasDecimals : FieldKind → Bool
  | .decimal => true
  | .category name => (grammar.category name).any (·.decimals)
  | _ => false

def hasIntegers : FieldKind → Bool
  | .integer => true
  | .category name => (grammar.category name).any (·.integers)
  | _ => false

/-- The first kind, from the given one inwards through lists and short forms, at which the test gives a result. -/
def inwards {α : Type} (test : FieldKind → Option α) : (steps : Nat) → FieldKind → Option (α × List Context)
  | 0, _ => none
  | steps + 1, kind =>
    match test kind, kind with
    | some result, _ => some (result, [])
    | none, .optional inner => inwards test steps inner
    | none, .list item => (inwards test steps item).map fun (result, contexts) => (result, .single :: contexts)
    | none, .category name => do
      let category ← grammar.category name
      let (name, key) ← category.short
      let node ← category.node name
      let (result, contexts) ← inwards test steps (← node.field key).kind
      pure (result, .field node key :: contexts)
    | none, _ => none

/-- How a node of the text is read: as a flag, as a node of the grammar, as a list of named entries, or as a name. -/
inductive Reading | itself | node (rule : Node) | entries (rule : Node) (value : Field) | name
  deriving DecidableEq, Repr

def reading (name : String) (isWord : Bool) : FieldKind → Option Reading
  | .flag => if (name = "true" ∨ name = "false") ∧ isWord then some .itself else none
  | .category category => do
    let category ← grammar.category category
    if name = "" then match category.nodes with | [rule] => some (.node rule) | _ => none
    else match category.node name with
      | some rule => some (.node rule)
      | none => if category.name = "policy" ∧ isWord then some .name else none
  | .list (.category category) => do
    if name = "" then
      match (← grammar.category category).nodes with
      | [rule@⟨_, [⟨"name", .text, none⟩, value]⟩] => some (.entries rule value)
      | _ => none
    else none
  | _ => none

/-- Whether a text is read as a regular expression or as itself. -/
def textReading : FieldKind → Option Bool
  | .text => some false
  | .category "regex" => some true
  | _ => none

def expected {α : Type} (kind : FieldKind) (found : String) : Except String α := throw (kind.present.describe ++ " expected, found " ++ found)

mutual
/-- **The normal form** of a term at a kind. -/
def normalize (kind : FieldKind) : Term → Except String Term
  | .number n =>
    if kind.present = .number ∨ grammar.hasIntegers kind.present then pure (.number n)
    else if grammar.hasDecimals kind.present then pure (.decimal (.of false n)) else expected kind "a number"
  | .decimal value =>
    if grammar.hasDecimals kind.present then pure (.decimal value)
    else if (kind.present = .number ∨ grammar.hasIntegers kind.present) ∧ 0 ≤ value.exponent ∧ value.negative = false then
      pure (.number value.wholePart)
    else if grammar.hasIntegers kind.present ∧ 0 ≤ value.exponent then pure (.decimal value) else expected kind "a decimal"
  | .text value =>
    match grammar.inwards textReading 4 kind.present with
    | some (false, contexts) => Context.applyAll contexts (.text value)
    | some (true, contexts) =>
      match Regex.parse value with
      | some expression => Context.applyAll contexts expression.toTerm
      | none => throw ("not a regular expression: " ++ value)
    | none => expected kind "a text"
  | .list items =>
    match kind.present with
    | .list item => .list <$> normalizeList item item items
    | .pair first second => if items.length = 2 then .list <$> normalizeList first second items else expected kind "another list"
    | _ => expected kind "a list"
  | .node name fields =>
    if name = "none" ∧ fields = [] ∧ kind matches .optional _ then pure (.node "none" []) else
    match grammar.inwards (grammar.reading name fields.isEmpty) 4 kind.present with
    | some (.itself, contexts) => Context.applyAll contexts (.node name [])
    | some (.node rule, contexts) => do Context.applyAll contexts (← rule.complete (← normalizeFields rule fields))
    | some (.entries rule value, contexts) => do Context.applyAll contexts (.list (← normalizeEntries rule.name value fields))
    | some (.name, contexts) => Context.applyAll contexts (bitNode (.text name))
    | none => expected kind (if name = "" then "a record" else name)
  | .any => pure .any
  | .between low high =>
    if kind.present = .number ∨ grammar.hasIntegers kind.present ∨ kind.present = .range then pure (.between low high) else expected kind "a range"
  | .variable factor name =>
    if kind.present = .number ∨ grammar.hasIntegers kind.present then pure (.variable factor name) else expected kind "a variable"
  | .oneOf alternatives =>
    if 2 ≤ alternatives.length then .oneOf <$> normalizeList kind kind alternatives else throw "a menu has at least two entries"
  | .each item =>
    match kind.present with
    | .list inner => .each <$> normalize inner item
    | _ => expected kind "each"
  | .last slots =>
    match kind.present with
    | .list inner => .last <$> normalizeList inner inner slots
    | _ => expected kind "last"
termination_by structural term => term
/-- The first item has the first kind, the others have the second. -/
def normalizeList (first others : FieldKind) : List Term → Except String (List Term)
  | [] => pure []
  | item :: items => do pure ((← normalize first item) :: (← normalizeList others others items))
termination_by structural items => items
def normalizeFields (rule : Node) : List (String × Term) → Except String (List (String × Term))
  | [] => pure []
  | (key, value) :: fields =>
    match rule.field key with
    | some field => do
      pure ((key, ← (normalize field.kind value).mapError fun message => rule.name ++ "." ++ key ++ ": " ++ message) ::
        (← normalizeFields rule fields))
    | none => throw (rule.name ++ " has no field " ++ key)
termination_by structural fields => fields
def normalizeEntries (name : String) (field : Field) : List (String × Term) → Except String (List Term)
  | [] => pure []
  | (key, value) :: fields => do
    pure (.node name [("name", .text key), (field.key, ← (normalize field.kind value).mapError fun message => key ++ ": " ++ message)] ::
      (← normalizeEntries name field fields))
termination_by structural fields => fields
end

/-- The term is in normal form. -/
def Normal (kind : FieldKind) (term : Term) : Prop := grammar.normalize kind term = .ok term

instance (kind : FieldKind) (term : Term) : Decidable (grammar.Normal kind term) :=
  match h : grammar.normalize kind term with
  | .ok result => decidable_of_iff (result = term) (by simp [Normal, h])
  | .error _ => isFalse (by simp [Normal, h])

def FieldsNormal : List Field → List (String × Term) → Prop
  | [], [] => True
  | field :: rules, (key, value) :: fields => key = field.key ∧ grammar.Normal field.kind value ∧ FieldsNormal rules fields
  | _, _ => False

variable {grammar}

theorem normal_number (n : Nat) : grammar.Normal .number (.number n) := by simp [Normal, normalize, FieldKind.present, pure, Except.pure]
theorem normal_decimal {kind : FieldKind} (h : grammar.hasDecimals kind.present = true) (value : Decimal) :
    grammar.Normal kind (.decimal value) := by simp [Normal, normalize, h, pure, Except.pure]
theorem normal_text (value : String) : grammar.Normal .text (.text value) := by
  simp [Normal, normalize, FieldKind.present, inwards, textReading, Context.applyAll, pure, Except.pure]
theorem normal_flag (value : Bool) : grammar.Normal .flag (.flag value) := by
  cases value <;> simp [Normal, normalize, FieldKind.present, inwards, reading, Context.applyAll, pure, Except.pure]
theorem normal_range (low high : Nat) : grammar.Normal .range (.between low high) := by
  simp [Normal, normalize, FieldKind.present, pure, Except.pure]
theorem normal_integer_in {kind : FieldKind} (integers : grammar.hasIntegers kind.present = true) (value : Int) :
    grammar.Normal kind (.integer value) := by
  cases value with
  | ofNat n => simp [Normal, Term.integer, normalize, integers, pure, Except.pure]
  | negSucc n =>
    have := Decimal.of_whole true (n + 1) (by omega)
    simp [Normal, Term.integer, normalize, integers, pure, Except.pure, this]
theorem normal_integer (value : Int) : grammar.Normal .integer (.integer value) := normal_integer_in rfl value

theorem normalizeList_eq {kind : FieldKind} {items : List Term} (h : ∀ item ∈ items, grammar.Normal kind item) :
    grammar.normalizeList kind kind items = .ok items := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    have first : grammar.normalize kind item = .ok item := h item (by simp)
    simp [normalizeList, first, ih fun x hx => h x (by simp [hx]), bind, Except.bind, pure, Except.pure]
theorem normal_listOf {α : Type} {kind : FieldKind} {f : α → Term} (items : List α) (h : ∀ x ∈ items, grammar.Normal kind (f x)) :
    grammar.Normal (.list kind) (.listOf f items) := by
  simp [Normal, Term.listOf, normalize, FieldKind.present, normalizeList_eq (items := items.map f) (by simpa using h), Functor.map, Except.map]
theorem normal_pair {α β : Type} {first second : FieldKind} {f : α → Term} {g : β → Term} (x : α × β)
    (hf : grammar.Normal first (f x.1)) (hg : grammar.Normal second (g x.2)) : grammar.Normal (.pair first second) (.pair f g x) := by
  simp only [Normal] at hf hg
  simp [Normal, Term.pair, normalize, FieldKind.present, normalizeList, hf, hg, Functor.map, Except.map, bind, Except.bind, pure, Except.pure]

mutual
theorem normal_present {kind : FieldKind} (plain : kind.present = kind) :
    (term : Term) → grammar.Normal kind term → grammar.Normal (.optional kind) term
  | .number _, h | .decimal _, h | .text _, h | .list _, h | .any, h | .between _ _, h | .variable _ _, h | .each _, h
  | .last _, h => by
    simp only [Normal, normalize, expected, plain] at h
    simpa only [Normal, normalize, expected, show (FieldKind.optional kind).present = kind from rfl] using h
  | .node name fields, h => by
    simp only [Normal, normalize, expected, plain] at h
    simp only [Normal, normalize, expected, show (FieldKind.optional kind).present = kind from rfl]
    split
    · next none => simp [none.1, none.2.1, pure, Except.pure]
    · next other => rwa [if_neg fun none => other ⟨none.1, none.2.1, by simp⟩] at h
  | .oneOf alternatives, h => by
    have := normalizeList_present plain alternatives
    simp only [Normal, normalize] at h ⊢
    split at h
    · next long =>
      cases e : grammar.normalizeList kind kind alternatives <;> simp [e, Functor.map, Except.map] at h
      simp [long, this (h ▸ e), Functor.map, Except.map]
    · simp [throw, throwThe, MonadExceptOf.throw] at h
theorem normalizeList_present {kind : FieldKind} (plain : kind.present = kind) : (items : List Term) →
    grammar.normalizeList kind kind items = .ok items → grammar.normalizeList (.optional kind) (.optional kind) items = .ok items
  | [], _ => rfl
  | item :: items, h => by
    have first := normal_present plain item
    have rest := normalizeList_present plain items
    simp only [Normal, normalizeList, bind, Except.bind, pure, Except.pure] at *
    cases e : grammar.normalize kind item <;> cases e' : grammar.normalizeList kind kind items <;> simp_all
end

theorem normal_optional {α : Type} {kind : FieldKind} {f : α → Term} (plain : kind.present = kind) (x : Option α)
    (h : ∀ value, grammar.Normal kind (f value)) : grammar.Normal (.optional kind) (.optional f x) := by
  cases x with
  | none => simp [Normal, normalize, pure, Except.pure]
  | some value => exact normal_present plain _ (h value)

theorem complete_eq {rule : Node} {fields : List (String × Term)} (distinct : (rule.fields.map (·.key)).Nodup)
    (keys : fields.map (·.1) = rule.fields.map (·.key)) : rule.complete fields = .ok (.node rule.name fields) := by
  have lookups : ∀ (rules : List Field) (rest : List (String × Term)), rest.map (·.1) = rules.map (·.key) →
      (∀ entry ∈ rest, fields.lookup entry.1 = some entry.2) → ∀ f : Field → Except String (String × Term),
      (∀ field value, fields.lookup field.key = some value → f field = .ok (field.key, value)) → rules.mapM f = .ok rest := by
    intro rules
    induction rules with
    | nil => intro rest h _ _ _; simp at h; simp [h, pure, Except.pure]
    | cons field rules ih =>
      rintro (_ | ⟨⟨key, value⟩, rest⟩) h found f hf
      · simp at h
      · simp only [List.map_cons, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        simp [hf field value (found (_, value) (by simp)), ih rest h (fun e he => found e (by simp [he])) f hf, bind, Except.bind,
          pure, Except.pure]
  have found : ∀ (list : List (String × Term)), (list.map (·.1)).Nodup → ∀ entry ∈ list, list.lookup entry.1 = some entry.2 := by
    intro list
    induction list with
    | nil => simp
    | cons head list ih =>
      obtain ⟨key, value⟩ := head
      intro h entry member
      simp only [List.map_cons, List.nodup_cons] at h
      rcases List.mem_cons.1 member with rfl | member
      · simp
      · have : (entry.1 == key) = false := by
          simpa using fun equal : entry.1 = key => h.1 (equal ▸ List.mem_map_of_mem member)
        simp [List.lookup, this, ih h.2 entry member]
  rw [Node.complete, if_pos (keys ▸ distinct), lookups rule.fields fields keys (found fields (keys ▸ distinct))]
  · rfl
  · intro field value h; simp [h, pure, Except.pure]

theorem normal_node {name : String} {rule : Node} {fields : List (String × Term)}
    (found : ∀ isWord, grammar.inwards (grammar.reading rule.name isWord) 4 (.category name) = some (.node rule, []))
    (distinct : (rule.fields.map (·.key)).Nodup) (h : grammar.FieldsNormal rule.fields fields) :
    grammar.Normal (.category name) (.node rule.name fields) := by
  have all : ∀ (rules : List Field) (rest : List (String × Term)), grammar.FieldsNormal rules rest →
      (∀ field ∈ rules, rule.field field.key = some field) →
      grammar.normalizeFields rule rest = .ok rest ∧ rest.map (·.1) = rules.map (·.key) := by
    intro rules
    induction rules with
    | nil => rintro (_ | _) h _ <;> simp_all [FieldsNormal, normalizeFields, pure, Except.pure]
    | cons field rules ih =>
      rintro (_ | ⟨⟨key, value⟩, rest⟩) h known
      · exact h.elim
      · obtain ⟨rfl, normal, h⟩ := h
        have := ih rest h fun f hf => known f (by simp [hf])
        simp only [Normal] at normal
        simp [normalizeFields, known field (by simp), normal, this, Except.mapError, bind, Except.bind, pure, Except.pure]
  have known : ∀ (rules : List Field), (rules.map (·.key)).Nodup → ∀ field ∈ rules, rules.find? (·.key == field.key) = some field := by
    intro rules
    induction rules with
    | nil => simp
    | cons head rules ih =>
      intro h field member
      simp only [List.map_cons, List.nodup_cons] at h
      rcases List.mem_cons.1 member with rfl | member
      · simp
      · have : (head.key == field.key) = false := by
          simpa using fun equal : head.key = field.key => h.1 (equal ▸ List.mem_map_of_mem member)
        simp [this, ih h.2 field member]
  obtain ⟨normal, keys⟩ := all rule.fields fields h (known rule.fields distinct)
  simp [Normal, normalize, FieldKind.present, found, normal, complete_eq distinct keys, Context.applyAll, bind, Except.bind, pure, Except.pure]

end Grammar
end StatementLanguage
