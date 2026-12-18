-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Language/Term.lean: terms, patterns and matching. A program is a term. A pattern is a term that may contain holes; a statement
names the models that it is about by a pattern.
-/
set_option autoImplicit false

namespace StatementLanguage

/-- The number ± mantissa · 10^exponent, in its one normal form: the mantissa does not end in 0, and zero is 0 · 10^0. -/
structure Decimal where
  negative : Bool := false
  mantissa : Nat
  exponent : Int := 0
  normal : mantissa % 10 ≠ 0 ∨ (negative = false ∧ mantissa = 0 ∧ exponent = 0) := by decide
  deriving DecidableEq, Repr

instance : Inhabited Decimal := ⟨{ mantissa := 0 }⟩

/-- The mantissa without its last zeros, and their number. The first argument bounds the number of steps. -/
def Decimal.strip : (steps mantissa : Nat) → Nat × Nat
  | 0, mantissa => (mantissa, 0)
  | steps + 1, mantissa =>
    if mantissa % 10 = 0 then ((strip steps (mantissa / 10)).1, (strip steps (mantissa / 10)).2 + 1) else (mantissa, 0)

/-- The normal form of ± mantissa · 10^exponent. -/
def Decimal.of (negative : Bool) (mantissa : Nat) (exponent : Int := 0) : Decimal :=
  let stripped := strip mantissa.log2 mantissa
  if h : stripped.1 % 10 ≠ 0 then ⟨negative, stripped.1, exponent + stripped.2, .inl h⟩ else { mantissa := 0 }

theorem Decimal.strip_spec (steps mantissa : Nat) (positive : mantissa ≠ 0) (bound : mantissa < 2 ^ (steps + 1)) :
    (strip steps mantissa).1 % 10 ≠ 0 ∧ (strip steps mantissa).1 * 10 ^ (strip steps mantissa).2 = mantissa := by
  induction steps generalizing mantissa with
  | zero => simp [strip]; omega
  | succ steps ih =>
    rw [strip]
    split
    · have := ih (mantissa / 10) (by omega) (by rw [Nat.pow_succ] at bound; omega)
      refine ⟨this.1, ?_⟩
      simp only [Nat.pow_succ, ← Nat.mul_assoc, this.2]; omega
    · simpa

theorem Decimal.of_whole (negative : Bool) (n : Nat) (positive : n ≠ 0) : (of negative n).negative = negative ∧
    0 ≤ (of negative n).exponent ∧ (of negative n).mantissa * 10 ^ (of negative n).exponent.toNat = n := by
  have := strip_spec n.log2 n positive Nat.lt_log2_self
  simp [of, this]

/-- Terms. The first five forms are values; the others are holes and occur in patterns alone. A word is a node without fields. -/
inductive Term where
  | number (value : Nat)
  | decimal (value : Decimal)
  | text (value : String)
  | list (items : List Term)
  | node (name : String) (fields : List (String × Term))
  /-- `_`: any value. -/
  | any
  /-- `a .. b`: any number from a to b. -/
  | between (low high : Nat)
  /-- `N` or `k * N`: k times the value of a variable of the frame. -/
  | variable (factor : Nat) (name : String)
  /-- `p | q`: a menu. -/
  | oneOf (alternatives : List Term)
  /-- `each p`: a list all of whose items match p. -/
  | each (item : Term)
  /-- `last [p₁, …, pₙ]`: a list of m items, 1 ≤ m ≤ n, that match the last m slots in order. -/
  | last (slots : List Term)
  deriving Repr, Inhabited

namespace Term

@[simp] def word (name : String) : Term := .node name []
def flag (value : Bool) : Term := word (if value then "true" else "false")
def integer : Int → Term
  | .ofNat n => .number n
  | .negSucc n => .decimal (.of true (n + 1))
def optional {α : Type} (toTerm : α → Term) : Option α → Term
  | none => word "none"
  | some value => toTerm value
/-- An integer, or the word weight. -/
def orWeight : Option Int → Term
  | none => word "weight"
  | some value => integer value
def listOf {α : Type} (toTerm : α → Term) (items : List α) : Term := .list (items.map toTerm)
def pair {α β : Type} (first : α → Term) (second : β → Term) (value : α × β) : Term := .list [first value.1, second value.2]

mutual
/-- **Matching**: whether a value is an instance of a pattern at given values of the variables. Both are in normal form: every
node has all of its fields, in the order of the grammar. -/
def admits (values : String → Nat) : (pattern value : Term) → Bool
  | .number a, .number b => a == b
  | .decimal a, .decimal b => a == b
  | .text a, .text b => a == b
  | .list patterns, .list items => admitsList values patterns items
  | .node name patterns, .node name' fields => name == name' && admitsFields values patterns fields
  | .any, _ => true
  | .between low high, .number n => low ≤ n && n ≤ high
  | .variable factor name, .number n => n == factor * values name
  | .oneOf alternatives, value => admitsSome values alternatives value
  | .each item, .list items => items.all fun value => admits values item value
  | .last slots, .list items => !items.isEmpty && admitsLast values slots items
  | _, _ => false
termination_by structural pattern => pattern
def admitsList (values : String → Nat) : List Term → List Term → Bool
  | [], [] => true
  | pattern :: patterns, item :: items => admits values pattern item && admitsList values patterns items
  | _, _ => false
termination_by structural patterns => patterns
def admitsFields (values : String → Nat) : List (String × Term) → List (String × Term) → Bool
  | [], [] => true
  | (key, pattern) :: patterns, (key', value) :: fields =>
    key == key' && admits values pattern value && admitsFields values patterns fields
  | _, _ => false
termination_by structural patterns => patterns
def admitsSome (values : String → Nat) : List Term → Term → Bool
  | [], _ => false
  | pattern :: patterns, value => admits values pattern value || admitsSome values patterns value
termination_by structural patterns => patterns
def admitsLast (values : String → Nat) : List Term → List Term → Bool
  | [], items => items.isEmpty
  | slot :: slots, items =>
    if items.length ≤ slots.length then admitsLast values slots items
    else match items with
      | [] => false
      | item :: rest => admits values slot item && admitsLast values slots rest
termination_by structural slots => slots
end

/-! ## Equality -/

mutual
def same : Term → Term → Bool
  | .number a, .number b => a == b
  | .decimal a, .decimal b => a == b
  | .text a, .text b => a == b
  | .list a, .list b => sameList a b
  | .node name a, .node name' b => name == name' && sameFields a b
  | .any, .any => true
  | .between low high, .between low' high' => low == low' && high == high'
  | .variable factor name, .variable factor' name' => factor == factor' && name == name'
  | .oneOf a, .oneOf b => sameList a b
  | .each a, .each b => same a b
  | .last a, .last b => sameList a b
  | _, _ => false
termination_by structural a => a
def sameList : List Term → List Term → Bool
  | [], [] => true
  | a :: as, b :: bs => same a b && sameList as bs
  | _, _ => false
termination_by structural as => as
def sameFields : List (String × Term) → List (String × Term) → Bool
  | [], [] => true
  | (key, a) :: as, (key', b) :: bs => key == key' && same a b && sameFields as bs
  | _, _ => false
termination_by structural as => as
end

mutual
theorem same_iff : (a b : Term) → (same a b = true ↔ a = b)
  | .number _, b | .decimal _, b | .text _, b | .any, b | .between _ _, b | .variable _ _, b => by cases b <;> simp [same]
  | .list as, b | .oneOf as, b | .last as, b => by cases b <;> simp [same, sameList_iff as]
  | .node _ as, b => by cases b <;> simp [same, sameFields_iff as]
  | .each a, b => by cases b <;> simp [same, same_iff a]
theorem sameList_iff : (as bs : List Term) → (sameList as bs = true ↔ as = bs)
  | [], bs => by cases bs <;> simp [sameList]
  | a :: as, bs => by cases bs <;> simp [sameList, same_iff a, sameList_iff as]
theorem sameFields_iff : (as bs : List (String × Term)) → (sameFields as bs = true ↔ as = bs)
  | [], bs => by cases bs <;> simp [sameFields]
  | (_, a) :: as, bs => by
    rcases bs with _ | ⟨⟨key, b⟩, bs⟩ <;> simp [sameFields, same_iff a, sameFields_iff as, and_assoc]
end

instance : DecidableEq Term := fun a b => decidable_of_iff _ (same_iff a b)

/-! ## Matching as conjunctions -/

section
variable (values : String → Nat)
@[simp] theorem flag_true : flag true = .node "true" [] := rfl
@[simp] theorem flag_false : flag false = .node "false" [] := rfl
@[simp] theorem integer_natCast (n : Nat) : integer n = .number n := rfl
@[simp] theorem optional_none {α : Type} (f : α → Term) : optional f none = .node "none" [] := rfl
@[simp] theorem optional_some {α : Type} (f : α → Term) (x : α) : optional f (some x) = f x := rfl
@[simp] theorem orWeight_none : orWeight none = .node "weight" [] := rfl
@[simp] theorem orWeight_some (n : Int) : orWeight (some n) = integer n := rfl
@[simp] theorem listOf_nil {α : Type} (f : α → Term) : listOf f [] = .list [] := rfl
theorem listOf_eq {α : Type} (f : α → Term) (items : List α) : listOf f items = .list (items.map f) := rfl
@[simp] theorem pair_mk {α β : Type} (f : α → Term) (g : β → Term) (x : α) (y : β) : pair f g (x, y) = .list [f x, g y] := rfl

@[simp] theorem admits_number (a b : Nat) : admits values (.number a) (.number b) = (a == b) := by rw [admits]
@[simp] theorem admits_decimal (a b : Decimal) : admits values (.decimal a) (.decimal b) = (a == b) := by rw [admits]
@[simp] theorem admits_text (a b : String) : admits values (.text a) (.text b) = (a == b) := by rw [admits]
@[simp] theorem admits_list (p q : List Term) : admits values (.list p) (.list q) = admitsList values p q := by rw [admits]
@[simp] theorem admits_node (a b : String) (p q : List (String × Term)) :
    admits values (.node a p) (.node b q) = (a == b && admitsFields values p q) := by rw [admits]
@[simp] theorem admits_any (value : Term) : admits values .any value = true := by rw [admits]
@[simp] theorem admits_between (low high n : Nat) :
    admits values (.between low high) (.number n) = (decide (low ≤ n) && decide (n ≤ high)) := by rw [admits]
@[simp] theorem admits_variable (factor : Nat) (name : String) (n : Nat) :
    admits values (.variable factor name) (.number n) = (n == factor * values name) := by rw [admits]
@[simp] theorem admits_oneOf (p : List Term) (value : Term) : admits values (.oneOf p) value = p.any (admits values · value) := by
  rw [admits]; induction p <;> simp [admitsSome, *]
@[simp] theorem admits_each (p : Term) (q : List Term) : admits values (.each p) (.list q) = q.all (admits values p) := by rw [admits]
@[simp] theorem admits_each_listOf {α : Type} (p : Term) (f : α → Term) (items : List α) :
    admits values (.each p) (listOf f items) = items.all fun x => admits values p (f x) := by
  simp [listOf, List.all_map, Function.comp_def]
@[simp] theorem admits_last (p q : List Term) : admits values (.last p) (.list q) = (!q.isEmpty && admitsLast values p q) := by
  rw [admits]
@[simp] theorem admits_list_listOf {α : Type} (p : List Term) (f : α → Term) (items : List α) :
    admits values (.list p) (listOf f items) = admitsList values p (items.map f) := by simp [listOf]
@[simp] theorem admits_last_listOf {α : Type} (p : List Term) (f : α → Term) (items : List α) :
    admits values (.last p) (listOf f items) = (!items.isEmpty && admitsLast values p (items.map f)) := by simp [listOf]
@[simp] theorem admits_true (b : Bool) : admits values (.node "true" []) (flag b) = b := by cases b <;> simp [admitsFields]
@[simp] theorem admits_false (b : Bool) : admits values (.node "false" []) (flag b) = !b := by cases b <;> simp [admitsFields]
@[simp] theorem admits_node_number (a : String) (p : List (String × Term)) (n : Nat) :
    admits values (.node a p) (.number n) = false := by simp [admits]
@[simp] theorem admits_node_decimal (a : String) (p : List (String × Term)) (d : Decimal) :
    admits values (.node a p) (.decimal d) = false := by simp [admits]
@[simp] theorem admits_node_text (a : String) (p : List (String × Term)) (s : String) :
    admits values (.node a p) (.text s) = false := by simp [admits]
@[simp] theorem admits_node_list (a : String) (p : List (String × Term)) (q : List Term) :
    admits values (.node a p) (.list q) = false := by simp [admits]
@[simp] theorem admits_number_node (n : Nat) (a : String) (q : List (String × Term)) :
    admits values (.number n) (.node a q) = false := by simp [admits]
@[simp] theorem admits_decimal_node (d : Decimal) (a : String) (q : List (String × Term)) :
    admits values (.decimal d) (.node a q) = false := by simp [admits]
@[simp] theorem admits_text_node (s a : String) (q : List (String × Term)) :
    admits values (.text s) (.node a q) = false := by simp [admits]
@[simp] theorem admits_list_node (p : List Term) (a : String) (q : List (String × Term)) :
    admits values (.list p) (.node a q) = false := by simp [admits]
@[simp] theorem admits_between_node (low high : Nat) (a : String) (q : List (String × Term)) :
    admits values (.between low high) (.node a q) = false := by simp [admits]
@[simp] theorem admits_variable_node (factor : Nat) (name a : String) (q : List (String × Term)) :
    admits values (.variable factor name) (.node a q) = false := by simp [admits]
@[simp] theorem admits_each_node (p : Term) (a : String) (q : List (String × Term)) :
    admits values (.each p) (.node a q) = false := by simp [admits]
@[simp] theorem admits_none_optional {α : Type} (f : α → Term) (h : ∀ x, admits values (.node "none" []) (f x) = false)
    (x : Option α) : admits values (.node "none" []) (optional f x) = x.isNone := by cases x <;> simp [h, admitsFields]
@[simp low] theorem admits_optional {α : Type} (p : Term) (f : α → Term) (h : admits values p (.node "none" []) = false)
    (x : Option α) : admits values p (optional f x) = x.any fun value => admits values p (f value) := by cases x <;> simp [h]
@[simp] theorem admits_node_listOf {α : Type} (a : String) (p : List (String × Term)) (f : α → Term) (items : List α) :
    admits values (.node a p) (listOf f items) = false := by simp [listOf]
@[simp] theorem admits_node_pair {α β : Type} (a : String) (p : List (String × Term)) (f : α → Term) (g : β → Term) (x : α × β) :
    admits values (.node a p) (pair f g x) = false := by simp [pair]
@[simp] theorem admits_node_integer (a : String) (p : List (String × Term)) (n : Int) :
    admits values (.node a p) (integer n) = false := by cases n <;> simp [integer]
@[simp] theorem admits_weight_orWeight (x : Option Int) : admits values (.node "weight" []) (orWeight x) = x.isNone := by
  cases x <;> simp [admitsFields]
@[simp] theorem admitsList_nil : admitsList values [] [] = true := by rw [admitsList]
@[simp] theorem admitsList_cons (p q : Term) (ps qs : List Term) :
    admitsList values (p :: ps) (q :: qs) = (admits values p q && admitsList values ps qs) := by rw [admitsList]
@[simp] theorem admitsList_nil_cons (q : Term) (qs : List Term) : admitsList values [] (q :: qs) = false := by simp [admitsList]
@[simp] theorem admitsList_cons_nil (p : Term) (ps : List Term) : admitsList values (p :: ps) [] = false := by simp [admitsList]
@[simp] theorem admitsFields_nil : admitsFields values [] [] = true := by rw [admitsFields]
@[simp] theorem admitsFields_cons (a b : String) (p q : Term) (ps qs : List (String × Term)) :
    admitsFields values ((a, p) :: ps) ((b, q) :: qs) = (a == b && admits values p q && admitsFields values ps qs) := by
  rw [admitsFields]
theorem admitsList_iff (ps qs : List Term) : admitsList values ps qs = true ↔
    ps.length = qs.length ∧ ∀ i (hp : i < ps.length) (hq : i < qs.length), admits values ps[i] qs[i] = true := by
  induction ps generalizing qs with
  | nil => cases qs <;> simp
  | cons p ps ih =>
    cases qs with
    | nil => simp
    | cons q qs =>
      simp only [admitsList_cons, Bool.and_eq_true, ih, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨h0, hl, h⟩
        refine ⟨hl, fun i hp hq => ?_⟩
        cases i with
        | zero => simpa using h0
        | succ i => simpa using h i (by omega) (by omega)
      · rintro ⟨hl, h⟩
        exact ⟨by simpa using h 0 (by omega) (by omega), hl, fun i hp hq => h (i + 1) (by omega) (by omega)⟩
/-- The items match the last slots. -/
theorem admitsLast_eq (slots items : List Term) : admitsLast values slots items =
    (decide (items.length ≤ slots.length) && admitsList values (slots.drop (slots.length - items.length)) items) := by
  induction slots generalizing items with
  | nil => cases items <;> simp [admitsLast]
  | cons slot slots ih =>
    rw [admitsLast.eq_def]
    simp only []
    split
    · next h =>
      rw [ih, show (slot :: slots).length - items.length = (slots.length - items.length) + 1 by simp; omega]
      simp [h, Nat.le_succ_of_le h]
    · next h =>
      cases items with
      | nil => simp at h
      | cons item rest =>
        simp only [List.length_cons, Nat.not_le] at h
        simp only [ih, List.length_cons, Nat.add_le_add_iff_right, Nat.add_sub_add_right]
        by_cases hr : rest.length ≤ slots.length
        · simp [hr, show slots.length - rest.length = 0 by omega]
        · simp [hr]
end

end Term
end StatementLanguage
