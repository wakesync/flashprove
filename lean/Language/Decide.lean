-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Language/Decide.lean: a decision procedure for the models of a statement, and a message that names what fails.
-/
import Language.Statement

set_option autoImplicit false

namespace StatementLanguage

/-- Values for some of the variables. -/
abbrev Assignment : Type := List (String × Nat)

def Assignment.Agrees (assignment : Assignment) (values : String → Nat) : Prop :=
  ∀ name value, assignment.lookup name = some value → values name = value

/-- Some assignment of the list agrees with the values. -/
def Assignment.SomeAgrees (assignments : List Assignment) (values : String → Nat) : Prop :=
  ∃ assignment ∈ assignments, assignment.Agrees values

/-- The assignment extended so that n = factor · name, if that is possible. -/
def Assignment.extend (assignment : Assignment) (factor : Nat) (name : String) (n : Nat) : Option Assignment :=
  match assignment.lookup name with
  | some value => if n = factor * value then some assignment else none
  | none =>
    if factor = 0 then (if n = 0 then some assignment else none)
    else if n % factor = 0 then some ((name, n / factor) :: assignment) else none

theorem Assignment.extend_iff (assignment : Assignment) (factor : Nat) (name : String) (n : Nat) (values : String → Nat) :
    (∃ extended, assignment.extend factor name n = some extended ∧ extended.Agrees values) ↔
      n = factor * values name ∧ assignment.Agrees values := by
  unfold extend
  split
  · next value h =>
    constructor
    · rintro ⟨extended, he, ha⟩
      split at he
      · next hn => cases he; exact ⟨by rw [ha name value h]; exact hn, ha⟩
      · cases he
    · rintro ⟨hn, ha⟩
      exact ⟨assignment, by rw [if_pos (by rw [← ha name value h]; exact hn)], ha⟩
  · next h =>
    by_cases hf : factor = 0
    · subst hf
      by_cases hn : n = 0 <;> simp [hn]
    · rw [if_neg hf]
      have hcons (value : Nat) : Agrees ((name, value) :: assignment) values ↔ values name = value ∧ assignment.Agrees values := by
        constructor
        · intro ha
          refine ⟨ha name value (by simp [List.lookup]), fun other v ho => ha other v ?_⟩
          have : (other == name) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]; rintro rfl; rw [h] at ho; cases ho
          simp [List.lookup, this, ho]
        · rintro ⟨hv, ha⟩ other v ho
          by_cases hn : other = name
          · subst hn; simp [List.lookup] at ho; omega
          · have : (other == name) = false := by simpa using hn
            exact ha other v (by simpa [List.lookup, this] using ho)
      constructor
      · rintro ⟨extended, he, ha⟩
        split at he
        · next hn =>
          cases he
          obtain ⟨hv, ha⟩ := (hcons _).1 ha
          exact ⟨by rw [hv, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hn)], ha⟩
        · cases he
      · rintro ⟨hn, ha⟩
        refine ⟨_, by rw [if_pos (by rw [hn]; exact Nat.mul_mod_right _ _)], (hcons _).2 ⟨?_, ha⟩⟩
        rw [hn, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hf)]

/-- The union of two lists; an item of the second list that occurs in the first is left out. -/
def Assignment.union (first second : List Assignment) : List Assignment := first ++ second.filter (· ∉ first)

theorem Assignment.someAgrees_union (first second : List Assignment) (values : String → Nat) :
    SomeAgrees (union first second) values ↔ SomeAgrees first values ∨ SomeAgrees second values := by
  simp only [SomeAgrees, union, List.mem_append, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨a, h | h, ha⟩
    · exact .inl ⟨a, h, ha⟩
    · exact .inr ⟨a, h.1, ha⟩
  · rintro (⟨a, h, ha⟩ | ⟨a, h, ha⟩)
    · exact ⟨a, .inl h, ha⟩
    · by_cases hf : a ∈ first
      · exact ⟨a, .inl hf, ha⟩
      · exact ⟨a, .inr ⟨h, hf⟩, ha⟩

namespace Term

mutual
/-- The extensions of the given assignments under which the pattern admits the value. -/
def solve : (pattern value : Term) → List Assignment → List Assignment
  | .number a, .number b, known => if a = b then known else []
  | .decimal a, .decimal b, known => if a = b then known else []
  | .text a, .text b, known => if a = b then known else []
  | .list patterns, .list items, known => solveList patterns items known
  | .node name patterns, .node name' fields, known => if name = name' then solveFields patterns fields known else []
  | .any, _, known => known
  | .between low high, .number n, known => if low ≤ n ∧ n ≤ high then known else []
  | .variable factor name, .number n, known => known.filterMap (·.extend factor name n)
  | .oneOf alternatives, value, known => solveSome alternatives value known
  | .each item, .list items, known => items.foldl (fun known value => solve item value known) known
  | .last slots, .list items, known => if items.isEmpty then [] else solveLast slots items known
  | _, _, _ => []
termination_by structural pattern => pattern
def solveList : List Term → List Term → List Assignment → List Assignment
  | [], [], known => known
  | pattern :: patterns, item :: items, known => solveList patterns items (solve pattern item known)
  | _, _, _ => []
termination_by structural patterns => patterns
def solveFields : List (String × Term) → List (String × Term) → List Assignment → List Assignment
  | [], [], known => known
  | (key, pattern) :: patterns, (key', value) :: fields, known =>
    if key = key' then solveFields patterns fields (solve pattern value known) else []
  | _, _, _ => []
termination_by structural patterns => patterns
def solveSome : List Term → Term → List Assignment → List Assignment
  | [], _, _ => []
  | pattern :: patterns, value, known => Assignment.union (solve pattern value known) (solveSome patterns value known)
termination_by structural patterns => patterns
def solveLast : List Term → List Term → List Assignment → List Assignment
  | [], items, known => if items.isEmpty then known else []
  | slot :: slots, items, known =>
    if items.length ≤ slots.length then solveLast slots items known
    else match items with
      | [] => []
      | item :: rest => solveLast slots rest (solve slot item known)
termination_by structural slots => slots
end

open Assignment

private theorem someAgrees_nil (values : String → Nat) : SomeAgrees [] values ↔ False := by simp [SomeAgrees]

private theorem someAgrees_ite (condition : Prop) [Decidable condition] (known : List Assignment) (values : String → Nat) :
    SomeAgrees (if condition then known else []) values ↔ condition ∧ SomeAgrees known values := by
  split <;> simp [*, someAgrees_nil]

private theorem someAgrees_extend (known : List Assignment) (factor : Nat) (name : String) (n : Nat) (values : String → Nat) :
    SomeAgrees (known.filterMap (·.extend factor name n)) values ↔ n = factor * values name ∧ SomeAgrees known values := by
  simp only [SomeAgrees, List.mem_filterMap]
  constructor
  · rintro ⟨extended, ⟨a, ha, he⟩, h⟩
    obtain ⟨hn, h⟩ := (extend_iff a factor name n values).1 ⟨extended, he, h⟩
    exact ⟨hn, a, ha, h⟩
  · rintro ⟨hn, a, ha, h⟩
    obtain ⟨extended, he, h⟩ := (extend_iff a factor name n values).2 ⟨hn, h⟩
    exact ⟨extended, ⟨a, ha, he⟩, h⟩

private theorem someAgrees_foldl (step : List Assignment → Term → List Assignment) (test : Term → Bool) (values : String → Nat)
    (h : ∀ known value, SomeAgrees (step known value) values ↔ test value = true ∧ SomeAgrees known values)
    (items : List Term) (known : List Assignment) :
    SomeAgrees (items.foldl step known) values ↔ items.all test = true ∧ SomeAgrees known values := by
  induction items generalizing known with
  | nil => simp
  | cons item items ih => simp [ih, h, and_assoc, and_left_comm]

mutual
theorem solve_iff (values : String → Nat) : (pattern value : Term) → (known : List Assignment) →
    (SomeAgrees (solve pattern value known) values ↔ admits values pattern value = true ∧ SomeAgrees known values)
  | .number _, value, known | .decimal _, value, known | .text _, value, known | .any, value, known
  | .between _ _, value, known => by cases value <;> simp [solve, admits, someAgrees_nil, someAgrees_ite]
  | .variable _ _, value, known => by cases value <;> simp [solve, admits, someAgrees_nil, someAgrees_extend]
  | .list patterns, value, known => by cases value <;> simp [solve, admits, someAgrees_nil, solveList_iff values patterns]
  | .node _ patterns, value, known => by
    cases value <;> simp [solve, admits, someAgrees_nil, someAgrees_ite, solveFields_iff values patterns, and_assoc]
  | .oneOf alternatives, value, known => by
    rw [solve, admits]; exact solveSome_iff values alternatives value known
  | .each item, value, known => by
    cases value
    case list items =>
      rw [solve, admits]
      exact someAgrees_foldl _ _ values (fun known value => solve_iff values item value known) items known
    all_goals simp [solve, admits, someAgrees_nil]
  | .last slots, value, known => by
    cases value
    case list items => cases items <;> simp [solve, someAgrees_nil, solveLast_iff values slots]
    all_goals simp [solve, admits, someAgrees_nil]
theorem solveList_iff (values : String → Nat) : (patterns items : List Term) → (known : List Assignment) →
    (SomeAgrees (solveList patterns items known) values ↔ admitsList values patterns items = true ∧ SomeAgrees known values)
  | [], items, known => by cases items <;> simp [solveList, someAgrees_nil]
  | pattern :: patterns, items, known => by
    cases items <;>
      simp [solveList, someAgrees_nil, solve_iff values pattern, solveList_iff values patterns, and_assoc, and_left_comm]
theorem solveFields_iff (values : String → Nat) : (patterns fields : List (String × Term)) → (known : List Assignment) →
    (SomeAgrees (solveFields patterns fields known) values ↔ admitsFields values patterns fields = true ∧ SomeAgrees known values)
  | [], fields, known => by cases fields <;> simp [solveFields, admitsFields, someAgrees_nil]
  | (_, pattern) :: patterns, fields, known => by
    rcases fields with _ | ⟨⟨key, value⟩, fields⟩ <;>
      simp [solveFields, admitsFields, someAgrees_nil, someAgrees_ite, solve_iff values pattern, solveFields_iff values patterns,
        and_assoc, and_left_comm]
theorem solveSome_iff (values : String → Nat) : (patterns : List Term) → (value : Term) → (known : List Assignment) →
    (SomeAgrees (solveSome patterns value known) values ↔ admitsSome values patterns value = true ∧ SomeAgrees known values)
  | [], value, known => by simp [solveSome, admitsSome, someAgrees_nil]
  | pattern :: patterns, value, known => by
    simp [solveSome, admitsSome, someAgrees_union, solve_iff values pattern, solveSome_iff values patterns, or_and_right]
theorem solveLast_iff (values : String → Nat) : (slots items : List Term) → (known : List Assignment) →
    (SomeAgrees (solveLast slots items known) values ↔ admitsLast values slots items = true ∧ SomeAgrees known values)
  | [], items, known => by cases items <;> simp [solveLast, admitsLast, someAgrees_nil]
  | slot :: slots, items, known => by
    rw [solveLast.eq_def, admitsLast.eq_def]
    simp only []
    split
    · exact solveLast_iff values slots items known
    · cases items <;> simp [someAgrees_nil, solve_iff values slot, solveLast_iff values slots, and_assoc, and_left_comm]
end

/-! ## Closed terms and variables -/

mutual
/-- Whether a term has no hole. -/
def closed : Term → Bool
  | .number _ | .decimal _ | .text _ => true
  | .list items => closedList items
  | .node _ fields => closedFields fields
  | _ => false
termination_by structural term => term
def closedList : List Term → Bool
  | [] => true
  | item :: items => closed item && closedList items
termination_by structural items => items
def closedFields : List (String × Term) → Bool
  | [] => true
  | (_, value) :: fields => closed value && closedFields fields
termination_by structural fields => fields
end

mutual
/-- A closed term admits itself alone. -/
theorem admits_closed (values : String → Nat) : (pattern value : Term) → pattern.closed = true →
    (admits values pattern value = true ↔ pattern = value)
  | .number _, value, _ | .decimal _, value, _ | .text _, value, _ => by cases value <;> simp [admits]
  | .list items, value, h => by cases value <;> simp [admits, admitsList_closed values items _ h]
  | .node _ fields, value, h => by cases value <;> simp [admits, admitsFields_closed values fields _ h]
  | .any, _, h | .between _ _, _, h | .variable _ _, _, h | .oneOf _, _, h | .each _, _, h | .last _, _, h => by
    simp [closed] at h
theorem admitsList_closed (values : String → Nat) : (patterns items : List Term) → closedList patterns = true →
    (admitsList values patterns items = true ↔ patterns = items)
  | [], items, _ => by cases items <;> simp
  | pattern :: patterns, items, h => by
    simp only [closedList, Bool.and_eq_true] at h
    cases items <;> simp [admits_closed values pattern _ h.1, admitsList_closed values patterns _ h.2]
theorem admitsFields_closed (values : String → Nat) : (patterns fields : List (String × Term)) → closedFields patterns = true →
    (admitsFields values patterns fields = true ↔ patterns = fields)
  | [], fields, _ => by cases fields <;> simp [admitsFields]
  | (_, pattern) :: patterns, fields, h => by
    simp only [closedFields, Bool.and_eq_true] at h
    rcases fields with _ | ⟨⟨key, value⟩, fields⟩ <;>
      simp [admitsFields, admits_closed values pattern _ h.1, admitsFields_closed values patterns _ h.2, and_assoc]
end

mutual
/-- The names of the variables of a pattern, in order, with repetitions. -/
def variables : Term → List String
  | .variable _ name => [name]
  | .list items | .oneOf items | .last items => variablesList items
  | .node _ fields => variablesFields fields
  | .each item => variables item
  | _ => []
termination_by structural term => term
def variablesList : List Term → List String
  | [] => []
  | item :: items => variables item ++ variablesList items
termination_by structural items => items
def variablesFields : List (String × Term) → List String
  | [] => []
  | (_, value) :: fields => variables value ++ variablesFields fields
termination_by structural fields => fields
end

end Term

/-! ## The frame -/

/-- The least value that the lower bounds of the frame allow. -/
def Bound.least (frame : List Bound) (name : String) : Nat :=
  match frame with
  | [] => 0
  | bound :: frame => if bound.name = name then max bound.low (least frame name) else least frame name

/-- The assigned values, and the least values of the other variables. -/
def Assignment.complete (assignment : Assignment) (frame : List Bound) (name : String) : Nat :=
  (assignment.lookup name).getD (Bound.least frame name)

def Assignment.inFrame (assignment : Assignment) (frame : List Bound) : Bool :=
  frame.all fun bound => bound.low ≤ assignment.complete frame bound.name && assignment.complete frame bound.name ≤ bound.high

theorem Bound.low_le_least (frame : List Bound) (bound : Bound) (h : bound ∈ frame) : bound.low ≤ least frame bound.name := by
  induction frame with
  | nil => cases h
  | cons other frame ih =>
    rw [least]
    rcases List.mem_cons.1 h with rfl | h
    · rw [if_pos rfl]; omega
    · have := ih h
      split <;> omega

theorem Bound.least_le (frame : List Bound) (values : String → Nat) (h : ∀ bound ∈ frame, bound.low ≤ values bound.name)
    (name : String) : least frame name ≤ values name := by
  induction frame with
  | nil => exact Nat.zero_le _
  | cons other frame ih =>
    have := ih fun bound hb => h bound (List.mem_cons_of_mem _ hb)
    have := h other List.mem_cons_self
    rw [least]
    split
    · next hn => rw [hn] at this; omega
    · assumption

theorem Assignment.inFrame_iff (assignment : Assignment) (statement : Statement) :
    assignment.inFrame statement.frame = true ↔ ∃ values, statement.InFrame values ∧ assignment.Agrees values := by
  simp only [inFrame, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨assignment.complete statement.frame, h, fun name value hv => by simp [complete, hv]⟩
  · rintro ⟨values, hf, ha⟩ bound hb
    unfold complete
    cases hl : assignment.lookup bound.name with
    | some value => rw [Option.getD_some, ← ha _ _ hl]; exact hf bound hb
    | none =>
      exact ⟨Bound.low_le_least _ _ hb, Nat.le_trans (Bound.least_le _ values (fun b h => (hf b h).1) _) (hf bound hb).2⟩

/-! ## The decision -/

/-- The assignments under which both patterns admit the model. -/
def Statement.solutions (statement : Statement) (model : Model) : List Assignment :=
  statement.safeguards.solve model.safeguards.toTerm (statement.architecture.solve model.architecture.toTerm [[]])

def Statement.admitsCheck (statement : Statement) (supports : Architecture → Bool) (model : Model) : Bool :=
  (statement.solutions model).any (·.inFrame statement.frame) && decide model.WellFormed &&
    decide (Rule.AllHold (Policy.rules statement.policy model.safeguards)) && supports model.architecture

theorem Statement.solutions_iff (statement : Statement) (model : Model) :
    (statement.solutions model).any (·.inFrame statement.frame) = true ↔
      ∃ values, statement.InFrame values ∧ statement.Matches values model := by
  have h (values : String → Nat) : Assignment.SomeAgrees (statement.solutions model) values ↔ statement.Matches values model := by
    have : Assignment.SomeAgrees [[]] values := ⟨[], List.mem_cons_self, fun _ _ h => by cases h⟩
    simp only [solutions, Term.solve_iff, Matches, this, and_true, true_and, and_comm]
  simp only [List.any_eq_true, Assignment.inFrame_iff, ← h, Assignment.SomeAgrees]
  exact ⟨fun ⟨a, ha, values, hf, hv⟩ => ⟨values, hf, a, ha, hv⟩, fun ⟨values, hf, a, ha, hv⟩ => ⟨a, ha, values, hf, hv⟩⟩

/-- **The decision procedure is right.** -/
theorem Statement.admitsCheck_iff (statement : Statement) (supports : Architecture → Bool) (model : Model) :
    statement.admitsCheck supports model = true ↔ statement.Admits supports model := by
  simp only [admitsCheck, Admits, Bool.and_eq_true, solutions_iff, decide_eq_true_eq, and_assoc]

instance (statement : Statement) (supports : Architecture → Bool) (model : Model) : Decidable (statement.Admits supports model) :=
  decidable_of_iff _ (statement.admitsCheck_iff supports model)

/-! ## Messages -/

namespace Term

/-- A short description of a term. -/
def head : Term → String
  | .number n => toString n
  | .decimal d => (if d.negative then "-" else "") ++ toString d.mantissa ++ "e" ++ toString d.exponent
  | .text s => "\"" ++ s ++ "\""
  | .list items => "a list of " ++ toString items.length ++ " items"
  | .node name _ => name
  | .any => "_"
  | .between low high => toString low ++ " .. " ++ toString high
  | .variable factor name => if factor = 1 then name else toString factor ++ " * " ++ name
  | .oneOf alternatives => "one of " ++ toString alternatives.length ++ " alternatives"
  | .each _ => "a list"
  | .last slots => "a list of 1 to " ++ toString slots.length ++ " items"

/-- Whether a pattern can be meant for a value: nodes of one name, or a list pattern for a list. -/
def meantFor : (pattern value : Term) → Bool
  | .node name _, .node name' _ => name == name'
  | .list patterns, .list items => patterns.length == items.length
  | .each _, .list _ | .last _, .list _ | .oneOf _, _ => true
  | _, _ => false

def mismatch (path : String) (pattern value : Term) (known : List Assignment) : String :=
  path ++ ": the model has " ++ value.head ++ ", the statement has " ++ pattern.head ++
    match pattern with
    | .variable _ name =>
      match known.findSome? (·.lookup name) with
      | some fixed => " with " ++ name ++ " = " ++ toString fixed ++ " from an earlier field"
      | none => ""
    | .oneOf alternatives => " (" ++ " | ".intercalate (alternatives.map head) ++ ")"
    | _ => ""

mutual
/-- The message for the first place where no assignment is left, with the number of places passed before it; an assignment outside
the frame is not kept. Otherwise the assignments that are left. -/
def explain (frame : List Bound) (path : String) : (pattern value : Term) → List Assignment → Except (Nat × String) (List Assignment)
  | .list patterns, .list items, known =>
    if patterns.length = items.length then explainList frame path 0 patterns items known
    else .error (0, mismatch path (.list patterns) (.list items) known)
  | .node name patterns, .node name' fields, known =>
    if name = name' then explainFields frame path patterns fields known
    else .error (0, mismatch path (.node name []) (.node name' []) known)
  | .oneOf alternatives, value, known =>
    match explainSome frame path alternatives value known with
    | ([], some failure) => .error failure
    | ([], none) => .error (0, mismatch path (.oneOf alternatives) value known)
    | (left, _) => .ok left
  | .each item, .list items, known =>
    items.zipIdx.foldlM (fun known (value, i) =>
      (explain frame (path ++ "[" ++ toString i ++ "]") item value known).mapError fun (n, message) => (n + i + 1, message)) known
  | .last slots, .list items, known =>
    if items.isEmpty || slots.length < items.length then .error (0, mismatch path (.last slots) (.list items) known)
    else explainLast frame path 0 slots items known
  | .variable factor name, .number n, known =>
    match known.filterMap (·.extend factor name n) with
    | [] => .error (0, mismatch path (.variable factor name) (.number n) known)
    | left =>
      let bounds := frame.filter (·.name == name)
      match left.filter (·.inFrame bounds), bounds with
      | [], bound :: _ => .error (0, mismatch path (.variable factor name) (.number n) [] ++ ", and the frame has " ++ name ++ " = " ++
          toString bound.low ++ " .. " ++ toString bound.high)
      | inside, _ => .ok inside
  | pattern, value, known =>
    match solve pattern value known with
    | [] => .error (0, mismatch path pattern value known)
    | left => .ok left
termination_by structural pattern => pattern
def explainList (frame : List Bound) (path : String) (i : Nat) :
    List Term → List Term → List Assignment → Except (Nat × String) (List Assignment)
  | pattern :: patterns, item :: items, known =>
    match explain frame (path ++ "[" ++ toString i ++ "]") pattern item known with
    | .error failure => .error failure
    | .ok left => (explainList frame path (i + 1) patterns items left).mapError fun (n, message) => (n + 1, message)
  | _, _, known => .ok known
termination_by structural patterns => patterns
def explainFields (frame : List Bound) (path : String) :
    List (String × Term) → List (String × Term) → List Assignment → Except (Nat × String) (List Assignment)
  | [], [], known => .ok known
  | (key, pattern) :: patterns, (key', value) :: fields, known =>
    if key = key' then
      match explain frame (path ++ "." ++ key) pattern value known with
      | .error failure => .error failure
      | .ok left => (explainFields frame path patterns fields left).mapError fun (n, message) => (n + 1, message)
    else .error (0, path ++ ": the model has the field " ++ key' ++ ", the statement has " ++ key)
  | _, _, _ => .error (0, path ++ ": the fields differ")
termination_by structural patterns => patterns
/-- Among the alternatives that can be meant for the value, the failure of the one that passes the most places. -/
def explainSome (frame : List Bound) (path : String) :
    List Term → Term → List Assignment → List Assignment × Option (Nat × String)
  | [], _, _ => ([], none)
  | pattern :: patterns, value, known =>
    let (left, best) := explainSome frame path patterns value known
    match explain frame path pattern value known with
    | .ok found => (Assignment.union found left, best)
    | .error failure =>
      (left, if meantFor pattern value && best.all (·.1 ≤ failure.1) then some failure else best)
termination_by structural patterns => patterns
def explainLast (frame : List Bound) (path : String) (i : Nat) :
    List Term → List Term → List Assignment → Except (Nat × String) (List Assignment)
  | [], _, known => .ok known
  | slot :: slots, items, known =>
    if items.length ≤ slots.length then explainLast frame path i slots items known
    else match items with
      | [] => .ok known
      | item :: rest =>
        match explain frame (path ++ "[" ++ toString i ++ "]") slot item known with
        | .error failure => .error failure
        | .ok left => (explainLast frame path (i + 1) slots rest left).mapError fun (n, message) => (n + 1, message)
termination_by structural slots => slots
end

end Term

/-- The message for a model that the statement does not admit: the first field, bound or rule that fails. -/
def Statement.whyNot (statement : Statement) (supports : Architecture → Bool) (model : Model) : String :=
  let matched := do
    let known ← Term.explain statement.frame "architecture" statement.architecture model.architecture.toTerm [[]]
    Term.explain statement.frame "safeguards" statement.safeguards model.safeguards.toTerm known
  match Rule.firstFailure model.rules, matched, Rule.firstFailure (Policy.rules statement.policy model.safeguards) with
  | some message, _, _ => "the model is not well formed: " ++ message
  | none, .error (_, message), _ => message
  | none, .ok known, policy =>
    if !known.any (·.inFrame statement.frame) then "the frame has a variable without a value"
    else match policy with
      | some message => message
      | none => if supports model.architecture then "the model is admitted" else "the number format has no rules for the architecture"

end StatementLanguage
