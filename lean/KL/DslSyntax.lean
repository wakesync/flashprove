-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslSyntax.lean: the syntax tree of the spec language, whose forms are those of the authors of "Further work" (CREDITS.md, 1). Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). Decimal is taken from Language/Term. -/

namespace KL.Dsl

/-! **Decimal numbers.** A _decimal number_ $\pm m \cdot 10^e$ has a sign, $m \in \mathbb{N}$ and $e \in \mathbb{Z}$. Either $10 \nmid m$, or it is $+0 \cdot 10^0$. -/
structure Decimal where
  negative : Bool := false
  mantissa : Nat
  exponent : Int := 0
  normal : mantissa % 10 ≠ 0 ∨
    (negative = false ∧ mantissa = 0 ∧ exponent = 0) := by decide
  deriving DecidableEq, Repr

/-! **Steps.** -/
/-- The mantissa without its last zeros, and their number. The first argument bounds the number of steps. -/
def Decimal.strip : (steps mantissa : Nat) → Nat × Nat
  | 0, mantissa => (mantissa, 0)
  | steps + 1, mantissa =>
    if mantissa % 10 = 0 then let rest := strip steps (mantissa / 10); (rest.1, rest.2 + 1) else (mantissa, 0)

/-- The normal form of ± mantissa · 10^exponent. -/
def Decimal.of (negative : Bool) (mantissa : Nat) (exponent : Int := 0) : Decimal :=
  let stripped := strip mantissa.log2 mantissa
  if h : stripped.1 % 10 ≠ 0 then ⟨negative, stripped.1, exponent + stripped.2, .inl h⟩ else { mantissa := 0 }

/-- What stands before `*`. -/
inductive Count where
  | number (value : Nat)
  | name (name : String)
  deriving DecidableEq, Repr

/-- Values, with their parentheses. From the loosest to the tightest: choice, join, times, the others. -/
inductive Expr where
  /-- A number without dot and exponent. -/
  | int (value : Int)
  /-- A number with a dot or an exponent. -/
  | real (value : Decimal)
  | text (value : String)
  /-- The 64 digits after 0x. -/
  | digest (digits : String)
  /-- A name, or the word flag. -/
  | name (name : String)
  /-- `private` -/
  | secret
  /-- `private low <= bound step g`; unless written, the step is 1 and low is the step. -/
  | secretUpTo (low bound step : Nat)
  /-- `private(states = 64)` -/
  | secretOf (arguments : List (Option String × Expr))
  /-- `layer[n].input` -/
  | tap (layer : Nat)
  /-- `Name(key = value, value)`; a flag is a name without a key. -/
  | call (name : String) (arguments : List (Option String × Expr))
  | list (items : List Expr)
  /-- `(body)` -/
  | group (body : Expr)
  /-- `count * body` -/
  | times (count : Count) (body : Expr)
  /-- `a + b + ..`, two parts or more. -/
  | join (parts : List Expr)
  /-- `a | b | ..`, two alternatives or more. -/
  | choice (alternatives : List Expr)
  deriving Repr, Inhabited

abbrev Arguments : Type := List (Option String × Expr)

namespace Expr
mutual
def same : Expr → Expr → Bool
  | .int a, .int b => a == b
  | .real a, .real b => a == b
  | .digest a, .digest b | .text a, .text b | .name a, .name b => a == b
  | .secret, .secret => true
  | .secretOf a, .secretOf b => sameArguments a b
  | .tap i, .tap j => i == j
  | .secretUpTo l i g, .secretUpTo m j f => l == m && (i == j && g == f)
  | .call f a, .call g b => f == g && sameArguments a b
  | .list a, .list b | .join a, .join b | .choice a, .choice b => sameList a b
  | .group a, .group b => same a b
  | .times n a, .times m b => n == m && same a b
  | _, _ => false
termination_by structural a => a
def sameList : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => same a b && sameList as bs
  | _, _ => false
termination_by structural as => as
def sameArguments : List (Option String × Expr) → List (Option String × Expr) → Bool
  | [], [] => true
  | (key, a) :: as, (key', b) :: bs => key == key' && same a b && sameArguments as bs
  | _, _ => false
termination_by structural as => as
end

mutual
theorem same_iff : (a b : Expr) → (same a b = true ↔ a = b)
  | .int _, b | .real _, b | .digest _, b | .text _, b | .name _, b | .secret, b | .tap _, b | .secretUpTo .., b => by
    cases b <;> simp [same]
  | .list as, b | .join as, b | .choice as, b => by cases b <;> simp [same, sameList_iff as]
  | .call _ as, b | .secretOf as, b => by cases b <;> simp [same, sameArguments_iff as]
  | .group a, b | .times _ a, b => by cases b <;> simp [same, same_iff a]
theorem sameList_iff : (as bs : List Expr) → (sameList as bs = true ↔ as = bs)
  | [], bs => by cases bs <;> simp [sameList]
  | a :: as, bs => by cases bs <;> simp [sameList, same_iff a, sameList_iff as]
theorem sameArguments_iff : (as bs : List (Option String × Expr)) → (sameArguments as bs = true ↔ as = bs)
  | [], bs => by cases bs <;> simp [sameArguments]
  | (_, a) :: as, bs => by
    rcases bs with _ | ⟨⟨key, b⟩, bs⟩ <;> simp [sameArguments, same_iff a, sameArguments_iff as, and_assoc]
end

instance : DecidableEq Expr := fun a b => decidable_of_iff _ (same_iff a b)
end Expr

/-- Formulas over bits, with their parentheses. A chain has two parts or more. -/
inductive Formula where
  | bit (name : String)
  | not (body : Formula)
  | group (body : Formula)
  | and (parts : List Formula)
  | or (parts : List Formula)
  deriving Repr, Inhabited

namespace Formula
mutual
def same : Formula → Formula → Bool
  | .bit a, .bit b => a == b
  | .not a, .not b | .group a, .group b => same a b
  | .and a, .and b | .or a, .or b => sameList a b
  | _, _ => false
termination_by structural a => a
def sameList : List Formula → List Formula → Bool
  | [], [] => true
  | a :: as, b :: bs => same a b && sameList as bs
  | _, _ => false
termination_by structural as => as
end

mutual
theorem same_iff : (a b : Formula) → (same a b = true ↔ a = b)
  | .bit _, b => by cases b <;> simp [same]
  | .not a, b | .group a, b => by cases b <;> simp [same, same_iff a]
  | .and as, b | .or as, b => by cases b <;> simp [same, sameList_iff as]
theorem sameList_iff : (as bs : List Formula) → (sameList as bs = true ↔ as = bs)
  | [], bs => by cases bs <;> simp [sameList]
  | a :: as, bs => by cases bs <;> simp [sameList, same_iff a, sameList_iff as]
end

instance : DecidableEq Formula := fun a b => decidable_of_iff _ (same_iff a b)
end Formula

/-- A line of a block. -/
inductive Entry where
  /-- `private low <= name <= high step g`; unless written, the step is 1 and low is the step. -/
  | bounded (low : Nat) (name : String) (high step : Nat)
  /-- `private name = value`, or `private name` -/
  | once (name : String) (value : Option Expr)
  /-- `require value` -/
  | require (value : Expr)
  /-- `name = value` -/
  | binding (name : String) (value : Expr)
  /-- `flag = formula` -/
  | flag (formula : Formula)
  deriving DecidableEq, Repr

inductive Block where
  /-- `model Name { entries variant Name { entries } .. }` -/
  | model (name : String) (entries : List Entry) (variants : List (String × List Entry))
  /-- `model Name = First | Second | ..`, perhaps with require lines in braces. -/
  | union (name : String) (members : List String) (entries : List Entry)
  /-- `prove Model.Variant` -/
  | prove (model variant : String)
  /-- `constraints Name { entries }`, or `constraints Name for Model { entries }` -/
  | constraints (name : String) (model : Option String) (entries : List Entry)
  /-- `protocol Name { entries }` -/
  | protocol (name : String) (entries : List Entry)
  deriving DecidableEq, Repr

/-- **A spec as written**, without comments and white space. -/
abbrev Source : Type := List Block

end KL.Dsl
