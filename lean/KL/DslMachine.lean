-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslMachine.lean: the numbers of a program in one of the prover's formats. -/
import KL.CardsTold
namespace KL.Dsl
open StatementLanguage (Architecture FormatKind Rule)
open KL.Says
/-- **Numbers in a format**: of a lone architecture or a frame (worded: the same, no words are fixed), or of a class. -/
inductive Machine
  | stock (numbers : Numbers)
  | worded (fixes : Fix.Fixes) (numbers : Numbers)
  | ofClass (numbers : Menu.Numbers)
def Bears (F : Fix.Fixes) (_ : Numbers) : Prop := F.idle
namespace Machine
def kind : Machine → FormatKind | stock N | worded _ N => N.kind | ofClass _ => .integers
/-- **The function** from tokens to logits, probed rows and saturations: the interpreter of the statement language on the program, with the format's rules. -/
def meaning (program : Architecture) : Machine → Meant
  | stock N => N.meaning program | worded F N => N.meaning (F.plain program) | ofClass N => Menu.meaning program N
/-- The format has rules for the program, marks are bits and, outside classes, tables of positions are those of the words on so many rows. Curves aren't held (Numbers.Near). Tokens that aren't used lie 32 nats under. -/
def Lawful (machine : Machine) (program : Architecture) (rows : ℕ) : Prop :=
  (Rule.AllHold program.rules ∧ rows ≤ program.context ∧ Barred (machine.meaning program) rows) ∧ match machine with
  | stock N => N.supports program ∧ N.Lawful program rows
  | worded F N => N.supports (F.plain program) ∧ N.Lawful (F.plain program) rows ∧ F.Follows program N ∧ Bears F N
  | ofClass N => Menu.supports N program ∧ N.Lawful program rows
end Machine
theorem fixes_bear {X : Further} {T L text read v w} (_ : X.states T L text) (_ : (X.meaning T L).Format v) (_ : read ∈ (programs T L text)[L.branch v]?) :
    Bears (X.fixesAt (L.branch v)) (read w).2 := rfl
end KL.Dsl
