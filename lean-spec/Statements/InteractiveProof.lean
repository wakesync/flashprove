-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Oracle
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Leaf rules.** A _leaf rule_ says how the compiler hashes the symbols of an oracle (`LeafRule.hash`). There are three: with salts and the number of a tree, as whole symbols, or in a given number of equal chunks. A rule for whole symbols also says whether the tree has four-leaf nodes (`OracleFormat.InFours`). -/
inductive LeafRule
  | salted (tree : ℕ)
  | whole (fours : Bool)
  | parts (count : ℕ)

/-! **Oracle formats.** An _oracle_ is a list of byte strings (`Bytes`), its _symbols_. Its _oracle format_ consists of the number of its symbols, their length in bytes, and a leaf rule. -/
structure OracleFormat where
  (symbols symbolLength : ℕ)
  rule : LeafRule

/-! **Interactive verifiers.** Let $R$ be a set of results. An _interactive verifier_ $V$ is a tree of moves. Each move is one of the following:

- accept, with a result in $R$;
- reject;
- read a _prover message_, which is a byte string of a given length;
- receive an oracle from the prover, under a given name and in a given oracle format;
- toss a given number of _coins_, which are strings of $32$ bytes, after the prover has done $d$ bits of work;
- query the oracle of a given name at a list of positions.

The first two moves end the interaction. After any other move, an interactive verifier follows, which depends on the prover message, the coins or the symbols found. The number $d$ doesn't affect the interaction. It makes the compiler ask for a proof of work (`Verifier.run`). -/
inductive Verifier (α : Type) : Type
  | accept (result : α)
  | reject
  | message (length : ℕ) (next : Bytes → Verifier α)
  | oracle (name : ℕ) (format : OracleFormat) (next : Verifier α)
  | toss (work count : ℕ) (next : List Bytes → Verifier α)
  | query (name : ℕ) (places : List ℕ)
      (next : List Bytes → Verifier α)

/-! **Prover strategies.** A _prover strategy_ is a tree of moves that answer those of an interactive verifier (`Verifier`). It sends a prover message, sends an oracle, or receives the coins of a toss and goes on with them. It ends with a _success bit_, which says whether the prover regards this proof attempt as successful (`twoAttempts`). -/
inductive Strategy : Type
  | done (kept : Bool)
  | message (bytes : Bytes) (next : Strategy)
  | oracle (symbols : ℕ → Bytes) (next : Strategy)
  | toss (next : List Bytes → Strategy)

end Statements
