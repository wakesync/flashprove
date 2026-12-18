-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Programs and their meaning. Each instruction defines the next register, as a total function of earlier ones and of some words.
   The proof is an input like any other, and the transcript is a value, so there is no state. -/
import FV.Op.Sum
import FV.Op.Table
import FV.Op.Bits
import FV.Op.View
import FV.Op.Coin
import FV.Op.Step
import FV.Op.Client
import FV.Op.Late
import FV.Op.Far
namespace FV

/-- A group of instructions has its meaning in Op/, its Rust in op_*.rs, and the proof that they agree in Proof/Op*.lean. -/
inductive OpGroup | sum | table | bits | view | coin | step | client | late | far
deriving DecidableEq, Repr, Inhabited, Hashable
noncomputable def OpGroup.eval : OpGroup → (code : ℕ) → List Val → List ℕ → Val
  | .sum => Op.Sum.eval
  | .table => Op.Table.eval
  | .bits => Op.Bits.eval
  | .view => Op.View.eval
  | .coin => Op.Coin.eval
  | .step => Op.Step.eval
  | .client => Op.Client.eval
  | .late => Op.Late.eval
  | .far => Op.Far.eval

/-- Words have to be under 2 ^ 64. -/
structure Instr where
  (group : OpGroup) (code : ℕ) (args : List Reg) (words : List ℕ)
deriving DecidableEq, Repr, Inhabited, Hashable
noncomputable def Instr.eval (i : Instr) (ν : Values) : Val := i.group.eval i.code (i.args.map ν) i.words

/-- The first registers hold the inputs. -/
structure Prog where
  (inputs : ℕ) (code : Array Instr) (outputs : List Reg)
deriving Inhabited
/-- All registers, after these instructions. -/
noncomputable def registers (code : List Instr) (before : List Val) : List Val := code.foldl (fun h i => h ++ [i.eval (h.getD · .none)]) before
noncomputable def Prog.eval (p : Prog) (inputs : List Val) : List Val := p.outputs.map ((registers p.code.toList inputs).getD · .none)
end FV
