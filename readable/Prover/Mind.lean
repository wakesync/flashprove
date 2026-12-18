-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover's steps. At a hint of the text it changes its registers (Mind, in Direct/Hidden), whose entries are functions
of witness and tape. It is a function, not a program: tables, wires, advice and binary rows are any that meet their conditions.
X.V is the meaning of the text's X over the field, which the commands twin and twin_structure define (Direct/Twin). -/
import Direct.Logic
noncomputable section
open scoped Classical
namespace Readable.Direct.Mind
open KL
variable (m : Mind) (x : SecretV) (v : Hid → Values)
/-- What the secrets mean, and the entries of one. -/
def meanings (h : Hid) : Meanings := fun key => m.secret key h
def of (h : Hid) : Values := x.at (m.meanings h)
/-- The next message, or the rows of the next oracle. -/
def say : Mind := m.set "next" 0 v
/-- Entries of secrets are written once. -/
def written (key : ℕ) (l : List ℕ) : Prop := ∀ h, m.get "written" key h l = 1
def write (key : ℕ) (places : List ℕ → Prop) : Mind :=
  (m.set "secret" key fun h l => if places l ∧ ¬m.written key l then v h l else m.secret key h l).set "written" key
    fun _ l => if places l ∨ m.written key l then 1 else 0
/-- Entry i of x reads entry l of the whole. -/
def _root_.Readable.Direct.SecretV.reads (i l : List ℕ) : Prop := InBox i x.shape ∧ x.entry (V.sameAll l) i ≠ 0
/-- An area of a sheet: the entries that x reads take the values v. -/
def fill : Mind := m.write (fun h l => v h (Classical.epsilon (x.reads · l))) x.key fun l => ∃ i, x.reads i l
def rows (id : ℕ) : Hid → Values := m.get "rows" id
/-- The unknown operands of the next move, by summand and number. -/
def operands (vs : ℕ → ℕ → Hid → Values) : Mind := { m with get := Function.update m.get "operand" (Nat.unpaired vs) }
def operand (n i : ℕ) : Hid → Values := m.get "operand" (n.pair i)
/-- The steps of an opening stack their operands, and the move takes them all, with those of the summands beside. -/
def queued (j n i : ℕ) : Hid → Values := m.get "queue" (j.pair (n.pair i))
def queue (q : ℕ → ℕ → ℕ → Hid → Values) : Mind :=
  { m with get := Function.update m.get "queue" (Nat.unpaired fun j => Nat.unpaired (q j)) }
def push (vs : ℕ → ℕ → Hid → Values) : Mind := m.queue fun j => j.casesOn vs m.queued
def beside (n i : ℕ) : Hid → Values := m.get "beside" (n.pair i)
def gathered : List ℕ → ℕ → ℕ → Hid → Values
  | [], n => m.beside n
  | k :: lengths, n => if n < k then m.queued lengths.length n else gathered lengths (n - k)
def gather (lengths : List ℕ) : Mind := (m.operands (m.gathered lengths)).queue (m.queued <| · + lengths.length)
/-- Random numbers, or words, from place first on under a key. -/
def random (narrow : Bool) (key first : ℕ) (h : Hid) (i : ℕ) : F := h.tape (maskCell narrow key (first + i))
/-- The step at the hint of this name, whose values b have this type in the text. -/
macro "at_hint " name:str b:ident " : " t:term " => " step:term : command =>
  `(@[den] theorem $(Lean.mkIdent (.str `hinted name.getString))
    {ω : World} {a : $t} {$b} : den ω a $b → den ω (hint $name a) (V.ghost $step) := fun _ => den_hint)
end Readable.Direct.Mind
