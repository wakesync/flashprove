-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Prover/Mind modulo the prime of a late claim. -/
import Modular.Logic
noncomputable section
open scoped Classical
namespace Readable.Direct.Mod.Mind
open KL
variable [Setting] (m : Mind) (x : SecretV) (v : Hid → Values)
def set (name : String) (n : ℕ) (v : Hid → Values) : Mind := { m with get := Function.update m.get name (Function.update (m.get name) n v) }
def next : Hid → Values := m.get "next" 0
def secret : ℕ → Hid → Values := m.get "secret"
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
/-- The unknown operands of the next move, by summand and number. -/
def operands (vs : ℕ → ℕ → Hid → Values) : Mind := { m with get := Function.update m.get "operand" (Nat.unpaired vs) }
def operand (n i : ℕ) : Hid → Values := m.get "operand" (n.pair i)
end Readable.Direct.Mod.Mind
