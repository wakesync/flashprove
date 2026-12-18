-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecBranch.lean: a model with its ends, as one branch of a program, and what it owes. -/
import KL.Spec
import KL.Request
namespace KL.Spec
open Ends

structure Branch where
  Format : Tensors → Prop
  onceData : Data
  once : Rules
  data : Data
  tabs : List Tab
  rules : Rules
  claim : (weights : Tensors) → (prompt reply : List ℕ) → Prop
  IsRight : (weights safeguard : Tensors) → (prompt reply : List ℕ) → (verdict : ℕ) → Prop
/-- The world has these numbers of a client or a bit check. -/
def Owns (Z : Terms) (W : World) (own : String → List ℕ → ℤ) : Prop := ∀ key ∈ Z.keys, ∀ l, prime ∣ W ⟨.own, 0, key⟩ l - own key l
/-- **What a branch owes for soundness.** -/
structure Branch.Forced (b : Branch) (Z : Terms) (slots verdicts : ℕ) : Prop where
  format : ∀ W, Based b.onceData W → b.once.Hold W → b.Format W.weights
  one : ∀ t ∈ b.tabs, t.One b.data b.Format
  claim : ∀ W slot prompt reply, slot < slots → (request prompt reply).Valid Z → Owns Z W ((request prompt reply).own Z slot) →
    Based b.data W → b.Format W.weights → b.rules.Hold W → b.claim W.weights prompt reply
  right : ∀ W W' slot prompt reply verdict, slot < slots → verdict < verdicts → (request prompt reply).Valid Z → Owns Z W ((request prompt reply).own Z slot) →
    Owns Z W' (unveilOwn slot verdict) → (∀ n, n.kind ≠ .own → W' n = W n) → Based b.data W → Based b.data W' → b.Format W.weights →
    b.rules.Hold W → b.rules.Hold W' → b.IsRight W.weights W.guard prompt reply verdict
/-- Untrusted: how the planner calls a tensor (the name, and which of those so named), and the runs of its axes that an axis may stand for, such as "part d*". -/
structure Naming where
  name : Nm → Option (String × ℕ) := fun _ => none
  axes : List (Var × String) := []
end KL.Spec
