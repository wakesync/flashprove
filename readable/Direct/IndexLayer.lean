-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The layer of the index: what is in order, owed and still to be shown. -/
import Direct.Twins.IndexTypes
import Direct.PlanesLaid
import Direct.Oracles
noncomputable section
namespace Readable
open Direct
/-- The stack's good rows hold what is kept. -/
def Stack.V.Indexes [Setting] [Decoding] (z : Stack.V) (kept : List (ℕ × Indexed)) : Prop :=
  z.oracle.code.randomness = 0 ∧ z.limbs = 1 ∧ ∃ a, IndexHolds z.oracle.code.length z.width kept a ∧
    ((∀ row < z.oracle.rows, z.oracle.Good row) → a.Agrees z.oracle.value)
namespace IndexState.V
variable [Setting] (x : IndexState.V) (μ : Meanings) (s : State)
local notation "c" => Setting.parameters.cards
/-- The signs on (card, i). -/
def σ : Values := x.signs.elim 0 (·.2.at μ)
structure Fine : Prop where
  signs : ∀ q ∈ x.signs, Even q.2.key ∧ s.Fixed q.2.key ∧ q.2.shape = [c, period] ∧ q.2.Picks
  stops : ∀ q ∈ x.signs, q.2.Stops [period]
  early : x.signs = none → x.deferred = #[]
  terms : ∀ t ∈ x.deferred, t.A.Fits c ∧ t.a.shape[0]! ≤ 2
def owed : F := (x.deferred.toList.map fun t => t.A.term Setting.string c (x.σ μ) t.a.shape[0]! t.a t.W).sum
def Debts : Prop := x.signs.isSome → SquareToOne c (x.σ μ)
def Laid [Decoding] (o : Oracles.V) : Prop := c ∣ 512 ∧ ∃ z ∈ o.stack[2]?, z.Indexes x.kept ∧
  z.oracle.code.length = 2 ^ 27 ∧ z.oracle.word.id = KL.indexWord ∧ z.oracle.rows ≠ 0
variable {x μ s}
theorem Laid.later [Decoding] {o o' : Oracles.V} (h : x.Laid o)
    (stack : o'.stack.map (fun z => (z.oracle, z.width, z.limbs)) = o.stack.map fun z => (z.oracle, z.width, z.limbs)) : x.Laid o' := by
  obtain ⟨a, z, m, h⟩ := h
  have := congrArg (·[2]?) stack
  simp only [Array.getElem?_map, Option.mem_def.1 m, Option.map_some, Option.map_eq_some_iff, Prod.mk.injEq] at this
  obtain ⟨y, u, b, d, e⟩ := this
  exact ⟨a, y, u, by simpa only [Stack.V.Indexes, b, d, e] using h⟩
theorem stable {μ' : Meanings} {s' : State} (h : x.Fine s) (keeps : ∀ key, Even key → s.Fixed key → s'.Fixed key ∧ μ' key = μ key) :
    x.Fine s' ∧ x.σ μ' = x.σ μ ∧ x.owed μ' = x.owed μ ∧ (x.Debts μ' ↔ x.Debts μ) := by
  have e : x.σ μ' = x.σ μ := by
    unfold σ; cases e : x.signs; · rfl
    simp only [Option.elim, SecretV.at, (keeps _ (h.signs _ e).1 (h.signs _ e).2.1).2]
  exact ⟨{ h with signs q m := let ⟨a, b, d⟩ := h.signs q m; ⟨a, (keeps _ a b).1, d⟩ }, e, by rw [owed, e, owed], by rw [Debts, e, Debts]⟩
end IndexState.V
end Readable
