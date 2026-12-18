-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Listed arrays as the check of a circuit reads them. -/
import Direct.CircuitLaw
import KL.Bridge
namespace Readable
open KL KL.Tape HashCore.F128
/-- Public arrays by number, with shape and entries. -/
abbrev Listed := List (ℕ × List ℕ × Main.Given)
def Listed.constants (data : Listed) : Even.Public := data.foldl (init := {}) fun all (id, shape, x) => match x with
  | .dense l => all.insert id ((Bridge.Datum.dense l).shown (tops shape))
  | .pick l => all.insert id ((Bridge.Datum.pick l).shown (tops shape))
  | _ => all
def Listed.leaves (pub : Even.Public) (i : ℕ) : Option Tape.Leaf := Even.plainData pub [(i, i)] i

variable {τ : Leaves (ZMod p128)} {ρ : Coins (ZMod p128)}
/-- All definitions among the steps hold. -/
def Defined (τ : Leaves (ZMod p128)) (ρ : Coins (ZMod p128)) (steps : List Step) : Prop :=
  ∀ id vs body, .define id vs body ∈ steps → τ id = bodyVal τ ρ vs [] body
theorem Listed.leaves_ok {data : Listed} {files layout}
    (h : ∀ q ∈ data, τ q.1 = fun l => Int.cast ((datumOf files layout q.2.2).val (tops q.2.1) l)) (w i) :
    ∀ q ∈ leaves data.constants i, Leaf.Is (Ex.val w) τ i q := fun q k l fit => by
  have hp : Even.Pub τ data.constants := Even.forall_foldl _ (by simp [Even.Pub]) fun all ⟨id, shape, x⟩ m ih => by
    cases x <;> first | exact ih | exact inserted ih (h _ m)
  generalize data.constants = pub at k hp
  obtain ⟨f, j, u⟩ := Option.bind_eq_some_iff.1 k
  cases (Option.ite_none_left_eq_some.1 u).2
  rw [hp i f (by simpa using j)]
  rcases f with ⟨f, _ | a, _⟩; · exact toZ_cast _
  obtain ⟨x, hx, y, hy, rfl⟩ := (fit _ rfl).two
  simp [Held.val, a.2, hx, hy]
end Readable
