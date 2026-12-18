-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Not claimed. Face/DerivedSeedsRules.lean: a made-up derivation for any service and a layout for roots of any length. Definitions; cards: Face/Final/DerivedSeedsLaw. They are no program's.
-/
import Face.DerivedSeeds

set_option autoImplicit false
noncomputable section

namespace VerifiableInference

/-- How many digests a draw reads: one where the range divides 2^256, else 256 bits to spare and a few more late in life. -/
def digestsFor (bound age : ℕ) : ℕ := if bound + 1 ∣ 2 ^ 256 then 1 else Nat.clog (2 ^ 256) ((bound + 1) * ((age + 1) * (age + 2))) + 1

/-- The label in unary, a bit for the parent's length, the parent, the rest. -/
def SeedLayout.plain (rootBits : ℕ) : SeedLayout where
  Label := ℕ
  rootBits := rootBits
  input seed label rest := List.replicate label true ++ false :: decide (seed.length = 256) :: (seed ++ rest)
  tells s l x s' l' x' fit fit' same := by
    obtain rfl : l = l' := by simpa using congrArg (fun bits => (bits.takeWhile id).length) same
    obtain ⟨long, rest⟩ := List.cons.inj (List.cons.inj (List.append_cancel_left same)).2
    simp only [List.mem_cons, List.not_mem_nil, or_false, decide_eq_decide] at fit fit' long
    exact ⟨(List.append_inj rest (by omega)).1, rfl⟩
  number count := (Equiv.arrowCongr (.refl _) ((Equiv.arrowCongr (.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv)).trans finFunctionFinEquiv

variable (layout : SeedLayout) (name : ℕ ↪ layout.Label) (Call : Type)

/-- So many leaves under one parent, named by numbers from first on. -/
def leavesUnder (parent first count : ℕ) : List (SeedNode layout.Label) := (List.range count).map fun i => ⟨parent, name (first + i), fun _ => []⟩

/-- **A chain from one root**: each draw hashes a new inner node from the last one, with the root beside it, and reads its leaves; a node is named by its number. -/
def Derivation.chain : Derivation Call := { layout with
  recipe := fun notes bound => let steps := notes.filterMap (·.step)
    let link (last made : ℕ) := SeedRecipe.inner ⟨last, name made, (·.headD [])⟩ (.read (leavesUnder layout name (last + 1) (made + 1) (digestsFor bound notes.length)))
    if steps = [] then .root (link 0 1) else link (steps.countP (·.isInner)) steps.length }

end VerifiableInference
