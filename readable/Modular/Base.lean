-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Late claims are read modulo the odd number q, prime or not. -/
import Dyadic.Reading
import Direct.TensorAlgebra
noncomputable section
namespace Readable.Direct.Mod
open KL
/-- The array that holds q, and its number. -/
class Setting extends Direct.Setting where
  (modulus : Values) (number : ℕ)
def Setting.q [Setting] : ℕ := oddPart (Setting.modulus [0])
abbrev F [Setting] : Type := ZMod Setting.q
abbrev late : Prop := True
variable [Setting]
theorem q_odd : Setting.q % 2 = 1 ∧ Setting.q < 2 ^ 126 := by unfold Setting.q oddPart; omega
instance : NeZero Setting.q := ⟨by have := q_odd; omega⟩
instance : Halved F := .of (Setting.q / 2 + 1 : ℕ) <| by
  simpa using congrArg (Nat.cast (R := F)) (show (Setting.q / 2 + 1) * 2 = Setting.q + 1 by have := q_odd; omega)
/-- The luck of the prime. -/
class Large : Prop where large : largePrime Setting.q
instance [h : Large] : IsDomain F := have := Fact.mk h.large.1; inferInstance
def Tagged (ω : World) (n : ℕ) (f : (List ℕ → F) → List ℕ → F) : Prop := ∃ u ∈ ω.tags n, u.mod Setting.q = f
theorem Tagged.mono {ω ω' n f} (h : ω ≤ ω') (g : Tagged ω n f) : Tagged ω' n f := g.imp fun _ => .imp_left (h.2.2.2 _ _)
theorem Tagged.one {ω n f f'} : Tagged ω n f → Tagged ω n f' → f = f' := by
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; cases a.symm.trans b; rfl
abbrev Modest (_ : ℕ) (_ : F) : Prop := True
theorem Modest.int {s : ℕ} {m : ℤ} (_ : |m| ≤ 2 ^ s) : Modest s m := trivial
end Readable.Direct.Mod
