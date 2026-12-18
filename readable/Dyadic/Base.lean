-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Declarations are read in the dyadic numbers. -/
import Dyadic.Reading
import Direct.TensorAlgebra
noncomputable section
namespace Readable.Direct.Dy
abbrev F [Setting] : Type := Dya
abbrev late : Prop := False
/-- A tag stands for the same map in all rings. -/
def note [Setting] (f : (List ℕ → Dya) → List ℕ → Dya) : Note := ⟨Dya.push _ f, f, (Dya.push · f)⟩
def Tagged [Setting] (ω : World) (n : ℕ) (f : (List ℕ → Dya) → List ℕ → Dya) : Prop := note f ∈ ω.tags n
theorem Tagged.mono [Setting] {ω ω' n f} (h : ω ≤ ω') (g : Tagged ω n f) : Tagged ω' n f := h.2.2.2 _ _ g
theorem Tagged.one [Setting] {ω n f f'} (h : Tagged ω n f) (g : Tagged ω n f') : f = f' := congrArg Note.exact (Option.mem_unique h g)
theorem map_sumOn {R S} [CommRing R] [CommRing S] (φ : R →+* S) {l f η} : φ (sumOn l f η) = sumOn l (φ <| f ·) η := by
  induction l generalizing η <;> simp_all [sumOn]
/-- At most 2 ^ s, in units of 2 ^ -s. -/
def Modest (s : ℕ) (x : Dya) : Prop := ∃ m : ℤ, x * 2 ^ s = m ∧ |m| ≤ 2 ^ (2 * s)
theorem Modest.int {s : ℕ} {m : ℤ} (h : |m| ≤ 2 ^ s) : Modest s m :=
  ⟨m * 2 ^ s, by simp, by rw [abs_mul, two_mul, pow_add, abs_pow, abs_two]; gcongr⟩
end Readable.Direct.Dy
