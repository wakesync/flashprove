-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bits.AtOnce
import Proofs.Bits.Late
import Proofs.Bits.Lifts
import Proofs.Bits.Serves

/-! The steps to services with bits, in the forms that the theorems use. -/

set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Bits
open Statements Proofs.Serves

theorem copy_price {k : ℕ} (few : k ≤ 2 ^ 15) : bitsError k ≤ 1 / 2 ^ 151 := by
  rw [bitsError]; grw [show (k : ℝ≥0∞) ≤ (2 ^ 15 : ℕ) from Nat.cast_le.2 few]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_natCast, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]; norm_num

theorem with_keys {e d ε b b' : ℝ≥0∞} (le : e + d ≤ ε) (le' : b ≤ b') (p) : e + p + d + b ≤ ε + b' + p := by
  rw [add_right_comm e p d, add_right_comm _ p b]; gcongr

theorem turns_room (t : StepCount) : (t : ℕ) ≤ 2 ^ 64 := t.2.2.trans (by norm_num)

theorem few_turns {M : Type} {admits : M → List ClientRequest → Prop} (few : ∀ p l, admits p l → l.length ≤ 2 ^ 32) :
    ∀ (m : Option M) (l : List ClientRequest), m.elim (l = []) (admits · l) → l.length ≤ 2 ^ 32
  | none, _, e => by cases e; exact Nat.zero_le _
  | some p, l, a => few p l a

theorem leak_pure {M A : Type} {leak : Batch M → PMF (A × List ℕ)} (Taken) (e : ∃ a : Batch M → _, ∀ x, leak x = PMF.pure (a x)) :
    ∃ (a : Batch M → _) (b : Batch M → _), ∀ x, leakBySlot Taken leak x = PMF.pure (a x, b x) :=
  let ⟨_, e⟩ := e; ⟨_, _, fun x => (congrArg (PMF.map _) (e x)).trans (PMF.pure_map ..)⟩

end Proofs.Bits
