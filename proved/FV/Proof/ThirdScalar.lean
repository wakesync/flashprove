-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- third_scalar.rs: G and L keep the laws of both traits. -/
import FV.Gen.Funs
import FV.Proof.Scalar
import FV.Proof.Halves
open Aeneas Aeneas.Std Result Tie fv
open FV.Nests (Lawful)
namespace FV.Third

noncomputable def lawfulG : Lawful third.G.Insts.FvScalarScalarSumFactorTuple () .G where
  val := g
  total t c _ s := sum t = s + g c
  factor := Windows.Is KL.Gf.T (KL.Gf.T ^ 64)
  clone _ := rfl
  of := of_spec
  entries v := ospec_mono (Value.gs_spec v) fun _ h => by erw [h]; rfl
  plus := plus_spec
  times_plus := times_plus_spec
  begin c := ospec_mono (sum_of_spec c) fun _ e => e.trans (zero_add _).symm
  more h _ a b := ospec_mono (sum_plus_spec _ a b) fun _ e => by rw [e, h]; exact add_right_comm ..
  finish h := ospec_mono (value_spec _) fun _ e => e.trans h
  prepare := factor_spec
  scaled h b c := ospec_bind (scaled_spec h b) fun x e => e ▸ plus_spec x c

theorem log_plus_spec (a c) : third.L.times_plus a ⟨1#u128⟩ c ⦃ r => l r = l a + l c ⦄ok :=
  ospec_mono (log_times_plus_spec _ _ _) fun _ h => by rw [h]; simp [l]
noncomputable def lawfulL : Lawful third.L.Insts.FvScalarScalarLLTuple () .L where
  val := l
  total t c _ s := l t = s + l c
  factor f s := l f = s
  clone _ := rfl
  of _ := (ospec_ok _).2 rfl
  entries v := ospec_mono (Value.ls_spec v) fun _ h => by erw [h]; rfl
  plus := log_plus_spec
  times_plus := log_times_plus_spec
  begin _ := (ospec_ok _).2 (zero_add _).symm
  more h _ a b := ospec_mono (log_times_plus_spec a b _) fun _ e => by rw [e, h]; ring
  finish h := (ospec_ok _).2 h
  prepare _ _ := (ospec_ok _).2 rfl
  scaled h b c := h ▸ log_times_plus_spec _ b c

variable {T S P : Type} {I : scalar.Scalar T S P Unit} {R : Base} (L : Lawful I () R)

theorem times_spec (a b) : third_scalar.times I a b ⦃ r => L.val r = L.val a * L.val b ⦄ok := by
  unfold third_scalar.times
  ob L.of _ => zero h
  exact ospec_mono (L.times_plus _ _ _) fun r e => by rw [e, h.trans R.ofWord_zero, add_zero]

theorem power_spec (a) (e : U128) : third_scalar.power I a e ⦃ r => L.val r = L.val a ^ e.val ⦄ok := by
  unfold third_scalar.power third_scalar.power_loop
  ob L.of _ => one h
  refine loop_inv (fun (r, b, n) => L.val r * L.val b ^ n.val = L.val a ^ e.val) (by simp [h.trans R.ofWord_one]) ?_
  rintro ⟨r, b, n⟩ (inv : L.val r * L.val b ^ n.val = _)
  unfold third_scalar.power_loop.body; dsimp only
  split
  · ob o_rem _ _ => m ⟨-, hm⟩
    replace hm : m.val = n.val % 2 := hm
    refine ospec_bind (P := fun r' => L.val r' = L.val r * L.val b ^ (n.val % 2)) ?_ fun r' hr => ?_
    · split
      · rw [show n.val % 2 = 1 by scalar_tac, pow_one]; exact times_spec L _ _
      · rw [show n.val % 2 = 0 by scalar_tac]; simp
    ob times_spec L _ _ => b' hb
    ob o_div _ _ => n' ⟨-, hn⟩
    replace hn : n'.val = n.val / 2 := hn
    oend; dsimp only; rw [hr, hb, hn, ← pow_two, ← pow_mul, mul_assoc, ← pow_add, Nat.mod_add_div, inv]
  · rw [show n.val = 0 by scalar_tac] at inv; simpa using inv

theorem meansG : Halves.Means third.G.Insts.FvHalvesScalarTuple () .G g := ⟨plus_spec, plus_spec, times_spec lawfulG, power_spec lawfulG⟩
theorem meansL : Halves.Means third.L.Insts.FvHalvesScalarTuple () .L l := ⟨log_plus_spec, minus_spec, times_spec lawfulL, power_spec lawfulL⟩
end FV.Third
