-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BroadStream.lean: the stream and the head's input, as the family wide reads them (after MenuIntsSizes). -/
import KL.BroadSizes
namespace KL.Broad
open Finset Function Spec KL.Ints
open Nemotron hiding Row Layer cell line
open Sized (channel)
open Menu (layers)
variable [Reach] {B : Batch} {i : ℕ} {W : World}
attribute [local irreducible] Menu.Mask.live
theorem head_form {x : ℤ} (h : 0 ≤ x ∧ x < 2 ^ 14) : headForm.of x = (sixteenths x + 3) / 8 := by
  simp only [headForm, Menu.Form.of, weigh, weigh_range, zero_add, Nat.reduceAdd, ← bit_div x 2]
  have := spell_bit (x / 2 ^ 2) 12; simp only [spell, zero_add] at this
  rw [this, bit, bit, sixteenths]; omega
variable [Menu.Depth] (c : fits B)
include c
theorem streamed (T : family.Tidy W.weights) (f : family.Format W.weights) (S : family.Streamed B W) (hi : i ≤ layers) (j) {e} (he : Ok e) : let _ := shape j W.weights; let t := (outer i).stream B i
    Bits (t.bits W e) 14 ∧ ((outer i).x B i).val W e = sixteenths (spell (t.bits W e) 0 14) ∧
    (held i "stream/features" (tok B [three, channel])).val W e = codeFinest.feature (if W.weights 0 "live/last" [e channel] = 1 then 512 + 1024 else spell (t.bits W e) 0 14 / 8) (e three) := by
  intro Z t
  have l : e channel ≤ Menu.wide.live W.weights - 1 := he channel
  have := T.width.2; have z := l.trans_lt (shape_ok j W.weights).1
  have k := S i hi _ (he.update (v := Menu.channel) (i := e channel) (Nat.le_of_lt_succ z))
  have b : (Menu.stream B i).bits W (update e Menu.channel (e channel)) = t.bits W e := by ext; simp [Cell.bits, Menu.stream, t, Norm.stream, cell]; rfl
  simp only [b, update_self, if_pos (show e channel < Menu.width W.weights by unfold Menu.width at *; omega), update_other (show three.name ≠ Menu.channel.name by simp)] at k
  refine ⟨k.1, Eq.trans (by simp [Menu.x, Norm.x]; rfl) (k.2.1.trans ?_), Eq.trans (by simp [Menu.features]) (k.2.2.trans ?_)⟩
  · rw [Menu.Form.of, family, weigh_range, sum_congr rfl fun j m => by rw [zero_add, ← k.1.bit_spell (mem_range.1 m), pow_succ', mul_assoc], ← mul_sum, sixteenths, spell]; ring
  · have : e three < 3 := Nat.lt_succ_of_le (he three)
    have p (x : ℤ) (cs) : weigh (bit x) 0 ([0, 0, 0] ++ cs) = weigh (bit (x / 8)) 0 cs := by
      simp only [List.cons_append, List.nil_append, weigh, zero_mul, zero_add]; exact weigh_congr _ fun k _ => by rw [zero_add, ← bit_div]; rfl
    refine Eq.trans (b := let y := (family.features.getD (e three) (0, [])).of (spell (t.bits W e) 0 14); y - W.weights 0 "live/last" [e channel] * y + [48, 48, 56].getD (e three) 0 * W.weights 0 "live/last" [e channel]) rfl ?_
    obtain u | u : W.weights 0 "live/last" [e channel] = 0 ∨ W.weights 0 "live/last" [e channel] = 1 := last_bits c T f _ z
    all_goals simp only [u, zero_mul, one_mul, mul_zero, mul_one, sub_zero, add_zero, sub_self, zero_add, if_true, zero_ne_one, if_false]; generalize e three = f at *; interval_cases f
    iterate 3 exact congrArg (_ + ·) (p ..)
    all_goals decide +kernel
theorem headed : family.Headed B := by
  rintro _ ⟨⟩ L W e - T f - - S he l y
  have b := (S _ le_rfl e he).1; have r := b.spell 0 14
  have v : (headForm.on (Menu.stream B layers)).val W e = headForm.of (spell ((Menu.stream B layers).bits W e) 0 14) := by
    simp only [Menu.Form.on, Menu.Form.of, Ex.val_add, Ex.val_num, Cell.val_form]
    exact congrArg _ (weigh_congr _ fun k hk => by rw [b.bit_spell (n := 14) hk, zero_add])
  have q : (@last rooms).val W e = W.weights 0 "live/last" [e Menu.channel] := by simp [last]; rfl
  simp only [y, family, Menu.alive, l, if_true, update_eq_self, headOf, Ex.val_add, Ex.val_mul, Ex.val_sub, Ex.val_one, Ex.val_ofNat, v, q, head_form r, sixteenths]
  obtain u | u : W.weights 0 "live/last" [e Menu.channel] = 0 ∨ W.weights 0 "live/last" [e Menu.channel] = 1 := last_bits c T f _ (Nat.lt_succ_of_le (he _))
  all_goals simp only [u, if_true, zero_ne_one, if_false, abs_le]; omega
theorem steady : family.Steady := by rintro _ ⟨⟩ w T f k hk; exact last_bits c T f k (Nat.lt_succ_of_le hk)
end KL.Broad
