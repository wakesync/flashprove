-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- coin_prime.rs computes KL.lateCoin and KL.primeFrom. -/
import FV.Gen.Funs
import FV.Proof.CoinLists
import FV.Proof.Residue
import FV.Proof.FieldBytes
import FV.Proof.HashCoins
import KL.Prime
open Aeneas Aeneas.Std Result Tie fv FV.ByteIo FV.CoinLists
open FV.FieldBytes (numberAt numberAt_add take_128_spec)
open FV.Residue (Valid res)
open FlashProve.Compiler (number)
namespace FV.CoinPrime

theorem late_coin_spec (s : Slice U8) (j : Usize) :
    coin_prime.late_coin s j ⦃ r => Field.z r = KL.lateCoin (numberAt (bytes s.val) (32 * j.val) 32) ⦄ok := by
  unfold coin_prime.late_coin
  ob o_mul _ _ => k (hk : _ = 32 * _); ob take_128_spec _ _ => a ⟨-, ha⟩; ob o_rem _ _ => b ⟨-, hb⟩
  ob o_add _ _ => c (hc : _ = 2 + _); oend
  refine congrArg Nat.cast ?_
  rw [KL.lateCoin, numberAt_add _ _ 16 16, ← hk, ← ha, hc, hb, UScalar.ofNatCore_val_eq]; omega

/-! ## Remainders -/

theorem remainder_spec (seed : Std.Array U8 32#usize) (i : U64) (m : U128) :
    coin_prime.remainder seed i m ⦃ r => r.val = number (Hash.string (bytes seed.val) i.val) % m.val ⦄ok := by
  unfold coin_prime.remainder; simp only [lift, bind_tc_ok]
  ob HashCoins.string_spec _ _ => s hs; ob take_128_spec _ _ => low ⟨-, hl⟩; ob take_128_spec _ _ => high ⟨-, hh⟩; ob o_rem _ _ => top ⟨-, ht⟩
  rw [Array.val_to_slice, hs] at hh hl
  have whole : number (Hash.string (bytes seed.val) i.val) = low.val + 2 ^ 128 * high.val := by
    rw [hl, hh]; refine Eq.trans ?_ (numberAt_add _ 0 16 16)
    rw [numberAt, List.drop_zero, List.take_of_length_le (by simp)]
  ob o_any _ => ⟨k, r⟩ -; ob Field.widening_spec _ _ _ => ⟨a, b⟩ (e : a.val + _ * b.val = _); ob o_assert _ => _ tested; oend
  obtain ⟨⟨lt, rfl⟩, rfl⟩ : (r < m ∧ a = low) ∧ b = top := by simpa only [Bool.and_eq_true, decide_eq_true_eq] using tested
  rw [whole, ← Nat.add_mod_mod, ← Nat.mul_mod_mod, Nat.add_mod_mod, ← ht, e, Nat.mul_add_mod', Nat.mod_eq_of_lt lt]

/-! ## The test -/

theorem twos_spec (n : U128) : coin_prime.twos n ⦃ r => r.val = KL.twos n.val ⦄ok := by
  induction hn : n.val using Nat.strong_induction_on generalizing n with | _ k ih
  subst hn
  rw [coin_prime.twos, KL.twos]
  ob o_rem _ _ => a ⟨-, (ha : _ = _ % 2)⟩
  by_cases even : a = 0#u128; swap
  · rw [if_neg even, if_neg (by scalar_tac)]; oend; rfl
  by_cases ne : (n != 0#u128) = true; swap
  · rw [if_pos even, if_neg ne, if_neg (by scalar_tac)]; oend; rfl
  rw [if_pos even, if_pos ne, if_pos (by scalar_tac)]
  ob o_div _ _ => b ⟨-, (hb : _ = _ / 2)⟩; ob ih _ (by scalar_tac) b hb => c hc
  exact hc ▸ o_add _ _

section
variable {m : residue.Modulus} {c : ℕ} (h : Valid m c)
include h

theorem climbs_spec (s : U32) (x : residue.Q) : coin_prime.climbs m s x ⦃ r => r = KL.climbs c s.val (res c x).val ⦄ok := by
  induction hs : s.val generalizing s x <;> rw [coin_prime.climbs, KL.climbs]
  · rw [if_neg (by scalar_tac)]; oend; rfl
  · rename_i n ih
    rw [if_pos (by scalar_tac)]
    ob Residue.value_spec h _ => v hv; ob o_sub _ _ => d ⟨-, (hd : _ = _ - 1)⟩
    rw [h.q] at hd
    split <;> rename_i e <;> rw [UScalar.eq_equiv, hv, hd] at e
    · oend; simp [e]
    · ob o_sub _ _ => t ⟨-, (ht : _ = _ - 1)⟩; ob Residue.times_spec h _ _ => y hy
      exact ospec_mono (ih t y (by omega)) fun r hr => by simp [hr, hy, ZMod.val_mul, e]

theorem products_spec {a b : Slice residue.Q} {n : Usize} {f g} (ha : Has (res c) a.val n.val f) (hb : Has (res c) b.val n.val g) :
    coin_prime.products m a b n ⦃ r => Has (res c) r.deref.val n.val fun k => f k * g k ⦄ok := by
  refine ospec_mono (listed_spec _ _ fun k _ => ?_) fun _ e => deref_val _ ▸ e
  closure; ob o_sidx _ _ => x hx; ob o_sidx _ _ => y hy; exact ha.get hx ▸ hb.get hy ▸ Residue.times_spec h _ _

theorem powers_spec {a : Slice residue.Q} {n : Usize} {f} (ha : Has (res c) a.val n.val f) (e : U128) :
    coin_prime.powers m a n e ⦃ r => Has (res c) r.deref.val n.val (f · ^ e.val) ⦄ok := by
  induction he : e.val using Nat.strong_induction_on generalizing e with | _ k ih
  subst he; rw [coin_prime.powers]; split
  · exact ospec_mono (listed_spec _ _ fun _ _ => ospec_mono (Residue.of_spec h 1#u128) fun _ g => by simp [*]) fun _ e => deref_val _ ▸ e
  ob o_div _ _ => d ⟨-, (hd : _ = _ / 2)⟩; ob ih _ (by scalar_tac) d rfl => root hr; ob products_spec h hr hr => even he; ob o_rem _ _ => b ⟨-, (hb : _ = _ % 2)⟩
  split
  · oend; simpa only [show e.val = d.val + d.val by scalar_tac, pow_add] using he
  · simpa only [show e.val = d.val + d.val + 1 by scalar_tac, pow_add, pow_one] using products_spec h he ha

theorem all_end_spec (s : U32) {x : Slice residue.Q} {k f} (hx : Has (res c) x.val k f) (n : Usize) :
    coin_prime.all_end m s x n ⦃ r => r = (List.range n.val).all fun k => (f k).val == 1 || KL.climbs c s.val (f k).val ⦄ok := by
  induction hn : n.val generalizing n <;> rw [coin_prime.all_end]
  · rw [if_pos (by scalar_tac)]; oend; rfl
  rename_i k ih
  rw [if_neg (by scalar_tac), List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_comm]
  ob o_sub _ _ => i ⟨-, (hi : _ = _ - 1)⟩; ob o_sidx _ _ => y hy
  obtain rfl : k = i.val := by omega
  rw [← hx.get hy]
  refine ospec_bind (P := (· = ((res c y).val == 1 || KL.climbs c s.val (res c y).val))) (ospec_bind (Residue.value_spec h _) fun v hv => ?_) fun yes e => e ▸ ?_
  · split <;> rename_i one <;> rw [UScalar.eq_equiv, hv] at one
    · oend; simp [one]
    · exact ospec_mono (climbs_spec h _ _) fun r hr => by simp [hr, show ¬(res c y).val = 1 from one]
  · cases yes; exacts [(ospec_ok _).2 rfl, ih i rfl]
end

/-! ## The search. x gives the numbers of the seed's strings from first on. -/

variable {seed : Std.Array U8 32#usize} {x : ℕ → ℕ} {first : ℕ} (hx : ∀ j, number (Hash.string (bytes seed.val) (first + j)) = x j)
  {i : U64} {j : ℕ} (hi : i.val = first + j)
include hx hi

theorem all_strong_spec {m c} (h : Valid m c) (n : Usize) : coin_prime.all_strong m seed i n ⦃ r =>
    r = (List.range n.val).all fun k => KL.strong c (1 + x (j + k) % (c - 1)) ⦄ok := by
  unfold coin_prime.all_strong
  ob o_sub _ _ => d ⟨-, (hd : _ = _ - 1)⟩; ob twos_spec _ => s hs
  refine ospec_bind (listed_spec (res c) (fun k => (1 + x (j + k) % (c - 1) : ℕ)) fun k _ => ?_) fun v hv => ?_
  · closure; ob o_add _ _ => a ha; ob o_sub _ _ => d ⟨-, (hd : _ = _ - 1)⟩; ob remainder_spec _ _ _ => r hr; ob o_add _ _ => b (hb : _ = 1 + _)
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (b := 2 ^ UScalarTy.U64.numBits) (Field.ltSize k), hi, add_assoc] at ha
    exact ospec_mono (Residue.of_spec h _) fun _ e => by rw [e, hb, hr, ha, hx, hd, h.q]
  ob o_shr _ _ => e ⟨-, he⟩; ob powers_spec h (deref_val _ ▸ hv) e => w hw
  simpa only [KL.strong, KL.powMod_eq, he, hs, hd, h.q, Nat.shiftRight_eq_div_pow, ← Nat.cast_pow, ZMod.val_natCast] using all_end_spec h s hw n

theorem candidate_spec : coin_prime.candidate seed i ⦃ r => r.val = KL.candidate (x j) ⦄ok := by
  unfold coin_prime.candidate
  ob remainder_spec _ _ _ => r hr; ob o_mul _ _ => a ha
  exact ospec_mono (o_add _ _) fun c hc => by rw [hc, ha, hr, hi, hx]; simp [KL.candidate]

theorem passes_at_spec {c : U128} (hc : c.val = KL.candidate (x j)) : coin_prime.passes_at seed i c ⦃ r => r = KL.passesAt x j ⦄ok := by
  unfold coin_prime.passes_at
  simp only [KL.passesAt, ← hc]
  split
  · ob Residue.new_spec _ => m h
    rw [show (c.val != 2 ^ 125 + 1) = true from bne_iff_ne.2 (by clear hc; scalar_tac), Bool.true_and]
    rw [List.range_succ_eq_map, List.all_cons, List.all_map, coin_prime.tested]
    ob o_add _ _ => a (ha : _ = _ + 1); ob all_strong_spec (j := j + 1) hx (by omega) h _ => yes (hy : _ = (_ && true))
    simp only [Bool.and_true, add_zero] at hy; rw [zero_add, ← hy]; clear hy
    cases yes; exact (ospec_ok _).2 rfl
    refine ospec_bind (o_add _ _) fun b (hb : _ = _ + 2) => ospec_mono (all_strong_spec (j := j + 2) hx (by omega) h _) fun r hr => hr.trans ?_
    simp only [add_assoc, add_comm 2]; rfl
  · oend; rw [show (c.val != 2 ^ 125 + 1) = false from bne_eq_false_iff_eq.2 (by clear hc; scalar_tac), Bool.false_and]

theorem prime_from_spec (left : Usize) : coin_prime.prime_from seed left i ⦃ r => r.val = KL.primeFrom x left.val j ⦄ok := by
  induction hn : left.val generalizing left i j <;> rw [coin_prime.prime_from, KL.primeFrom]
  · rw [if_pos (by scalar_tac)]; oend; rfl
  · rename_i k ih
    rw [if_neg (by scalar_tac)]
    ob candidate_spec hx hi => c hc; ob passes_at_spec hx hi hc => yes hy
    rw [← hy]
    split
    · oend; exact hc
    · ob o_sub _ _ => t ⟨-, (ht : _ = _ - 1)⟩; ob o_add _ _ => next (hn' : _ = _ + 209)
      exact ih (by omega) t (by omega)
end FV.CoinPrime
