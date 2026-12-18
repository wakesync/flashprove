-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- coin_places.rs against the places of KL.Made.spots and KL.Made.cells. -/
import FV.Gen.Funs
import FV.Proof.CoinLists
import FV.Proof.FieldBytes
open Aeneas Aeneas.Std Result Tie fv FV.CoinLists FV.ByteIo
open FV.FieldBytes (numberAt numberAt_add)
namespace FV.CoinPlaces

theorem small (d : Usize) : d.val < 2 ^ 64 := by
  have := d.hBounds
  rcases System.Platform.numBits_eq with h | h <;> simp only [UScalarTy.numBits, h] at this <;> omega

theorem carried_spec {word rest : U64} {d : Usize} (n : ℕ) (h : rest.val = n % d.val) :
    coin_places.carried word rest d ⦃ r => d.val ≠ 0 ∧ r.val = (word.val + 2 ^ 64 * n) % d.val ⦄ok := by
  unfold coin_places.carried; simp only [lift, bind_tc_ok]
  ob Field.join_spec _ _ => x hx; ob o_rem _ _ => y ⟨ne, hy⟩; oend
  have lt := small d
  have same : (UScalar.cast .U128 d).val = d.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (lt.trans (by decide))
  rw [same] at ne hy
  refine ⟨ne, ?_⟩
  rw [UScalar.cast_val_eq, hy, UScalarTy.numBits, Nat.mod_eq_of_lt (a := _ % _) ((Nat.mod_lt _ (Nat.pos_of_ne_zero ne)).trans lt), hx, h]
  exact ((Nat.mod_modEq n _).mul_left _).add_left _

theorem remainder_spec (l : Slice U8) (j d : Usize) : coin_places.remainder l j d ⦃ r => r.val = numberAt (bytes l.val) (32 * j.val) 32 % d.val ⦄ok := by
  unfold coin_places.remainder
  ob o_mul _ _ => o (ho : _ = 32 * _)
  ob o_add _ _ => p (hp : _ = _ + 24); ob take_word_spec _ _ => w ⟨-, (hw : _ = numberAt ..)⟩; ob carried_spec 0 (Nat.zero_mod _).symm => a ⟨-, ha⟩
  ob o_add _ _ => q (hq : _ = _ + 16); ob take_word_spec _ _ => x ⟨-, (hx : _ = numberAt ..)⟩; ob carried_spec _ ha => b ⟨-, hb⟩
  ob o_add _ _ => s (hs : _ = _ + 8); ob take_word_spec _ _ => y ⟨-, (hy : _ = numberAt ..)⟩; ob carried_spec _ hb => c ⟨-, hc⟩
  ob take_word_spec _ _ => v ⟨-, (hv : _ = numberAt ..)⟩; ob carried_spec _ hc => r ⟨ne, hr⟩; oend
  rw [UScalar.cast_val_eq, hr, Nat.mod_eq_of_lt (a := _ % _) ((Nat.mod_lt _ (Nat.pos_of_ne_zero ne)).trans d.hBounds),
    numberAt_add _ _ 8 24, numberAt_add _ _ 8 16, numberAt_add _ _ 8 8, hv, hy, hx, hw, hp, hq, hs, ho]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul]

variable {l : Slice U8} {t : Usize} {s : ℕ → ℕ}

theorem spots_spec (h : ∀ j < t.val, numberAt (bytes l.val) (32 * j) 32 = s j) (n : Usize) :
    coin_places.spots l t n ⦃ r => Has (·.val) r.val t.val (s · % n.val) ⦄ok :=
  listed_spec _ _ fun j hj => h _ hj ▸ remainder_spec l j n

theorem swap_spec (a b i : Usize) : coin_places.swap a b i ⦃ r => r.val = Equiv.swap a.val b.val i.val ⦄ok := by
  simp only [coin_places.swap, Equiv.swap_apply_def, UScalar.eq_equiv]
  split_ifs <;> oend <;> rfl

theorem swapped_spec {partners : Slice Usize} {m n cell : ℕ} (h : Has (·.val) partners.val m fun q => q + s q % (n - q * cell) / cell) (q : Usize) :
    coin_places.swapped partners q ⦃ r => r.val = KL.cellList n cell s (q.val + 1) q.val ⦄ok := by
  unfold coin_places.swapped
  ob o_add _ _ => k (hk : _ = _ + 1)
  refine loop_inv (fun u => KL.cellList n cell s u.1.val u.2.val = KL.cellList n cell s (q.val + 1) q.val) (by rw [hk]) ?_
  rintro ⟨k, i⟩ e
  unfold coin_places.swapped_loop.body; dsimp only at e ⊢
  split
  · ob o_sub _ _ => j ⟨-, hj⟩; ob o_sidx _ _ => p hp; ob swap_spec _ _ _ => r hr; oend
    rw [show k.val = j.val + 1 by scalar_tac] at e
    exact Eq.trans (by rw [hr, show p.val = _ from h.get hp]; rfl) e
  · oend; rwa [show k.val = 0 by scalar_tac] at e

theorem cells_spec (h : ∀ j < t.val, numberAt (bytes l.val) (32 * j) 32 = s j) (n cell : Usize) :
    coin_places.cells l t n cell ⦃ r => Has (·.val) r.val t.val (KL.cellPlace n.val cell.val s) ⦄ok := by
  unfold coin_places.cells
  refine ospec_bind (listed_spec (·.val) (fun q => s q % (n.val - q * cell.val)) fun q hq => ?_) fun drawn hd => ?_
  · closure; ob o_mul _ _ => a ha; ob o_sub _ _ => d ⟨-, hd⟩
    exact ospec_mono (remainder_spec _ _ _) fun r e => by rw [e, h _ hq, hd, ha]
  rw [← deref_val] at hd
  refine ospec_bind (listed_spec (·.val) (fun q => q + s q % (n.val - q * cell.val) / cell.val) fun q _ => ?_) fun partners hp => ?_
  · closure; ob o_sidx _ _ => a ha; ob o_div _ _ => d ⟨-, hb⟩
    exact ospec_mono (o_add _ _) fun r e => by rw [e, hb, show a.val = _ from hd.get ha]
  rw [← deref_val] at hp
  refine listed_spec _ _ fun q _ => ?_
  closure; ob swapped_spec hp _ => a ha; ob o_mul _ _ => b hb; ob o_sidx _ _ => c hc; ob o_rem _ _ => d ⟨-, he⟩
  exact ospec_mono (o_add _ _) fun r e => by rw [e, hb, ha, he, show c.val = _ from hd.get hc]; rfl
end FV.CoinPlaces
