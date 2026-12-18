-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- hash_coins.rs computes the strings of KL.Hash.drawn (see drawn_num and drawn_bytes). Cf. the BLAKE2 reference code (Copyright 2012, Samuel Neves; CC0-1.0) for a part. -/
import FV.Gen.Funs
import FV.Proof.HashLanes
import FV.Proof.TreeKit
open Aeneas Aeneas.Std Result fv Tie FV.ByteIo FV.Blake FV.Simd FV.Hash FV.HashLanes
open FlashProve.Compiler (littleEndian number)
namespace FV.HashCoins

theorem short_half {seed : List UInt8} (h : seed.length = 32) (c : UInt64) (u : UInt8) :
    half (seed ++ littleEndian 8 c.toNat ++ [u]) 0 = ⟨word seed 0, word seed 8, word seed 16, word seed 24, c, .ofNat u.toNat, 0, 0⟩ := by
  have a (o) (le : o ≤ 24) : word (seed ++ littleEndian 8 c.toNat ++ [u]) o = word seed o :=
    word_congr fun j _ => by rw [List.append_assoc, getD_append, if_pos (by omega)]
  have z (o) (le : 41 ≤ o) : word (seed ++ littleEndian 8 c.toNat ++ [u]) o = 0 := word_past (by simpa [h])
  have b : word (seed ++ littleEndian 8 c.toNat ++ [u]) 32 = c := UInt64.toNat_inj.1 <| by
    rw [word_toNat, List.append_assoc, List.drop_left' h, List.take_left' (by simp), number_littleEndian]; exact Nat.mod_eq_of_lt c.toNat_lt
  have t : word (seed ++ littleEndian 8 c.toNat ++ [u]) 40 = .ofNat u.toNat := by
    rw [← UInt64.ofNat_toNat (x := word ..), word_toNat, List.drop_left' (by simp [h])]; rfl
  simp (disch := decide) only [half, Nat.zero_add, b, t, a, z]

variable (seed : Std.Array U8 32#usize)

/-- The hash of seed | c | u. -/
def hashed (u : U8) (c : UInt64) := HashCore.blake2bWide (bytes seed.val ++ littleEndian 8 c.toNat ++ [u8 u])

theorem short_spec {W φ} {I : blake_core.Word W} (S : Sees I φ) (x : W) (u : U8) : hash_coins.short I seed x u ⦃ r => view φ r = hashed seed u (φ x) ⦄ok := by
  simp only [hash_coins.short, lift, bind_tc_ok]
  ob take_word_eq _ _ => _ (ha : _ = word _ 0); ob S.of _ => a ka; ob take_word_eq _ _ => _ (hb : _ = word _ 8); ob S.of _ => b kb
  ob take_word_eq _ _ => _ (hc : _ = word _ 16); ob S.of _ => c kc; ob take_word_eq _ _ => _ (hd : _ = word _ 24); ob S.of _ => d kd
  ob S.of _ => v kv; ob S.of _ => o ko; ob first_sees S => h hh; ob zeros_sees S => z hz
  rw [Array.val_to_slice] at ha hb hc hd
  refine ospec_mono (compress_sees S _ _ _ _ _) fun r e => ?_
  have n : (bytes seed.val ++ littleEndian 8 (φ x).toNat ++ [u8 u]).length = 41 := by simp
  have t : UInt64.ofNat (u8 u).toNat = u64 (UScalar.cast .U64 u) := by rw [u64_eq]; simp
  rw [e, hh, hz, hashed, wide_eq (k := 0) (by omega) (by omega), half_past (o := 128 * 0 + 64) (by omega), short_half (by simp), n, ← ha, ← hb, ← hc, ← hd, t]
  simp only [view, ka, kb, kc, kd, kv, ko]; rfl

/-- The first k lanes of x hold the hashes for the counters c. -/
def Done (c : Std.Array U64 8#usize) (u : U8) (k : ℕ) (x : blake_core.Eight (Std.Array U64 8#usize)) : Prop :=
  ∀ l < k, view (fun a => u64 a.val[l]!) x = hashed seed u (u64 c.val[l]!)

theorem set_spec {c u x h y} {l : Usize} (old : Done seed c u l.val x) (hy : c.val[l.val]? = some y) (new : view u64 h = hashed seed u (u64 y)) :
    hash_coins.set x l h ⦃ r => Done seed c u (l.val + 1) r ⦄ok := by
  have one (a : Std.Array U64 8#usize) (w) : a.update l w ⦃ r => ∀ k : ℕ, r.val[k]! = if k = l.val then w else a.val[k]! ⦄ok :=
    ospec_mono (o_aupdate _ _ _) fun r e k => by have := e.1; rw [e.2]; grind
  unfold hash_coins.set
  iterate 8 ob one _ _ => _ _
  oend; intro k hk
  by_cases e : k = l.val
  · rw [e, List.getElem!_of_getElem? hy, ← new]; simp only [view, *, if_true]
  · rw [← old k (by omega)]; simp only [view, *, if_false]

@[step] theorem wide_spec (counters : simd.V) (u : U8) : hash_coins.wide seed counters u ⦃ r => ∀ l, lanes r l = hashed seed u (counters.lane l) ⦄ok := by
  simp only [hash_coins.wide, Simd.load_eq, bind_tc_ok]
  ob oo (store_spec _) => c hc; ob o_any _ => b -
  refine ospec_bind (P := Done seed c u 8) ?_ fun x hx => (ospec_ok _).2 fun l => by rw [← hc, ← hx l l.2]; simp only [lanes, view, lane_of]
  split
  · refine for_inv (fun k => Done seed c u (2 * k)) (fun _ h => absurd h (Nat.not_lt_zero _)) fun k x _ (top : _ ≤ 4) ih => ?_
    simp only [hash_coins.in_pairs_loop.body, simd.pair, bind_tc_ok]
    for_next lt
    · ob o_mul _ _ => i (hi : _ = 2 * _); ob o_aidx _ _ => y hy; ob o_add _ _ => j (hj : _ = _ + 1); ob o_aidx _ _ => z hz
      ob ospec_forall (fun l => short_spec seed (sees_side l) _ _) => h hh
      ob side_spec _ 0 _ rfl => e he; ob set_spec seed (hi ▸ ih) hy (he.trans (hh 0)) => x hx
      ob o_add _ _ => m (hm : _ = _ + 1); ob side_spec _ 1 _ rfl => f hf; ob set_spec seed (hm ▸ hx) (hm ▸ hj ▸ hz) (hf.trans (hh 1)) => x hx
      exact (ospec_ok _).2 ⟨lt, ‹_›, rfl, by rwa [hm, hi] at hx⟩
    · exact (ospec_ok _).2 (by rwa [show k.val = 4 from le_antisymm top lt] at ih)
  · refine for_inv (Done seed c u) (fun _ h => absurd h (Nat.not_lt_zero _)) fun k x _ (top : _ ≤ 8) ih => ?_
    simp only [hash_coins.singly_loop.body]
    for_next lt
    · ob o_aidx _ _ => y hy; ob short_spec seed sees_word _ _ => h hh; ob set_spec seed ih hy hh => x hx
      exact (ospec_ok _).2 ⟨lt, ‹_›, rfl, hx⟩
    · exact (ospec_ok _).2 (by rwa [show k.val = 8 from le_antisymm top lt] at ih)

@[step] theorem eight_spec (lo : U64) :
    hash_coins.eight seed lo ⦃ r => bytes r.val = strings (bytes seed.val) lo.val 8 ⦄ok := by
  unfold hash_coins.eight
  ob oo (splat_spec _) => a ha; ob oo (load_spec _) => b hb; ob oo (Simd.add_spec _ _) => c hc; ob wide_spec _ _ _ => h hh
  have count (l : Fin 8) : (c.lane l).toNat = (lo.val + l.val) % 2 ^ (8 * 8) := by
    rw [hc, UInt64.toNat_add, ha, toNat_u64, show (b.lane l).toNat = l.val by rw [hb, Array.make_val]; fin_cases l <;> rfl]
  refine ospec_mono (digests_spec _) fun r e => ?_
  rw [e, strings, show List.range' lo.val 8 = (List.finRange 8).map (lo.val + ·.val) from rfl, List.flatMap_map]
  exact List.flatMap_congr fun l _ => by rw [hh, hashed, count, littleEndian_mod, string_standard (by simp), standard, show u8 8#u8 = 8 from rfl]

@[step] theorem string_spec (i : U64) : hash_coins.string seed i ⦃ r => bytes r.val = string (bytes seed.val) i.val ⦄ok := by
  unfold hash_coins.string
  ob short_spec seed sees_word _ _ => h hh
  exact ospec_mono (digest_spec _) fun r e => by rw [e, hh, string_standard (by simp)]; rfl

@[step] theorem strings_spec (lo : U64) (n : Usize) : hash_coins.strings seed lo n ⦃ r => bytes r.val = strings (bytes seed.val) lo.val n.val ⦄ok := by
  simp only [hash_coins.strings, lift, bind_tc_ok]
  ob o_mul _ _ => k -; ob o_div _ _ => g ⟨-, (hg : _ = _ / 8)⟩
  let Inv (n : ℕ) (r : alloc.vec.Vec U8) := bytes r.val = strings (bytes seed.val) lo.val n
  refine ospec_bind (P := Inv (8 * g.val)) (for_inv (fun k => Inv (8 * k)) rfl fun k r _ (top : _ ≤ max 0 _) (ih : _ = _) => ?_) fun v (hv : _ = _) => ?_
  · simp only [hash_coins.eights_loop.body, lift, bind_tc_ok]
    for_next lt
    · ob o_mul _ _ => i (hi : _ = 8 * _); ob o_add _ _ => j hj; ob eight_spec _ _ => x hx; ob TreeKit.o_extend _ _ => t ht
      refine (ospec_ok _).2 ⟨lt, ‹_›, rfl, (?_ : _ = _)⟩
      rw [ht, bytes_append, ih, Array.val_to_slice, hx, hj, hi, cast_val, Nat.mul_succ, strings_add]
    · exact (ospec_ok _).2 ((show k.val = g.val by omega) ▸ ih)
  ob o_mul _ _ => i (hi : _ = 8 * _); ob o_add _ _ => next hn; ob o_rem _ _ => rest ⟨-, (hr : _ = _ % 8)⟩; ob o_any _ => b -
  rw [hi, cast_val] at hn
  rw [show n.val = 8 * g.val + rest.val by omega]
  split
  · refine for_inv (fun k => Inv (8 * g.val + k)) hv fun k r _ (top : _ ≤ max 0 _) (ih : _ = _) => ?_
    simp only [hash_coins.ones_loop.body, lift, bind_tc_ok]
    for_next lt
    · ob o_add _ _ => j hj; ob string_spec _ _ => x hx; ob TreeKit.o_extend _ _ => t ht
      refine (ospec_ok _).2 ⟨lt, ‹_›, rfl, (?_ : _ = _)⟩
      rw [ht, bytes_append, ih, Array.val_to_slice, hx, hj, hn, cast_val, ← Nat.add_assoc _ _ 1, strings_add _ _ _ 1, Nat.add_assoc]; simp [strings]
    · exact (ospec_ok _).2 ((show k.val = rest.val by omega) ▸ ih)
  · unfold hash_coins.few
    ob eight_spec _ _ => x hx; ob o_mul _ _ => m (hm : _ = 32 * _); ob range_spec _ _ => y ⟨-, -, (hy : _ = x.val.take m.val)⟩
    refine ospec_mono (TreeKit.o_extend _ _) fun t ht => ?_
    rw [ht, bytes_append, hv, hy, bytes_take, hx, hn, hm, strings_add, strings_take (n := rest.val) _ _ (by omega) le_rfl, List.take_of_length_le (by simp)]

end FV.HashCoins
