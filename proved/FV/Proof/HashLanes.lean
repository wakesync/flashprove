-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- hash_lanes.rs, and vectors as bytes. Cf. the BLAKE2 reference code (Copyright 2012, Samuel Neves; CC0-1.0) for a part. -/
import FV.Gen.Funs
import FV.Proof.Hash
open Aeneas Aeneas.Std Result fv Tie FV.ByteIo FV.Blake FV.Simd FV.Hash
open FlashProve.Compiler (littleEndian)
open Run.Blake2b (ChainingValue)
namespace FV.HashLanes

theorem load_bytes_spec (x : Std.Array U8 64#usize) : simd.load_bytes x ⦃ r => ∀ l, r.lane l = word (bytes x.val) (8 * l.val) ⦄ok := by
  simp only [simd.load_bytes, lift, bind_tc_ok]
  iterate 8 (ob take_word_eq _ _ => _ h; rw [Array.val_to_slice] at h)
  oend; intro l; fin_cases l <;> assumption

theorem store_bytes_spec (a : simd.V) :
    simd.store_bytes a ⦃ r => bytes r.val = (List.finRange 8).flatMap fun l => littleEndian 8 (a.lane l).toNat ⦄ok := by
  unfold simd.store_bytes
  ob oo (Simd.store_spec a) => x hx
  refine for_inv (fun k (s : Std.Array U8 64#usize) =>
    bytes (s.val.take (8 * k)) = (List.range k).flatMap fun l => littleEndian 8 (a.lane (.ofNat 8 l)).toNat) rfl ?_
  rintro k s - le done
  have size : s.val.length = 64 := by simp
  unfold simd.store_bytes_loop.body; for_next hk
  · simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
    ob o_mul _ _ => o ho; ob o_aidx _ _ => w hw; ob word_bytes_spec _ => b hb; ob put_spec _ _ _ => r ⟨-, hr⟩; oend
    refine ⟨hk, ‹_›, rfl, ?_⟩
    have under : k.val < 8 := hk
    have lane : a.lane (.ofNat 8 k.val) = u64 w := by rw [← hx, Fin.val_ofNat, Nat.mod_eq_of_lt under, List.getElem!_of_getElem? hw]
    simp only [Array.val_to_slice, ho, UScalar.ofNatCore_val_eq] at hr
    rw [Array.from_slice_val _ _ (by simp [hr]; omega), hr, List.take_left' (by simp; omega), bytes_append, done, hb, List.range_succ,
      List.flatMap_append, List.flatMap_singleton, lane, toNat_u64]
  · oend; rw [show k.val = 8 by scalar_tac, List.take_of_length_le size.le] at done
    dsimp only; rw [done, show List.finRange 8 = (List.range 8).map (.ofNat 8) by decide, List.flatMap_map]

theorem store_bytes_each (a : simd.V) :
    simd.store_bytes a ⦃ r => r.val = (List.range 64).map fun i => ⟨.ofNat 8 ((a.lane (.ofNat 8 (i / 8))).toNat / 256 ^ (i % 8))⟩ ⦄ok := by
  have e (n) : littleEndian 8 n = (List.range 8).map fun i => u8 ⟨.ofNat 8 (n / 256 ^ i)⟩ :=
    List.map_congr_left fun i _ => by rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]; rfl
  have grid (f : Fin 8 → ℕ → UInt8) :
    ((List.range 64).map fun i => f (.ofNat 8 (i / 8)) (i % 8)) = (List.finRange 8).flatMap fun l => (List.range 8).map (f l) := rfl
  refine ospec_mono (store_bytes_spec a) fun r h => bytes_inj.1 (h.trans ?_)
  simp only [e, bytes, List.map_map]
  exact (grid fun l i => u8 ⟨.ofNat 8 ((a.lane l).toNat / 256 ^ i)⟩).symm

def zip (k : ℕ) (a b : simd.V) : simd.V := .of fun l => (bif l.val % 2 == 0 then a else b).lane (.ofNat 8 (k + l.val / 2))

theorem low_eq (a b) : hash_lanes.low a b = ok (zip 0 a b) := by
  simp only [hash_lanes.low, Simd.load_eq, permute2_eq, lane_of, bind_tc_ok, Array.make_val]
  refine congrArg (ok ∘ simd.V.of) (funext fun l => ?_); fin_cases l <;> rfl
theorem high_eq (a b) : hash_lanes.high a b = ok (zip 4 a b) := by
  simp only [hash_lanes.high, Simd.load_eq, permute2_eq, lane_of, bind_tc_ok, Array.make_val]
  refine congrArg (ok ∘ simd.V.of) (funext fun l => ?_); fin_cases l <;> rfl

/-- One vector's words. -/
def row (v : simd.V) : ChainingValue := ⟨v.lane 0, v.lane 1, v.lane 2, v.lane 3, v.lane 4, v.lane 5, v.lane 6, v.lane 7⟩
def entry {α : Type} (e : blake_core.Eight α) : Fin 8 → α
  | 0 => e.w0 | 1 => e.w1 | 2 => e.w2 | 3 => e.w3 | 4 => e.w4 | 5 => e.w5 | 6 => e.w6 | 7 => e.w7

theorem transpose_spec (x) : hash_lanes.transpose x ⦃ r => ∀ l, lanes r l = row (entry x l) ⦄ok := by
  simp only [hash_lanes.transpose, hash_lanes.riffle, low_eq, high_eq, bind_tc_ok, ospec_ok]
  intro l; fin_cases l <;> rfl

theorem digests_spec (h) : hash_lanes.digests h ⦃ r => bytes r.val = (List.finRange 8).flatMap fun l => out (lanes h l) ⦄ok := by
  simp only [hash_lanes.digests, low_eq, high_eq, lift, Array.to_slice_mut, bind_tc_ok, uncurry_apply_pair]
  ob store_bytes_spec _ => _ a0; ob put_next _ _ _ => _ p0; ob store_bytes_spec _ => _ a1; ob put_next _ _ _ => _ p1
  ob store_bytes_spec _ => _ a2; ob put_next _ _ _ => _ p2; ob store_bytes_spec _ => _ a3; ob put_next _ _ _ => _ p3
  oend
  rw [← List.take_of_length_le (l := bytes _) (i := 256) (by simp), p3 _ (by simp), p2 _ (by simp), p1 _ (by simp), p0 _ (by simp)]
  rw [show (0#usize).val = 0 from rfl, List.take_zero]
  simp only [Array.val_to_slice, a0, a1, a2, a3, show List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.flatMap_cons, List.flatMap_nil,
    out, List.append_assoc, List.nil_append, List.append_nil]
  generalize littleEndian 8 = f
  rfl

theorem side_spec (h) (l : Fin 2) (k : Usize) (e : k.val = l.val) : hash_lanes.side h k ⦃ r => view u64 r = view (·.side l) h ⦄ok := by
  have one (x : simd.P) : (Std.Array.make 2#usize [x.a, x.b]).index_usize k ⦃ r => u64 r = x.side l ⦄ok :=
    ospec_mono (o_aidx _ _) fun r hr => by rw [Array.make_val, e] at hr; fin_cases l <;> cases hr <;> rfl
  simp only [hash_lanes.side, simd.both, bind_tc_ok]
  iterate 8 ob one _ => _ _
  oend; simp only [view, *]

theorem paired_spec (a b) (l : Fin 2) : hash_lanes.paired a b ⦃ r => view (·.side l) r = half (bytes (if l = 0 then a else b).val) 0 ⦄ok := by
  simp only [hash_lanes.paired, simd.pair, lift, bind_tc_ok]
  iterate 16 (ob take_word_eq _ _ => _ h; rw [Array.val_to_slice] at h)
  oend; fin_cases l <;> simp [view, simd.P.side, half, *]

theorem two_digests_spec (h) : hash_lanes.two_digests h ⦃ r => bytes r.val = (List.finRange 2).flatMap fun l => out (view (·.side l) h) ⦄ok := by
  unfold hash_lanes.two_digests
  ob side_spec _ 0 _ rfl => a ha; ob side_spec _ 1 _ rfl => b hb
  simp only [Simd.load_eq, bind_tc_ok, Array.make_val]
  refine ospec_mono (store_bytes_spec _) fun r e => ?_
  simp only [e, lane_of, show List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, show List.finRange 2 = [0, 1] from rfl, List.flatMap_cons, List.flatMap_nil,
    ← ha, ← hb, out, List.append_assoc, List.append_nil]
  generalize littleEndian 8 = f
  rfl

end FV.HashLanes
