-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- hash.rs, on blake_ref.rs, computes KL.Hash.blake. Cf. the BLAKE2 reference code (Copyright 2012, Samuel Neves; CC0-1.0) for a part. -/
import FV.Gen.Funs
import FV.Proof.ByteIo
import FV.Proof.BlakeCore
import FV.Proof.HashMath
open Aeneas Aeneas.Std Result fv Tie FV.ByteIo FV.Blake FV.Simd
open FlashProve.Compiler (littleEndian number tagged lastNumber)
namespace FV.Hash

theorem take_word_eq (x : Slice U8) (o : Usize) : byte_io.take_word x o ⦃ r => u64 r = word (bytes x.val) o.val ⦄ok :=
  ospec_mono (take_word_spec x o) fun _ h => UInt64.toNat_inj.1 (by rw [word_toNat]; exact h.2)

theorem min_spec (x y : Usize) : core.cmp.Ord.min.trait_default core.cmp.OrdUsize x y ⦃ r => r.val = min x.val y.val ⦄ok :=
  ospec_mono (oo (core.cmp.Ord.min.trait_default_Usize.spec x y)) fun _ h => by simp [h]

theorem cast_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (x.bv.isLt.trans_le (Nat.pow_le_pow_right two_pos (by rcases System.Platform.numBits_eq with h | h <;> simp [h])))

/-- put on an array. -/
theorem put_array {n : Usize} (a : Std.Array U8 n) (o : Usize) (x : Slice U8) : byte_io.put a.to_slice o x ⦃ r => o.val + x.val.length ≤ n.val ∧
    bytes (a.from_slice r).val = (bytes a.val).take o.val ++ bytes x.val ++ (bytes a.val).drop (o.val + x.val.length) ⦄ok :=
  ospec_mono (put_spec _ _ _) fun r ⟨h, e⟩ => by
    simp only [Array.val_to_slice, a.property] at h e
    rw [Array.from_slice_val _ _ (by simp [e]; omega), e]; simpa

/-- put on an array that is filled from the left. -/
theorem put_next {n : Usize} (a : Std.Array U8 n) (o : Usize) (x : Slice U8) : byte_io.put a.to_slice o x ⦃ r =>
    ∀ k, k = o.val + x.val.length → (bytes (a.from_slice r).val).take k = (bytes a.val).take o.val ++ bytes x.val ⦄ok :=
  ospec_mono (put_array _ _ _) fun r ⟨h, e⟩ k hk => by rw [e, List.take_left' (by simp; omega)]

theorem words_spec (x : Slice U8) (o : Usize) : blake_ref.words x o ⦃ r => view u64 r = half (bytes x.val) o.val ⦄ok := by
  unfold blake_ref.words
  ob take_word_eq _ _ => _ _
  iterate 7 ob o_add _ _ => _ _; ob take_word_eq _ _ => _ _
  oend
  simp only [view, half, *]; rfl

theorem block_spec (h x length mark) : blake_ref.block h x length mark ⦃ r =>
    view u64 r = F (view u64 h) (half (bytes x.val) 0) (half (bytes x.val) 64) (.ofNat length.val) (u64 mark) ⦄ok := by
  unfold blake_ref.block
  ob o_assert _ => _ -; ob words_spec _ _ => a ha; ob words_spec _ _ => b hb
  exact ospec_mono (compress_sees sees_word _ _ _ _ _) fun r e => by rw [e, ha, hb, u64_eq length]; rfl

/-! ## Taking bytes -/

/-- As Holds, but the last block may have been compressed already, so more bytes must follow. -/
structure Partly (s : blake_ref.State) (l : List UInt8) : Prop where
  length : l.length = s.t0.val + s.buflen.val
  done : s.t0.val % 128 = 0
  fill : s.buflen.val ≤ 128
  h : view u64 s.h = chain l (s.t0.val / 128)
  buffer : ∀ j, (bytes s.buf.val).getD j 0 = l.getD (s.t0.val + j) 0

/-- The hasher has taken these bytes. -/
def Holds (s : hash.Hasher) (l : List UInt8) : Prop := Partly s.s l ∧ (s.s.buflen.val = 0 → s.s.t0.val = 0)

theorem getD_repeat (n j) : (bytes (Array.repeat n 0#u8).val).getD j 0 = 0 := by rw [Array.repeat_val, bytes_replicate, u8_zero, getD_zeros]

@[step] theorem new_spec : hash.Hasher.new ⦃ s => Holds s [] ⦄ok := by
  simp only [hash.Hasher.new, blake_ref.init, bind_assoc, bind_tc_ok]
  ob first_spec => h e
  exact (ospec_ok _).2 ⟨⟨rfl, rfl, by simp, by simpa [chain] using e, getD_repeat _⟩, fun _ => rfl⟩

theorem chain_next {l x : List UInt8} {d} (hd : d % 128 = 0) (hx : ∀ j < 128, x.getD j 0 = l.getD (d + j) 0) :
    F (chain l (d / 128)) (half x 0) (half x 64) (.ofNat (d + 128)) 0 = chain l ((d + 128) / 128) := by
  rw [show (d + 128) / 128 = d / 128 + 1 by omega, chain, show 128 * (d / 128) = d by omega,
    half_congr (o := 0) (b := l) (p := d) fun j _ => by rw [hx _ (by omega), Nat.zero_add],
    half_congr (o := 64) (b := l) (p := d + 64) fun j _ => by rw [hx _ (by omega), Nat.add_assoc]]

theorem Partly.longer {s l} (p : Partly s l) (x) : view u64 s.h = chain (l ++ x) (s.t0.val / 128) :=
  p.h.trans (chain_congr fun i _ => by rw [getD_append, if_pos (by have := p.length; omega)])

theorem keep_spec {s l} (p : Partly s l) (x : Slice U8) :
    blake_ref.keep s x ⦃ t => Partly t (l ++ bytes x.val) ∧ t.buflen.val = s.buflen.val + x.val.length ∧ t.t0 = s.t0 ⦄ok := by
  unfold blake_ref.keep
  simp only [lift, Array.to_slice_mut, bind_tc_ok, uncurry_apply_pair]
  have hl := p.length
  ob put_array _ _ _ => b ⟨(room : _ ≤ 128), hb⟩; ob o_add _ _ => f (hf : _ = _ + x.val.length)
  refine (ospec_ok _).2 ⟨⟨by simp; omega, p.done, by simp only; omega, p.longer _, fun j => ?_⟩, hf, rfl⟩
  simp only [hb, getD_append, getD_take, getD_drop, p.buffer, List.length_append, List.length_take, bytes_length, hl,
    show min s.buflen.val s.buf.val.length = s.buflen.val by simp; omega]
  split_ifs <;> first | rfl | omega | exact getD_past (by omega) | (congr 1; omega) | (rw [getD_past (by omega), getD_past (by simp; omega)])

theorem flush_spec {s l} (p : Partly s l) (full : s.buflen.val = 128) : blake_ref.flush s ⦃ t => Partly t l ∧ t.buflen.val = 0 ⦄ok := by
  simp only [blake_ref.flush, lift, bind_tc_ok]
  have := p.length; have := p.done
  ob o_add _ _ => d (hd : _ = _ + 128); ob block_spec _ _ _ _ => h e
  refine (ospec_ok _).2 ⟨⟨by simp; omega, by simp only; omega, by simp, ?_, fun j => ?_⟩, by simp⟩
  · simp only [e, p.h, hd, Array.val_to_slice]; exact chain_next p.done fun j _ => p.buffer j
  · rw [getD_repeat, getD_past (by simp only; omega)]

theorem in_place_spec {s l} (p : Partly s l) (empty : s.buflen.val = 0) (x : Slice U8) (whole : x.val.length = 128) :
    blake_ref.in_place s x ⦃ t => Partly t (l ++ bytes x.val) ∧ t.buflen.val = 0 ⦄ok := by
  unfold blake_ref.in_place
  have := p.length; have := p.done
  ob o_add _ _ => d (hd : _ = _ + 128); ob block_spec _ _ _ _ => h e
  refine (ospec_ok _).2 ⟨⟨by simp; omega, by simp only; omega, p.fill, ?_, fun j => ?_⟩, empty⟩
  · simp only [e, p.longer (bytes x.val), hd]
    exact chain_next p.done fun j _ => by rw [getD_append, if_neg (by omega)]; congr 1; omega
  · rw [p.buffer, getD_past (by omega), getD_past (by simp; omega)]

theorem blocks_spec {s l} (p : Partly s l) (x : Slice U8) (fill : Usize) (fills : s.buflen.val + fill.val = 128) (more : fill.val < x.val.length) :
    blake_ref.blocks s x fill ⦃ r => Partly r.2 (l ++ (bytes x.val).take r.1.val) ∧ r.1.val < x.val.length ⦄ok := by
  unfold blake_ref.blocks
  ob o_srange' _ _ => y ⟨-, -, (hy : _ = x.val.take fill.val)⟩
  ob keep_spec p y => t ⟨q, full, -⟩
  ob flush_spec q (by rw [full, hy, List.length_take]; omega) => u ⟨q, empty⟩
  rw [hy, bytes_take] at q
  refine loop_inv (fun r : blake_ref.State × Usize => Partly r.1 (l ++ (bytes x.val).take r.2.val) ∧ r.1.buflen.val = 0 ∧ r.2.val < x.val.length) ⟨q, empty, more⟩ ?_
  rintro ⟨v, o⟩ ⟨q, empty, lt⟩
  simp only [blake_ref.blocks_loop.body] at q empty lt ⊢
  ob o_sub _ _ => i ⟨-, (hi : _ = x.val.length - _)⟩
  split; swap; exact (ospec_ok _).2 ⟨q, lt⟩
  have : 128 < i.val := by scalar_tac
  ob o_add _ _ => j (hj : _ = _ + 128); ob o_srange' _ _ => z ⟨-, -, hz⟩
  simp only [hj, Nat.add_sub_cancel_left] at hz
  ob in_place_spec q empty z (by simp [hz]; omega) => w ⟨q, empty⟩
  simp only [hz, bytes_take, bytes_drop, List.append_assoc, ← List.take_add, ← hj] at q
  exact (ospec_ok _).2 ⟨q, empty, by simp only; omega⟩

@[step] theorem update_spec (s : hash.Hasher) (x : Slice U8) :
    hash.Hasher.update s x ⦃ t => ∀ l, Holds s l → Holds t (l ++ bytes x.val) ⦄ok := by
  intro t e l ⟨p, last⟩
  revert t; show ospec _ _
  refine ospec_bind (P := fun t => Holds ⟨t⟩ (l ++ bytes x.val)) ?_ fun _ h => (ospec_ok _).2 h
  unfold blake_ref.update
  ob o_sub _ _ => fill ⟨(_ : _ ≤ 128), (hf : _ = 128 - _)⟩
  split
  · ob blocks_spec p x fill (by omega) (by scalar_tac) => ⟨o, u⟩ ⟨q, lt⟩
    ob o_srange' _ _ => y ⟨-, -, hy⟩
    rw [List.take_of_length_le (by simp)] at hy
    refine ospec_mono (keep_spec q y) fun v ⟨r, n, _⟩ => ⟨?_, fun zero => ?_⟩
    · simpa only [hy, bytes_drop, List.append_assoc, List.take_append_drop] using r
    · simp only [hy, List.length_drop] at n lt zero; omega
  · exact ospec_mono (keep_spec p x) fun v ⟨r, n, same⟩ => ⟨r, fun zero => by simp only [same] at zero ⊢; omega⟩

@[step] theorem tag_spec (s : hash.Hasher) (u : U8) : hash.Hasher.tag s u ⦃ t => ∀ l, Holds s l → Holds t (tagged u.val l) ⦄ok := by
  unfold hash.Hasher.tag
  simp only [lift, bind_tc_ok]
  ob o_rem _ _ => i ⟨-, (hi : _ = _ % 2)⟩
  have e : u.val.toUInt8 = u8 u := UInt8.ofNat_toNat (x := u8 u)
  split <;> refine ospec_mono (update_spec _ _) fun t ht l h => ?_ <;> have := h.1.length <;> have := h.1.done <;> have k := ht l h
  · rw [tagged, if_pos (by scalar_tac), e]; simpa using k
  · rw [tagged, if_neg (by scalar_tac), show (u.val + 128).toUInt8 = u.val.toUInt8 + 128 from UInt8.ofNat_add .., e]
    rw [Array.val_to_slice, Array.make_val] at k; exact k

/-! ## The digest -/

theorem digest_spec (c) : blake_ref.digest c ⦃ r => bytes r.val = out (view u64 c) ⦄ok := by
  simp only [blake_ref.digest, lift, Array.to_slice_mut, bind_tc_ok, uncurry_apply_pair]
  ob word_bytes_spec _ => _ a0; ob put_next _ _ _ => _ p0; ob word_bytes_spec _ => _ a1; ob put_next _ _ _ => _ p1
  ob word_bytes_spec _ => _ a2; ob put_next _ _ _ => _ p2; ob word_bytes_spec _ => _ a3; ob put_next _ _ _ => _ p3
  oend
  rw [← List.take_of_length_le (l := bytes _) (i := 32) (by simp), p3 _ (by simp), p2 _ (by simp), p1 _ (by simp), p0 _ (by simp)]
  simp [a0, a1, a2, a3, out, view]

theorem standard_spec {s l} (h : Holds s l) : blake_ref.last s.s ⦃ r => bytes r.val = standard l ⦄ok := by
  unfold blake_ref.last
  simp only [lift, Array.to_slice_mut, bind_tc_ok, uncurry_apply_pair]
  obtain ⟨p, last⟩ := h
  have := p.length; have := p.done; have := p.fill
  ob o_add _ _ => n hn; ob block_spec _ _ _ _ => c hc
  rw [cast_val, ← p.length] at hn
  have e : HashCore.blake2bWide l = view u64 c := by
    rw [wide_eq (k := s.s.t0.val / 128) (hn ▸ n.bv.isLt) (by omega), hc, p.h, hn, Array.val_to_slice, show 128 * (s.s.t0.val / 128) = s.s.t0.val by omega,
      half_congr (o := 0) (b := l) (p := s.s.t0.val) fun j _ => by rw [p.buffer, Nat.zero_add],
      half_congr (o := 64) (b := l) (p := s.s.t0.val + 64) fun j _ => by rw [p.buffer, Nat.add_assoc]]
    rfl
  exact ospec_mono (digest_spec _) fun _ h => by rw [h, standard, e]

@[step] theorem finish_plain_spec (s : hash.Hasher) : hash.Hasher.finish_plain s ⦃ r => ∀ l, Holds s l → bytes r.val = plain l ⦄ok := by
  intro r e l h
  revert r; show ospec _ _
  unfold hash.Hasher.finish_plain
  have := h.1.length; have := h.1.done
  ob o_rem _ _ => i ⟨-, (hi : _ = _ % 2)⟩
  split; swap
  · rw [plain_standard fun c => by have := c.1; scalar_tac]; exact standard_spec h
  ob o_sub _ _ => j ⟨(_ : 1 ≤ _), (hj : _ = _ - 1)⟩; ob o_aidx _ _ => b hb
  have last : l.getD (l.length - 1) 0 = u8 b := by rw [← bytes_getD hb, h.1.buffer]; congr 1; omega
  split; swap
  · rw [plain_standard fun c => ‹¬ _› (u8_inj.1 (last.symm.trans c.2))]; exact standard_spec h
  subst b
  rw [plain_eq, spread_eq, if_pos ⟨by scalar_tac, last⟩]
  simp only [hash.Hasher.moved, lift, bind_tc_ok]
  ob update_spec _ _ => _ h1; ob update_spec _ _ => _ h2
  have k := h2 _ (h1 _ h)
  rw [Array.val_to_slice, Array.val_to_slice, Array.make_val, Array.repeat_val] at k
  exact standard_spec k

theorem passes_spec (state : Slice U8) (v odds : U64) (h : odds.val ∣ 2 ^ 64) :
    hash.passes state v odds ⦃ r => r = true ↔ Passes (bytes state.val) odds.val v.val ⦄ok := by
  simp only [hash.passes, lift, bind_tc_ok]
  ob new_spec => _ h0; ob update_spec _ _ => _ h1; ob word_bytes_spec _ => _ hv; ob update_spec _ _ => _ h2; ob update_spec _ _ => _ h3
  ob finish_plain_spec _ => d hd; ob take_word_spec _ _ => w ⟨-, hw⟩; ob o_rem _ _ => r ⟨-, hr⟩
  replace hd := hd _ (h3 _ (h2 _ (h1 _ h0)))
  simp only [Array.val_to_slice, Array.make_val, hv] at hd hw
  replace hw : w.val = number (bytes d.val) % 2 ^ 64 := hw.trans (Quick.Run.ofLE_take _ 8)
  rw [hw, Nat.mod_mod_of_dvd _ h, hd] at hr
  oend
  rw [decide_eq_true_iff, UScalar.eq_equiv, hr]; rfl

theorem none_passes_spec (state : Slice U8) (last odds : U64) (h : odds.val ∣ 2 ^ 64) :
    hash.none_passes state last odds ⦃ r => r = true ↔ ∀ c < last.val, ¬ Passes (bytes state.val) odds.val c ⦄ok := by
  refine loop_inv (fun v : U64 => ∀ c < v.val, ¬ Passes (bytes state.val) odds.val c) (by simp) fun v ih => ?_
  simp only [hash.none_passes_loop.body]
  split; swap
  · exact (ospec_ok _).2 (iff_of_true rfl fun c _ => ih c (by scalar_tac))
  ob passes_spec _ _ _ h => b hb
  split
  · exact (ospec_ok _).2 (iff_of_false (by simp) fun no => no v.val (by scalar_tac) (hb.1 ‹_›))
  ob o_add _ _ => w (hw : _ = _ + 1)
  exact (ospec_ok _).2 fun c lt => (show c < v.val ∨ c = v.val by omega).elim (ih c) fun e => e ▸ mt hb.2 ‹_›

theorem ends_search_spec (state : Slice U8) (v : U64) : hash.ends_search state v ⦃ r => r = true ↔ EndsSearch (bytes state.val) v.val ⦄ok := by
  have power (k : U32) : (1#u64 <<< k) ⦃ r => r.val = 2 ^ k.val ⦄ok := ospec_mono (o_shl _ _) fun r ⟨lt, e⟩ => by
    rw [e, show (1#u64).val = 1 from rfl, Nat.one_shiftLeft, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right one_lt_two lt)]
  refine loop_inv (fun k : U32 => 1 ≤ k.val ∧ ∀ b, 1 ≤ b → b < k.val → v.val ≠ lastNumber b) ⟨le_rfl, fun b h (_ : b < 1) => by omega⟩ fun k ⟨pos, ih⟩ => ?_
  simp only [hash.ends_search_loop.body]
  split; swap
  · exact (ospec_ok _).2 (iff_of_false (by simp) fun ⟨b, h1, h2, e, _⟩ => ih b h1 (by scalar_tac) e)
  have le : k.val ≤ 32 := by scalar_tac
  ob o_add _ _ => i (hi : _ = _ + 9); ob power _ => p hp; ob o_sub _ _ => q ⟨-, hq⟩
  replace hq : q.val = lastNumber k.val := by rw [hq, hp, hi]; rfl
  split
  · subst v
    ob power _ => odds ho; ob none_passes_spec _ _ _ (ho ▸ pow_dvd_pow 2 (by omega)) => r hr
    refine (ospec_ok _).2 (hr.trans (ho ▸ ⟨fun no => ⟨_, pos, le, hq, no⟩, fun ⟨b, _, _, e, no⟩ => ?_⟩))
    have := Nat.two_pow_pos (b + 9); have := Nat.two_pow_pos (k.val + 9)
    have : k.val + 9 = b + 9 := Nat.pow_right_injective le_rfl (show 2 ^ _ = 2 ^ _ by unfold lastNumber at e hq; omega)
    rwa [show k.val = b by omega]
  · ob o_add _ _ => j (hj : _ = _ + 1)
    refine (ospec_ok _).2 ⟨by omega, fun b h1 lt => (show b < k.val ∨ b = k.val by omega).elim (ih b h1) fun e c => ?_⟩
    exact ‹¬ _› (UScalar.eq_of_val_eq (by rw [c, e, hq]))

@[step] theorem finish_spec (s : hash.Hasher) : hash.Hasher.finish s ⦃ r => ∀ l, Holds s l → bytes r.val = H l ⦄ok := by
  intro r e l h
  revert r; show ospec _ _
  have usual (e : H l = plain l) : hash.Hasher.finish_plain s ⦃ r => bytes r.val = H l ⦄ok := ospec_mono (finish_plain_spec s) fun r k => e ▸ k l h
  simp only [hash.Hasher.finish, lift, bind_tc_ok]
  have := h.1.length; have := h.1.done
  split; swap; exact usual (H_plain fun c => by have := c.1; scalar_tac)
  split; swap; exact usual (H_plain fun c => by have := c.1; scalar_tac)
  have hl : l.length = 41 := by scalar_tac
  have buffer (j) : (bytes s.s.buf.val).getD j 0 = l.getD j 0 := by rw [h.1.buffer, show s.s.t0.val = 0 by scalar_tac, Nat.zero_add]
  ob o_aidx _ _ => b hb
  have last : l.getD 40 0 = u8 b := (buffer 40).symm.trans (bytes_getD hb)
  split; swap; exact usual (H_plain_of_bytes fun c => ‹¬ _› (u8_inj.1 (last.symm.trans c.2.2)))
  subst b
  ob range_spec _ _ => state ⟨-, -, (hs : _ = s.s.buf.val.take 32)⟩; ob take_word_spec _ _ => v ⟨-, hv⟩; ob ends_search_spec _ _ => c hc
  replace hs : bytes state.val = l.take 32 := by
    rw [hs, bytes_take]; exact ext_getD (by simp [hl]) fun j _ => by rw [getD_take, getD_take, buffer]
  replace hv : v.val = number ((l.drop 32).take 8) := by
    rw [hv, ← word_toNat, ← word_toNat, Array.val_to_slice, word_congr fun j _ => buffer _]; rfl
  have e : l = bytes state.val ++ littleEndian 8 v.val ++ [44] := by rw [hs, hv, ← show _ = (44 : UInt8) from last]; exact parts41 hl
  have n : (bytes state.val).length = 32 := by rw [hs]; simp [hl]
  split
  · oend; rw [e, H_of_ends n (hc.1 ‹_›), Array.repeat_val]; rfl
  · exact usual (by rw [e]; exact H_of_not_ends n v.bv.isLt (mt hc.2 ‹_›))

@[step] theorem blake_spec (x : Slice U8) : hash.blake x ⦃ r => bytes r.val = H (bytes x.val) ⦄ok := by
  unfold hash.blake
  ob new_spec => _ h0; ob update_spec _ _ => _ h1
  exact ospec_mono (finish_spec _) fun _ h => h _ (h1 _ h0)

@[step] theorem plain_spec (x : Slice U8) : hash.plain x ⦃ r => bytes r.val = plain (bytes x.val) ⦄ok := by
  unfold hash.plain
  ob new_spec => _ h0; ob update_spec _ _ => _ h1
  exact ospec_mono (finish_plain_spec _) fun _ h => h _ (h1 _ h0)

@[step] theorem tagged_spec (x : Slice U8) (u : U8) : hash.tagged x u ⦃ r => bytes r.val = H (tagged u.val (bytes x.val)) ⦄ok := by
  unfold hash.tagged
  ob new_spec => _ h0; ob update_spec _ _ => _ h1; ob tag_spec _ _ => _ h2
  exact ospec_mono (finish_spec _) fun _ h => h _ (h2 _ (h1 _ h0))

attribute [irreducible] Holds
end FV.Hash
