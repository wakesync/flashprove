-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- noise_run.rs: the noise of one row for a run of 128 tokens, and its sum under weights. Cf. vLLM and Triton (Copyright contributors to the vLLM project; Copyright 2018-2020 Philippe Tillet; Copyright 2020-2022 OpenAI; Apache-2.0, MIT) for a part. -/
import FV.Gen.Funs
import FV.Proof.HashCoins
import FV.Proof.FieldLoop
import KL.RequestFast
open Aeneas Aeneas.Std Result Tie fv Finset FV.Field FV.Simd
open FV.ByteIo (bytes)
open HashCore (le blake2bWide)
open HashCore.Md (hw noiseSlot bitlength)
namespace FV.NoiseRun

/-- The token of the run that a place stands for, and also the place of a token. -/
def token (i : ℕ) : ℕ := 16 * (i / 2 % 8) + 2 * (i / 16 % 8) + i % 2
theorem token_token (v) : token (token v) = v % 128 := by
  rw [show token v = token (v % 128) by
    rw [token, token, show v % 128 % 2 = v % 2 by omega, show v % 128 / 2 % 8 = v / 2 % 8 by omega, show v % 128 / 16 % 8 = v / 16 % 8 by omega]]
  exact (by decide +kernel : ∀ v < 128, token (token v) = v) _ (by omega)
theorem sum_token (g : ℕ → Z) : ∑ i ∈ range 128, g (token i) = ∑ v ∈ range 128, g v :=
  sum_nbij' token token (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) fun _ _ => rfl

/-- The noise of row t at token v, from a table that has the temperature in it. -/
def noise (table : Std.Array U16 65536#usize) (S t v : ℕ) : ℕ := nats table.val (noiseSlot (hw S t v))

theorem hw_eq (S : ℕ) {t b j h : ℕ} (ht : t < 2 ^ 32) (hb : b < 2 ^ 32) (hj : j < 8) (hh : h < 2) {d}
    (hd : d = blake2bWide (le 32 S ++ le 8 (t + 2 ^ 32 * b) ++ [64])) :
    hw S t (16 * b + 2 * j + h) = ([d.h0, d.h1, d.h2, d.h3, d.h4, d.h5, d.h6, d.h7].getD j 0).toNat / 2 ^ (32 * h) % 2 ^ 32 := by
  have both := Quick.Run.le_ofLE (le 4 t ++ le 4 b)
  simp only [Quick.Run.ofLE_append, Quick.Run.ofLE_le, List.length_append, Quick.Run.le_length] at both
  rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hb] at both
  rw [both, ← List.append_assoc, Quick.Nz.wide_key] at hd
  rw [← Quick.Nz.at_hw, Quick.Nz.at_dg, show (16 * b + 2 * j + h) / 16 = b by omega, show (16 * b + 2 * j + h) % 16 = 2 * j + h by omega,
    ← hd]
  have low (x : UInt64) : (Quick.Nz.lo x).toNat = x.toNat / 2 ^ (32 * 0) % 2 ^ 32 := by
    simpa [Quick.Nz.lo] using Nat.and_two_pow_sub_one_eq_mod x.toNat 32
  have high (x : UInt64) : (x >>> 32).toNat = x.toNat / 2 ^ (32 * 1) % 2 ^ 32 := by
    have := x.toNat_lt; simp [Nat.shiftRight_eq_div_pow]; omega
  clear hd both
  interval_cases h <;> [rw [← low]; rw [← high]] <;> congr 1 <;> interval_cases j <;> rfl

theorem run_of_spec {ty} {T : Type} {C} {I : core.ops.function.Fn T Usize (UScalar ty)} {f : T} {zero} (g : ℕ → ℕ)
    (hf : ∀ i : Usize, i.val < 128 → I.call f i ⦃ r => r.val = g i.val ⦄ok) :
    noise_run.run_of C I zero f ⦃ r => ∀ i < 128, nats r.val i = g i ⦄ok := by
  refine ospec_bind ?_ fun _ => (ospec_ok _).2
  refine for_inv (fun k (s : Std.Array (UScalar ty) 128#usize) => ∀ i < k, nats s.val i = g i) (by simp) ?_
  rintro i s - - done
  unfold noise_run.run_of_loop.body; for_next hi
  · ob (hf i hi) => x hx; ob (o_aupdate _ _ _) => r ⟨-, hr⟩; oend
    refine ⟨hi, ‹_›, rfl, fun k hk => ?_⟩
    by_cases same : i.val = k
    · subst same; rw [nats, hr, List.getElem?_set_self (by simpa using hi)]; exact hx
    · rw [nats, hr, List.getElem?_set_ne same]; exact done k (by omega)
  · oend; exact fun k hk => done k (by scalar_tac)

@[step] theorem token_spec (i : Usize) : noise_run.token i ⦃ r => r.val = token i.val ⦄ok := by
  unfold noise_run.token token; step*

theorem zeros_eq (k : U32) : (core.num.U32.leading_zeros k).val = 32 - bitlength k.val := by
  have zero : k.bv = 0 ↔ k.val = 0 := BitVec.toNat_inj.symm
  show (BitVec.ofNat 32 (BitVec.leadingZeros k.bv)).toNat = _
  simp only [BitVec.leadingZeros, zero, bitlength, Nat.log2_eq_log_two, BitVec.toNat_ofNat, UScalar.bv_toNat]
  split <;> simp <;> omega

/-- The ten bits after the leading one. -/
theorem leading {k : ℕ} (h : k < 2 ^ 30) : bitlength k ≤ 30 ∧ k <<< ((32 - bitlength k) % 32) % 2 ^ 32 / 2 ^ 21 = 2 ^ 11 * k / 2 ^ bitlength k := by
  unfold bitlength; split
  · simp [*]
  · have top : k.log2 < 30 := (Nat.log2_lt ‹_›).2 h
    have := Nat.lt_log2_self (n := k)
    generalize k.log2 = e at *
    rw [Nat.shiftLeft_eq]
    interval_cases e <;> simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod] <;> omega

theorem slot_spec (word : U32) : simd.slot word ⦃ r => r.val = noiseSlot word.val ⦄ok := by
  unfold simd.slot
  ob (show _ ⦃ (x : U32) => x.val = if word.val < 2 ^ 31 then word.val else 2 ^ 32 - 1 - word.val ⦄ok by split <;> step*) => x hx
  have small : x.val < 2 ^ 31 := by split at hx <;> omega
  ob (show _ ⦃ (k : U32) => k.val = if 2 ^ 30 ≤ x.val then 2 ^ 31 - 1 - x.val else x.val ⦄ok by
    split <;> oend <;> split <;> first | scalar_tac | (simp only [core.num.U32.wrapping_sub_val_eq]; scalar_tac)) => k hk
  obtain ⟨short, bits⟩ := leading (k := k.val) (by split at hk <;> omega)
  have slot : noiseSlot word.val = 2 ^ 15 * (x.val / 2 ^ 30) + 2 ^ 10 * bitlength k.val + 2 ^ 11 * k.val / 2 ^ bitlength k.val % 2 ^ 10 := by
    simp only [noiseSlot, ← hx, hk]
    by_cases side : 2 ^ 30 ≤ x.val <;> simp only [side, if_true, if_false, Nat.zero_ne_one] <;> omega
  simp only [lift, bind_tc_ok]
  ob (o_div _ _) => a ⟨-, ha⟩; ob (o_mul _ _) => b hb; ob (o_add _ _) => c hc; ob (o_div _ _) => d ⟨-, hd⟩; ob (o_rem _ _) => e ⟨-, he⟩; oend
  have shifted (n) : (core.num.U32.wrapping_shl k n).val = k.val <<< (n.val % 32) % 2 ^ 32 := BitVec.toNat_shiftLeft
  rw [slot, ← bits]
  simp only [core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq, core.num.U32.wrapping_sub_val_eq, he, hd, hc, hb, ha,
    shifted, zeros_eq]
  clear * - short small
  simp [UScalar.size, U32.size, U32.numBits]
  omega

theorem joined_spec (h : Std.Array simd.V 8#usize) : noise_run.joined h ⦃ r =>
    ∀ j < 8, ∀ b < 64, nats r.val (64 * j + b) = ((h.val[j]!).lane (.ofNat 8 (b / 8))).toNat / 256 ^ (b % 8) % 256 ⦄ok := by
  refine ospec_bind ?_ fun _ => (ospec_ok _).2
  refine for_inv (fun k (s : Std.Array U8 512#usize) =>
    ∀ j < k, ∀ b < 64, nats s.val (64 * j + b) = ((h.val[j]!).lane (.ofNat 8 (b / 8))).toNat / 256 ^ (b % 8) % 256)
    (fun _ h => absurd h (Nat.not_lt_zero _)) ?_
  rintro k s - - done
  unfold noise_run.joined_loop.body; for_next hk
  swap; · oend; exact fun j hj => done j (by scalar_tac)
  simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  ob (o_mul _ _) => o ho; ob (o_aidx _ _) => v hv; ob (HashLanes.store_bytes_each _) => w hw; ob (ByteIo.put_spec _ _ _) => r ⟨-, hr⟩; oend
  refine ⟨hk, ‹_›, rfl, fun j hj b hb => ?_⟩
  have under : k.val < 8 := hk
  have size : s.val.length = 512 := by simp
  simp only [Array.val_to_slice, hw, ho, UScalar.ofNatCore_val_eq] at hr
  rw [Array.from_slice_val _ _ (by simp [hr]; omega), hr, nats, List.getElem?_append_left (by simp; omega)]
  by_cases old : j < k.val
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega)]; exact done j old b hb
  · obtain rfl : j = k.val := by omega
    rw [List.getElem?_append_right (by simp), List.length_take, size, Nat.min_eq_left (by omega), Nat.add_sub_cancel_left, List.getElem!_of_getElem? hv,
      List.getElem?_map, List.getElem?_range hb]
    rfl

theorem word_spec (x : Slice U8) (o : Usize) : noise_run.word x o ⦃ r => r.val = ∑ k ∈ range 4, 256 ^ k * nats x.val (o.val + k) ⦄ok := by
  unfold noise_run.word
  ob (ByteIo.take_spec _ _ _) => a ⟨-, ha⟩; oend
  rw [sum_congr rfl fun k hk => by rw [show nats x.val (o.val + k) = nats a.val k by simp [nats, ha, mem_range.1 hk]]]
  refine (ByteIo.fromLEBytes_toNat (a.val.map U8.bv)).trans ?_
  obtain ⟨p, q, r, s, e⟩ := List.length_eq_four.1 (show a.val.length = 4 by simp)
  rw [e]
  show p.val + 256 * (q.val + 256 * (r.val + 256 * (s.val + 256 * 0))) = _
  simp [sum_range_succ, nats]; omega

theorem sum_bytes (x : ℕ) {h} (hh : h < 2) : ∑ k ∈ range 4, 256 ^ k * (x / 256 ^ (4 * h + k) % 256) = x / 2 ^ (32 * h) % 2 ^ 32 := by
  interval_cases h <;> simp [sum_range_succ] <;> omega

theorem more_spec {s x : U64} {k} (w : U128) (shift : U32) (hs : s.val ≤ k * 2 ^ 48) (hx : x.val < 2 ^ 16) (hk : k < 128) :
    simd.more s x w shift ⦃ r => r.val = s.val + x.val * (w.val / 2 ^ shift.val % 2 ^ 32) ∧ r.val ≤ (k + 1) * 2 ^ 48 ⦄ok := by
  simp only [simd.more, lift, bind_tc_ok]
  ob (o_shr _ _) => y ⟨-, hy⟩; ob (o_mul _ _) => p hp; oend
  have value : p.val = x.val * (w.val / 2 ^ shift.val % 2 ^ 32) := by
    simp only [hp, UScalar.cast_val_eq, hy, Nat.shiftRight_eq_div_pow, UScalarTy.numBits]; congr 1; omega
  have : p.val ≤ 2 ^ 16 * 2 ^ 32 := value ▸ Nat.mul_le_mul hx.le (by omega)
  have sum : (core.num.U64.wrapping_add s p).val = s.val + p.val := by simp only [core.num.U64.wrapping_add_val_eq]; scalar_tac
  exact ⟨by rw [sum, value], by omega⟩

theorem weigh_spec {table slots} (w : Std.Array U128 128#usize) {g : ℕ → ℕ} (hg : ∀ i < 128, nats table.val (nats slots.val i % 65536) % 32768 = g i) :
    simd.weigh table slots w ⦃ r => ∃ a b c d : U64, r.val = [a, b, c, d] ∧
      a.val + 2 ^ 32 * b.val + 2 ^ 64 * c.val + 2 ^ 96 * d.val = ∑ i ∈ range 128, g i * nats w.val i ⦄ok := by
  unfold simd.weigh
  refine ospec_bind (P := fun (a, b, c, d) => a.val + 2 ^ 32 * b.val + 2 ^ 64 * c.val + 2 ^ 96 * d.val = ∑ i ∈ range 128, g i * nats w.val i) ?_
    fun (a, b, c, d) h => (ospec_ok _).2 ⟨a, b, c, d, rfl, h⟩
  refine for_inv (fun k ((v, a, b, c, d) : _ × U64 × U64 × U64 × U64) => v = w ∧ a.val + 2 ^ 32 * b.val + 2 ^ 64 * c.val + 2 ^ 96 * d.val = ∑ i ∈ range k, g i * nats w.val i ∧
    a.val ≤ k * 2 ^ 48 ∧ b.val ≤ k * 2 ^ 48 ∧ c.val ≤ k * 2 ^ 48 ∧ d.val ≤ k * 2 ^ 48) (by simp) ?_
  rintro i ⟨v, a, b, c, d⟩ - le ⟨rfl, hs, ba, bb, bc, bd⟩
  simp only [simd.weigh_loop.body, lift, bind_tc_ok]; for_next hi
  swap; · oend; rwa [show i.val = 128 by scalar_tac] at hs
  ob (o_aidx _ _) => k hk; ob (o_aidx _ _) => t ht; ob (o_rem _ _) => x ⟨-, (hx : _ = _ % 32768)⟩; ob (o_aidx _ _) => y hy
  have value : (UScalar.cast .U64 x).val = g i.val := by
    rw [← hg _ hi, ← nats_of_some hk, U16.cast_U64_val_eq, hx, nats_of_some ht, U16.cast_Usize_val_eq, UScalar.cast_val_eq]; rfl
  have short : (UScalar.cast .U64 x).val < 2 ^ 16 := by rw [U16.cast_U64_val_eq]; omega
  ob (more_spec _ _ ba short hi) => a ⟨ha, _⟩; ob (more_spec _ _ bb short hi) => b ⟨hb, _⟩
  ob (more_spec _ _ bc short hi) => c ⟨hc, _⟩; ob (more_spec _ _ bd short hi) => d ⟨hd, _⟩; oend
  refine ⟨hi, ‹_›, rfl, rfl, ?_, ‹_›, ‹_›, ‹_›, ‹_›⟩
  have digits : y.val = y.val / 2 ^ 0 % 2 ^ 32 + 2 ^ 32 * (y.val / 2 ^ 32 % 2 ^ 32) + 2 ^ 64 * (y.val / 2 ^ 64 % 2 ^ 32) + 2 ^ 96 * (y.val / 2 ^ 96 % 2 ^ 32) := by
    have : y.val < 2 ^ 128 := y.hBounds
    omega
  rw [sum_range_succ, ← hs, ← nats_of_some hy, ha, hb, hc, hd, value]
  conv_rhs => rw [digits]
  simp only [UScalar.ofNatCore_val_eq]; ring

theorem weights_spec (w : Slice field.F) (run : Usize) :
    noise_run.weights w run ⦃ d => ∀ i < 128, nats (ty := .U128) d.val i = nats (ty := .U128) w.val (128 * run.val + token i) ⦄ok := by
  refine ospec_bind (run_of_spec (fun i => nats (ty := .U128) w.val (128 * run.val + token i)) fun i _ => ?_) fun _ h => (ospec_ok _).2 h
  closure; ob (o_mul _ _) => a ha; ob (token_spec _) => b hb; ob (o_add _ _) => v hv
  rw [← hb, ← show _ = 128 * _ from ha, ← hv]
  simp only [noise_run.weight]; split
  · exact ospec_mono (o_sidx _ _) fun _ => nats_of_some
  · oend; rw [nats, List.getElem?_eq_none (by scalar_tac)]; rfl

variable {seed : Std.Array U8 32#usize} {S : ℕ} (hS : bytes seed.val = le 32 S)
include hS

theorem words_spec (t run : Usize) : noise_run.words seed t run ⦃ r =>
    ∀ i < 128, ∑ k ∈ range 4, 256 ^ k * nats r.val (4 * i + k) = hw S t.val (128 * run.val + token i) ⦄ok := by
  have wide (n : Usize) : (UScalar.cast .U64 n).val = n.val := by simp
  simp only [noise_run.words, lift, bind_tc_ok]
  ob (o_assert _) => _ ht; ob (o_assert _) => _ hrun
  replace ht : t.val < 2 ^ 32 := by have := wide t; scalar_tac
  replace hrun : run.val < 2 ^ 29 := by scalar_tac
  step as ⟨blocks, hblocks⟩; ob (o_mul _ _) => a ha; ob (o_add _ _) => b hb
  step as ⟨u, hu⟩; step as ⟨counters, hc⟩; ob (HashCoins.wide_spec _ _ _) => h hh
  refine ospec_mono (joined_spec _) fun r hr i hi => ?_
  obtain ⟨l, hl⟩ : ∃ l : Fin 8, i / 2 % 8 = l := ⟨⟨i / 2 % 8, by omega⟩, rfl⟩
  have block : (blocks.lane l).toNat = 2 ^ 32 * l.val := by rw [hblocks]; fin_cases l <;> simp [Std.Array.make]
  have counter : (counters.lane l).toNat = t.val + 2 ^ 32 * (8 * run.val + l.val) := by
    simp only [hc, UInt64.toNat_add, hu, toNat_u64, hb, ha, wide, block, UScalar.ofNatCore_val_eq]; omega
  specialize hh l
  rw [HashCoins.hashed, counter, hS] at hh
  have hj : i / 16 < 8 := by omega
  have byte (k) (hk : k ∈ range 4) := hr _ hj (4 * (i % 16) + k) (by have := mem_range.1 hk; omega)
  rw [show 128 * run.val + token i = 16 * (8 * run.val + l.val) + 2 * (i / 16) + i % 2 by unfold token; omega,
    hw_eq S ht (by omega) hj (by omega) hh, ← sum_bytes _ (Nat.mod_lt i two_pos)]
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.1 hk
  rw [show 4 * i + k = 64 * (i / 16) + (4 * (i % 16) + k) by omega, byte k hk, show (4 * (i % 16) + k) % 8 = 4 * (i % 2) + k by omega,
    show Fin.ofNat 8 ((4 * (i % 16) + k) / 8) = l from Fin.ext (show _ % 8 = _ by omega)]
  congr 3
  generalize i / 16 = j at hj
  interval_cases j <;> simp [Std.Array.make, Blake.lanes, Blake.view]

theorem noise_at_spec (table) (t v : Usize) : noise_run.noise_at table seed t v ⦃ r => r.val = noise table S t.val v.val ⦄ok := by
  simp only [noise_run.noise_at, lift, bind_tc_ok]
  ob (o_div _ _) => run ⟨-, (hrun : _ = _ / 128)⟩; ob (words_spec hS _ _) => words hwords; ob (token_spec _) => k hk; ob (o_mul _ _) => o ho; ob (word_spec _ _) => x hx
  ob (slot_spec _) => s hs; ob (o_aidx _ _) => y hy; oend
  rw [Array.val_to_slice, ho, hk] at hx
  rw [hx.trans (hwords _ (by unfold token; omega)), hrun, token_token, Nat.div_add_mod] at hs
  rw [noise, ← hs]; simpa using nats_of_some hy

theorem weighed_spec {table} (small : ∀ i < 65536, nats table.val i < 32768) (t run : Usize) (w : Std.Array U128 128#usize) :
    noise_run.weighed table seed t run w ⦃ r => z r = ∑ i ∈ range 128, (noise table S t.val (128 * run.val + token i) : Z) * nats w.val i ⦄ok := by
  simp only [noise_run.weighed, lift, bind_tc_ok]
  ob (words_spec hS _ _) => words hwords
  ob (show noise_run.slots words ⦃ r => ∀ i < 128, nats r.val i = noiseSlot (hw S t.val (128 * run.val + token i)) ⦄ok from run_of_spec _ fun i hi => by
    closure; ob (o_mul _ _) => o ho; ob (word_spec _ _) => x hx
    rw [Array.val_to_slice, ho] at hx
    exact (hx.trans (hwords _ hi)) ▸ slot_spec x) => slots hslots
  ob (weigh_spec w (g := fun i => noise table S t.val (128 * run.val + token i)) fun i hi => by
    rw [hslots i hi, Nat.mod_eq_of_lt (KL.Ends.slot_lt _), Nat.mod_eq_of_lt (small _ (KL.Ends.slot_lt _)), noise]) => x ⟨a, b, c, e, hx, sum⟩
  ob (o_aidx _ _) => _ ha; ob (o_aidx _ _) => _ hb; ob (o_mul _ _) => b' hb'; ob (o_add _ _) => low hlow
  ob (o_aidx _ _) => _ hc; ob (o_aidx _ _) => _ he; ob (o_mul _ _) => e' he'; ob (o_add _ _) => up hup
  rw [hx] at ha hb hc he; cases ha; cases hb; cases hc; cases he
  ob (high_spec _) => carry hcarry; ob (o_add _ _) => high hhigh
  ob (low_spec _) => w0 h0; ob (low_spec _) => w1 h1; ob (join_spec _ _) => both hboth; ob (high_spec _) => w2 h2
  refine ospec_mono (of_192_spec _ _) fun r hr => ?_
  simp only [UScalar.ofNatCore_val_eq, U64.cast_U128_val_eq] at hb' he' hlow hup hhigh
  rw [hr, show both.val + 2 ^ 128 * w2.val = a.val + 2 ^ 32 * b.val + 2 ^ 64 * c.val + 2 ^ 96 * e.val by omega, sum]
  simp only [Nat.cast_sum, Nat.cast_mul]
end FV.NoiseRun
