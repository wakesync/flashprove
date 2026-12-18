-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestFast.lean: the noise from a table and on machine words. Cf. vLLM and Triton (Copyright contributors to the vLLM project; Copyright 2018-2020 Philippe Tillet; Copyright 2020-2022 OpenAI; Apache-2.0, MIT) for a part. -/
import KL.Request
import KL.Word
import FaceProof.NoiseEq
import QuickProof.NzH
namespace KL.Ends
open FlashProve HashCore Quick.Nz Quick.Nets

def squared : ℕ → UInt64 → ℕ → ℕ
  | 0, _, f => f
  | n + 1, w, f => let h := Word.mulHi w w; if h < 0x8000000000000000 then squared n (h + h + w * w / 0x8000000000000000) (2 * f) else squared n h (2 * f + 1)
theorem squared_eq : ∀ n w f, squared n w f = Md.blogBits n w.toNat f
  | 0, _, _ => rfl
  | n + 1, w, f => by
    have : w.toNat * w.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' w.toNat_lt w.toNat_lt
    simp only [squared, Md.blogBits, squared_eq n, sq, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_mul, Word.mulHi_n, UInt64.reduceToNat]
    generalize w.toNat * w.toNat = t at *
    split
    · rw [show t / 2 ^ 127 = 0 by omega]; congr 1; omega
    · rw [show t / 2 ^ 127 = 1 by omega]
def logFast (y : ℕ) : ℕ := let n := Md.bitlength y - 1; let z := y * 2 ^ (62 - n)
  if n < 63 ∧ z >>> 63 = 0 then n * 2 ^ 48 + squared 48 (2 * z.toUInt64) 0 else Md.blog y
def lnFast (y : ℕ) : ℕ := if y >>> 63 = 0 then (Word.mulHi 12786308645202624512 y.toUInt64).toNat else Md.ln2 y
theorem logFast_eq (y) : logFast y = Md.blog y := by
  simp only [logFast, Md.blog, squared_eq, Nat.shiftRight_eq_div_pow]; split; swap; rfl
  rw [show 63 - (Md.bitlength y - 1) = 62 - (Md.bitlength y - 1) + 1 by omega, pow_succ 2 (62 - _), ← mul_assoc]
  generalize y * _ = z at *; congr 2; simp; omega
theorem lnFast_eq (y) : lnFast y = Md.ln2 y := by
  simp only [lnFast, Md.ln2, Word.mulHi_n, Nat.shiftRight_eq_div_pow]; split; swap; rfl
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
def guFast (x : ℕ) : ℕ := let u := max (Md.r24 (Md.r24 x * (2 ^ 24 - 1))) (2 ^ 24 - 1)
  if u < 2 ^ 39 then lnFast (60 * 2 ^ 48 - logFast u) else lnFast (53 * 2 ^ 48 - logFast (lnFast (55 * 2 ^ 48 - logFast (2 ^ 55 - u))))
def entryFast (ns slot : ℕ) : ℕ := (if slot < 2 ^ 16 then match Md.xRange slot with | some (a, b) => (guFast a + guFast b) / 2 | none => 0 else 0) / 2 ^ (48 - ns)
@[csimp] theorem entry_fast : @Md.TN = @entryFast := by funext ns slot; simp only [entryFast, guFast, lnFast_eq, logFast_eq]; rfl
/-- The table at temperature 1. -/
def noiseTable : Thunk (Array ℕ) := ⟨fun _ => Array.ofFn (n := 65536) fun i => Md.TN 10 i⟩
def tempered (temperature : ℕ) : Array ℕ := noiseTable.get.map (· * temperature / 256)
def noiseQuick (seed temperature t v : ℕ) : ℕ := noiseTable.get[(slotU ((keyOf seed).at t v)).toNat]! * temperature / 256
def noiseBlock (table : @& Array ℕ) (d : @& Run.Blake2b.ChainingValue) (out : Array ℕ) : Array ℕ := (List.range 16).foldl (fun out j => out.push table[(slotU (pick d j.toUInt64)).toNat]!) out
/-- The noise of the words of so many blocks of 16, at row t, behind out. -/
def noiseBlocks (table : @& Array ℕ) (K : @& Key) (t : ℕ) : ℕ → ℕ → Array ℕ → Array ℕ
  | 0, _, out => out
  | n + 1, b, out => noiseBlocks table K t n (b + 1) (noiseBlock table (K.dg t b) out)
def noiseRow (table : Array ℕ) (seed t blocks : ℕ) : Array ℕ := noiseBlocks table (keyOf seed) t blocks 0 (.emptyWithCapacity (16 * blocks))

theorem slot_lt (W : ℕ) : Md.noiseSlot W < 65536 := by
  have bl (k) (h : k < 2 ^ 30) : Md.bitlength k ≤ 30 := by
    have := (bitLength_spec k).2
    by_contra g
    have e : bitLength k = Md.bitlength k := rfl
    have := this (by omega); have : 2 ^ 30 ≤ 2 ^ (bitLength k - 1) := Nat.pow_le_pow_right (by omega) (by omega); omega
  unfold Md.noiseSlot; dsimp only
  generalize hx : (if W < 2 ^ 31 then W else 2 ^ 32 - 1 - W) = x
  have : x < 2 ^ 31 := by subst hx; split <;> omega
  by_cases h : 2 ^ 30 ≤ x <;> simp only [h, if_true, if_false, Nat.zero_ne_one]
  · have := bl (2 ^ 31 - 1 - x) (by omega); omega
  · have := bl x (by omega); omega
theorem noiseAt_slot (s T t v) : noiseAt s T t v = Md.TN 10 (Md.noiseSlot (Md.hw s t v)) * T / 256 := by
  have k : IsKey (keyAt 256 (s % 2 ^ 256)) := by unfold IsKey keyAt; omega
  have e : Tag.key (keyAt 256 (s % 2 ^ 256)) = s % 2 ^ 256 := by rw [← keyIn_eq]; unfold keyIn keyAt; omega
  have : Md.hw (s % 2 ^ 256) t v = Md.hw s t v := by
    have := Quick.Run.le_ofLE (le 32 s); rw [Quick.Run.le_length, Quick.Run.ofLE_le] at this
    unfold Md.hw Md.keyInput; rw [this]
  rw [noiseAt, plainNoise_keyed k, e, this, Md.TNc_eq]
theorem table_at (W) : noiseTable.get[Md.noiseSlot W]! = Md.TN 10 (Md.noiseSlot W) := by
  have := slot_lt W; simp [noiseTable, Thunk.get, this]
@[csimp] theorem noiseAt_eq : @noiseAt = @noiseQuick := by
  funext s T t v; rw [noiseAt_slot, noiseQuick, slot_at, table_at]
def Request.noiseFast (r : Request) (t v : ℕ) : ℕ := noiseQuick r.seed r.temperature t v
@[csimp] theorem Request.noise_eq : @Request.noise = @Request.noiseFast := by funext r t v; rw [noise, noiseAt_eq]; rfl
theorem tempered_at (T W) : (tempered T)[Md.noiseSlot W]! = Md.TN 10 (Md.noiseSlot W) * T / 256 := by
  have := slot_lt W; simp [tempered, noiseTable, Thunk.get, this]
theorem block_eq (T s t b out) : noiseBlock (tempered T) ((keyOf s).dg t b) out = out ++ ((List.range' (16 * b) 16).map (noiseAt s T t)).toArray := by
  have (j) (hj : j ∈ List.range 16) : (tempered T)[(slotU (pick ((keyOf s).dg t b) j.toUInt64)).toNat]! = noiseAt s T t (16 * b + j) := by
    have := List.mem_range.1 hj
    have e := slot_at s t (16 * b + j)
    rw [at_dg, show (16 * b + j) / 16 = b by omega, show (16 * b + j) % 16 = j by omega] at e
    rw [e, noiseAt_slot, tempered_at]
  generalize (keyOf s).dg t b = d at *; generalize tempered T = A at *; generalize noiseAt s T t = f at *
  rw [noiseBlock, List.foldl_push_eq_append, List.map_congr_left this, List.range'_eq_map_range, List.map_map]; rfl
theorem blocks_eq {A K t} {f : ℕ → ℕ} (h : ∀ b out, noiseBlock A (Key.dg K t b) out = out ++ ((List.range' (16 * b) 16).map f).toArray) (n b out) :
    noiseBlocks A K t n b out = out ++ ((List.range' (16 * b) (16 * n)).map f).toArray := by
  induction n generalizing b out with
  | zero => simp [noiseBlocks]
  | succ n ih =>
    rw [noiseBlocks, ih, h, show 16 * (n + 1) = 16 + 16 * n by omega, ← List.range'_append_1, List.map_append, Array.append_assoc, ← List.append_toArray, Nat.mul_succ]
/-- A row of noise, one hash for 16 words. -/
theorem noiseRow_at {T s t blocks v} (h : v < 16 * blocks) : (noiseRow (tempered T) s t blocks)[v]! = noiseAt s T t v := by
  rw [noiseRow, blocks_eq (block_eq T s t)]; generalize noiseAt s T t = f; simp [h]
end KL.Ends
