-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GhostRun.lean: the ghosts that the verifier computes, on words. -/
import KL.ThirdRun
import KL.LateRun
import KL.Bytes
import KL.PrimeTest
namespace KL.Act
open KL.Run KL.Word KL.Late HashCore.F128
instance : Big p128 := ⟨p128_prime, p128_gt, p128_lt⟩
def bitsW (a : Rep W) (shape : List ℕ) : Rep W := let n := volume shape; let words := pushAll (fun j => a.val (unflat shape j)) n 0 #[]
  .tab (63 :: shape) (pushAll (fun j => if (words.getD (j % n) 0).lo.toNat.testBit (j / n) then 1 else 0) (64 * n) 0 #[])
def bitsFast (a : Rep W) (shape : List ℕ) : Rep W := let n := volume shape; let words := pushAll (fun j => a.val (unflat shape j)) n 0 #[]
  .tab (63 :: shape) (pushAll (fun j => let k := j / n; if k < 64 ∧ (words.getD (j % n) 0).lo >>> k.toUInt64 &&& 1 = 1 then 1 else 0) (64 * n) 0 (.mkEmpty (64 * n)))
@[csimp] theorem bitsW_fast : @bitsW = @bitsFast := funext₂ fun a shape => congrArg (Rep.tab _ <| pushAll · _ _ _) <| funext fun j => if_congr (by
  generalize W.lo _ = x, j / _ = k
  by_cases h : k < 64
  · simp [h, ← UInt64.toNat_inj, Nat.testBit, Nat.mod_eq_of_lt h]
  · simpa [h] using Nat.testBit_lt_two_pow (x.toNat_lt.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.1 h)))) rfl rfl
/-- The bits of elements of G aren't laid out. -/
def bitsBy (a : Rep W) (shape : List ℕ) : Rep W := match a with
  | .third f false e => if shape = tops f.params ++ [1] then .third f true e else bitsW a shape
  | _ => bitsW a shape
def ghostW (s : Run.View W) : Ghost → Rep W
  | .sum params body => sumW s params body
  | .bits a shape => bitsBy (s.rep a) shape
  | .value _ | .chart .. | .tally .. | .quotient .. | .carries .. | .such .. | .hot .. | .folded _ | .below .. => .fn fun _ => 0
  | .inverse q x flag => let k := oddW (s.σ q [0]); let a := ((intOf (s.σ x []) : ℤ) % k).toNat; let y := powMod k a (k - 2); .tab [] #[if flag then if y * a % k = 1 % k then 1 else 0 else ofNat y]
  | .sumG params body => Third.sumG s params body
  | .exp params body => Third.expG s params body
  | .residue q params body => residueV s q params body
  | .digits params body shift width count signed => (if width = 64 ∧ volume (tops params) ≤ 2 ^ 19 then digitsNow else digitsW) s params body shift width count signed
theorem bitsBy_val (a shape l) : Word.toZ ((bitsBy a shape).val l) = Word.toZ ((bitsW a shape).val l) := by
  unfold bitsBy; split; swap; rfl
  split; swap; rfl
  subst shape; rename_i f e
  rw [bitsW, Rep.val, Rep.val]
  refine congrArg _ (if_ctx_congr .rfl (fun h => ?_) fun _ => rfl)
  obtain _ | @⟨k, _, l, _, hk, h⟩ := inB_iff.1 h
  have lt := flat_lt h
  rw [flat, pushAll_get _ (by nlinarith), Nat.mul_add_mod_of_lt lt, pushAll_get _ lt, unflat_flat h, mul_comm, Nat.mul_add_div (volume_pos _), Nat.div_eq_of_lt lt]
  obtain rfl | ⟨l, i, rfl⟩ := l.eq_nil_or_concat'; · simpa using h.length_eq
  obtain ⟨q1, q2⟩ : i ≤ 1 ∧ In l (tops f.params) := by rw [← List.forall₂_reverse_iff] at h; simpa using h
  rw [cast_eq, entry_bit f (by omega) q2 q1, Third.entry_word _ q1, Rep.val, if_pos (inB_iff.2 q2)]; rfl
theorem ghostW_eq (s : Run.View W) {g : Ghost} (plain : g.plain) (apart : ∀ params body, g = .sum params body → params.Nodup) : (fun l => Word.toZ ((ghostW s g).val l)) = g.val (σW s) := by
  cases g with
  | sum => exact sumW_eq s (apart _ _ rfl) _
  | value | chart | tally | quotient | carries | such | hot | folded | below => cases plain
  | inverse q x flag =>
    funext l
    simp only [ghostW, Ghost.val, Ghost.shape, Rep.val, clip, inB_iff, residues, ints, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (show 0 < 8 by decide), powMod_eq, intOf_eq, Int.cast_id]
    split; swap; · exact Nat.cast_zero
    rename_i h; cases h
    rw [show oddW (s.σ q [0]) = oddPart (σW s q [0]) by rw [oddPart, σW, toZ_val]; rfl, show σW s x [] = Word.toZ (s.σ x []) from rfl]
    have pos : 0 < oddPart (σW s q [0]) := Nat.succ_pos _
    generalize oddPart _ = k, ZMod.valMinAbs _ = a at pos ⊢
    have back : ((a % k).toNat : ZMod k) = a := by rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), ZMod.intCast_mod]
    rw [← back, ← Nat.cast_pow, ZMod.val_natCast, ← ZMod.natCast_mod (_ ^ _), ← Nat.cast_mul, ← Nat.cast_one (R := ZMod k)]
    simp only [ZMod.natCast_eq_natCast_iff']
    cases flag
    · exact toZ_ofNat _
    · rw [if_pos rfl, if_pos rfl]; exact (apply_ite Word.toZ ..).trans (if_congr .rfl Nat.cast_one Nat.cast_zero)
  | sumG => exact Third.sumG_eq s (of_decide_eq_true plain) _
  | exp => exact Third.expG_eq s (of_decide_eq_true plain).1 (of_decide_eq_true plain).2
  | residue => exact residueV_eq s (of_decide_eq_true plain) ..
  | digits => rw [ghostW]; split; exacts [digitsNow_eq s (of_decide_eq_true plain) .., digitsW_eq s (of_decide_eq_true plain) ..]
  | bits a shape =>
    funext l
    rw [ghostW, bitsBy_val, bitsW, Rep.val]
    simp only [Ghost.val, binaryF, clip, inB_iff]
    split; swap; exact Nat.cast_zero
    rename_i h
    rcases h with _ | @⟨k, _, l, _, hk, h⟩
    have lt := flat_lt h
    rw [flat, pushAll_get _ (by nlinarith), Nat.mul_add_mod_of_lt lt, pushAll_get _ lt, unflat_flat h, mul_comm, Nat.mul_add_div (volume_pos _), Nat.div_eq_of_lt lt]
    have e (w : W) : (Word.toZ w).val.testBit k = w.lo.toNat.testBit k := by
      rw [Word.toZ, ZMod.val_cast_of_lt (p128_eq ▸ w.val_lt), W.val, add_comm, Nat.testBit_two_pow_mul_add _ w.lo.toNat_lt, if_pos (by omega)]
    simp only [σW, Run.View.σ, List.tail_cons, List.headD_cons, e, add_zero]
    exact (apply_ite Word.toZ ..).trans (if_congr (by rfl) Nat.cast_one Nat.cast_zero)
end KL.Act
