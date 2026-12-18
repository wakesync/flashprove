-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadTenRoom.lean: under settings that fit, what the cap takes off a carry has under 64 bits, on texts of any length. -/
import KL.SeatTransformerRun
import KL.TenTotal
import KL.TenBareOk
namespace KL.Eval.Transformer
open Finset Says Spec
open Ten (Dims Settings Within Sound)
open KL.Ints (first_is)
/-- The mix is at most twice scale times peak. -/
theorem mean_le {n} {P v : ℕ → ℤ} {σ peak : ℤ} (h : ∀ r < n, 0 ≤ P r ∧ |v r| ≤ peak) (s : 0 ≤ σ) (p : 0 ≤ peak) : let T := ∑ r ∈ range n, P r; |(2 * σ + T) / (2 * T) * ∑ r ∈ range n, P r * v r| ≤ 2 * σ * peak := by
  intro T; have t : 0 ≤ T := sum_nonneg fun r m => (h r (mem_range.1 m)).1
  have m : |∑ r ∈ range n, P r * v r| ≤ T * peak := (abs_sum_le_sum_abs ..).trans (by
    rw [sum_mul]; exact sum_le_sum fun r m => by rw [abs_mul, abs_of_nonneg (h r (mem_range.1 m)).1]; exact mul_le_mul_of_nonneg_left (h r (mem_range.1 m)).2 (h r (mem_range.1 m)).1)
  have q : 0 ≤ (2 * σ + T) / (2 * T) := Int.ediv_nonneg (by omega) (by omega)
  have k : (2 * σ + T) / (2 * T) * T ≤ 2 * σ := by
    rcases t.eq_or_lt with z | z; · rw [← z]; omega
    by_cases c : 2 * σ < T; · rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]; omega
    have := Int.ediv_mul_le (2 * σ + T) (show 2 * T ≠ 0 by omega); linarith
  rw [abs_mul, abs_of_nonneg q]; exact (mul_le_mul_of_nonneg_left m q).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right k p)
theorem round_le {x y : ℤ} {k f} (h : |x| ≤ 2 * (y * 2 ^ f)) (p : 0 < k) : |Ints.round x (k + f)| ≤ 2 * (y / 2 ^ k + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt p; have a := Int.lt_ediv_add_one_mul_self y (two_pow_pos (0 + k + 1)); generalize y / _ + 1 = z at *
  have b := mul_lt_mul_of_pos_right a (two_pow_pos f); have c := two_pow_pos (k + f); have e : (2 : ℤ) ^ (0 + k + 1 + f) = 2 * 2 ^ (k + f) := by ring
  rw [mul_assoc, ← pow_add, e] at b; rw [Ints.round, show 0 + k + 1 + f - 1 = k + f by omega, e, abs_le] at *
  exact ⟨Int.le_ediv_of_mul_le (by omega) (by linarith), Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul (by omega) (by linarith))⟩
theorem blend_le {curve several step share block more scale shift m s v peak} (c : ∀ x, 0 ≤ x → 0 ≤ curve x) (j : several = true → 0 < step ∧ 0 < block ∧ ∀ e, 0 ≤ share e) (σ : 0 ≤ scale) (k : 0 < shift) (h : ∀ r, |v r| ≤ peak) :
    |blend curve several step share block more scale shift m s v| ≤ 2 * (scale * peak / 2 ^ shift + 1) := by
  refine round_le ((mean_le (fun r lt => ⟨?_, h r⟩) (by positivity) ((abs_nonneg _).trans (h 0))).trans_eq (by ring)) k
  have top := (first_is s m).2.1 r (by omega); split; swap; · exact c _ (sub_nonneg.2 top)
  obtain ⟨a, b, d⟩ := j ‹_›; refine mul_nonneg (d _) (c _ ?_)
  have : s r ≤ Joined.best block m s r := by
    have := (first_is (s <| block * (r / block) + ·) (min (m - block * (r / block)) (block - 1))).2.1 (r % block) (by have := Nat.div_add_mod r block; have := Nat.mod_lt r b; omega)
    rwa [Nat.div_add_mod] at this
  have := Int.ediv_mul_le (Ints.largest s m - Joined.best block m s r - 1) a.ne'; change s r ≤ Ints.largest s m at top
  rw [Joined.steps]; rcases le_total 0 ((Ints.largest s m - Joined.best block m s r - 1) / step) with z | z
  exacts [by rw [Int.toNat_of_nonneg z]; omega, by rw [Int.toNat_of_nonpos z]; omega]
variable {S : Settings} {w : Tensors} {i : ℕ} {Z : Ten.Sizes} {V : ℕ → ℤ}
theorem room {N : Ten.Norm} {b K A} (ok : N.ok b) (h : N.carries A) (k : Within (2 * A) V) : Room Dims.width (Says.Ten.scale N K) V := by
  have o := of_decide_eq_true ok; have r := (Ten.Norm.length_range (N := N) k.2).2.2; have e : 0 ≤ N.eps := by omega
  have s := Ints.Norm.sqrt_is (q := A ^ 2 + N.eps) (by positivity); have t := Ints.Norm.sqrt_is (q := (2 * A) ^ 2 + N.eps) (by positivity)
  have : N.longest (2 * A) ≤ 2 * N.longest A := by unfold Ten.Norm.longest; by_contra c; nlinarith [s.1, s.2.2, t.2.1]
  have := mul_le_mul_of_nonneg_left (r.trans this) (show 0 ≤ N.gain by omega); have := two_pow_le (show N.spill ≤ 62 by omega)
  change Ints.round (N.gain * N.length V) 32 < 2 ^ 64; simp only [Ten.Norm.carries, Ints.round, decide_eq_true_eq] at h ⊢; rw [mul_left_comm] at *; omega
variable (K : Sound S (S.block (i + 1)) (S.outer i) Z (w (i + 1)))
include K
theorem middle_le {N : Says.Ints.Numbers} {A} {Y : Way} {z : Says.Ints.Stream} {X t} (hN : N.layer i = Says.Ten.layer S w i) (shape : A.heads = Dims.heads * Dims.queries ∧ A.size = 128) (top : 2 ≤ (S.outer i).top)
    (j : Y.several t → 0 < Y.step ∧ 0 < Y.block ∧ ∀ e, 0 ≤ Y.share e) : let x := Says.Ints.normed (Says.Ints.norm false) Dims.width (Says.Ten.scale (S.outer i) S.code) z
    Within (2 * (S.block (i + 1)).first (S.outer i) Z) fun c => x.carry * x.x c + (N.layer i).gain 0 * Y.attention A Dims.width N i X t c := by
  have f := of_decide_eq_true K.fits; have o := (of_decide_eq_true K.ok).1; have wide := ((S.outer i).wide_nonneg K.before).2; have q := Dims.sizes.2.1.1
  have carry : |((S.outer i).row (S.code.bits + 3) z.V).carry| ≤ 2 ^ (24 - (S.outer i).lower) := by
    have := of_decide_eq_true K.before; have := mul_nonneg (show 0 ≤ (S.outer i).gain by omega) (Ten.Norm.length_pos (N := S.outer i) (V := z.V)).le; have := two_pow_pos (24 - (S.outer i).lower)
    simp only [Ten.Norm.row, Ints.round, abs_le]; omega
  have each (n) (hn : n < Dims.heads * Dims.queries) (e) : |Y.mixed A Dims.width N i X t n e| ≤ 2 * Z.peak := by
    have s := f.2.1 _ (Nat.mod_lt n q) _ (Nat.div_lt_of_lt_mul (mul_comm Dims.heads _ ▸ hn)); have full := f.1.2.2.2.2.2.2; have u := (of_decide_eq_true full).2
    simp only [Way.mixed, hN, Says.Ten.layer]
    refine (blend_le (fun x h => (Ten.Soft.weight_range o.2.2.2.2.1 full h).1.1) j (of_decide_eq_true s.2.1).1 (of_decide_eq_true o.2.2.2.2.1).2.2.2.2.2.2.2.1 fun _ => (Ten.Value.abs_of o.2.2.2.1 _).1).trans (mul_le_mul_of_nonneg_left (le_trans ?_ s.2.2) two_pos.le)
    have : 0 ≤ Z.most := by omega
    exact add_le_add_left (Int.ediv_le_ediv (two_pow_pos _) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by rcases (S.block (i + 1)).soft.near_is with n | n <;> rw [n] <;> positivity)) (by positivity))) 1
  have all := Within.add (.times carry ⟨wide, (Ten.Norm.lengths (V := z.V) K.before top).2⟩) (.times (le_refl |(S.block (i + 1)).weight|) (.sum (n := Dims.heads * Dims.queries) fun n hn => .sum (n := 128) fun e he =>
    .times (each n hn e) (K.narrow.1 _ (Nat.mod_lt n q) _ (Nat.div_lt_of_lt_mul (mul_comm Dims.heads _ ▸ hn)) (e / 64) (by omega) (e % 64) (by omega))))
  simp only [Way.attention, shape, hN]; refine all.mono ?_
  have : 0 ≤ 2 ^ (24 - (S.outer i).lower) * (S.outer i).wide := by positivity
  simp only [Ten.Block.first, sum_const, card_range, nsmul_eq_mul]; push_cast; linarith
theorem ending_le (h : Within (2 * (S.block (i + 1)).first (S.outer i) Z) V) : Within (2 * (S.block (i + 1)).second S (S.outer i) Z) (Ten.ending (S.block (i + 1)) (w (i + 1)) V) := by
  generalize S.block (i + 1) = L, w (i + 1) = u at *
  have inp := (Ten.Norm.lengths (V := V) K.rear.inner (by have := of_decide_eq_true K.rear.inner; omega)).1
  have a := K.rear.length (.head _) .nil (L.sums K.ok u V).1 K.narrow fun _ => ⟨_, rfl, inp⟩
  suffices b : Within (L.router.elim 0 fun R => R.half.length (S.bound R.half)) _ from (Within.add (.add (.times le_rfl h) a) b).mono (by have := a.1; have := b.1; unfold Ten.Block.second; linarith)
  rcases hr : L.router with _ | R; · simp [Ten.Within]
  refine K.rear.length (Ten.mem_halves hr) (.cons (first_is _ (Dims.experts - 1)).1 .nil) ((L.sums K.ok u V).2 R hr).2 K.narrow fun n => ⟨_, if_neg n, ?_⟩
  unfold Ten.Router.input Ten.Router.code Ten.Router.cut; simp only [if_neg n, ((of_decide_eq_true (of_decide_eq_true K.ok).2.1.2.2.1).1.2.2 R hr).2.1]
  exact Ten.Input.share (R.sizes K.ok hr).1.2.2.2.1 inp ((R.keeps ((of_decide_eq_true K.ok).2.1.2.2.2 R hr)).2 _)
omit K
/-- Bounds on the stream ahead of each block, under which the carries have room. -/
def Roomy (N : Says.Ints.Numbers) (D d heads : ℕ) (last : ℕ → StatementLanguage.Block) : Prop := ∃ Inv Mid : ℕ → (ℕ → ℤ) → Prop, (∀ v, Inv 0 (N.embedding v)) ∧ ∀ i < d, (∀ V, Inv i V → Room D ((N.layer i).norm 0) V) ∧
  (∀ A (Y : Way) z X t, A.heads = heads ∧ A.size = 128 → (Y.several t → 0 < Y.step ∧ 0 < Y.block ∧ ∀ e, 0 ≤ Y.share e) → let x := Says.Ints.normed (Says.Ints.norm false) D ((N.layer i).norm 0) z
    Mid i fun c => x.carry * x.x c + (N.layer i).gain 0 * Y.attention A D N i X t c) ∧
  ∀ a (z : ℕ → Says.Ints.Stream) t, a.width = D → (z t).behind = 0 → Mid i (z t).V → Inv (i + 1) (Says.Ints.after a N ⟨i, 1⟩ (last i) (fun r => Says.Ints.rules.enter a N ⟨i, 1⟩ (last i) (z r)) t).V
theorem roomy {M : Ends.Model} (ok : S.ok) (full : S.full) (F : (Ends.Model.ofTen S).Format w) (e : M.looked = (Ends.Model.ofTen S).looked) :
    Roomy (Says.Ten.numbers S.bare w M) Dims.width S.layers.size (Dims.heads * Dims.queries) fun i => Says.Ten.second (S.bare.block (i + 1)) := by
  simp only [Says.Ten.bare_numbers, S.bare_block, Says.Ten.bare_second]; have fit := S.fits_short full
  have : Nonempty Ten.Sizes := ⟨⟨0, 0, 0, 0⟩⟩
  choose! Z K using fun i h => Ten.sound (i := i) ok full fit F.1 h
  let A : ℕ → ℤ | 0 => Dims.root * 2 ^ (S.embedding - 1) | i + 1 => (S.block (i + 1)).second S (S.outer i) (Z i)
  have shut : ∀ i ≤ S.layers.size, (S.outer i).closes (S.code.bits + 3) (A i) | 0, _ => (S.of_fits fit).1 | i + 1, h => (of_decide_eq_true (K i h).fits).2.2.2.2.2
  refine ⟨fun i => Within (2 * A i), fun i => Within (2 * (S.block (i + 1)).first (S.outer i) (Z i)), fun v => ?_, fun i h => have s := of_decide_eq_true (shut i h.le)
    ⟨fun V k => room (K i h).before s.2 k, fun _ _ _ _ _ a => middle_le (K i h) rfl a (of_decide_eq_true s.1).2.2.2, fun a z t b c k => Says.Ten.ended b c ▸ ending_le (K i h) k⟩⟩
  have p : 0 ≤ A 0 := mul_nonneg (by have := Dims.roots; omega) (by positivity)
  refine .mono ⟨p, Ints.entries_short (fun c _ => ?_) Dims.roots.1⟩ (by omega)
  change |M.looked w v c| ≤ _; rw [e, Ends.Model.looked]; split; swap; · simp
  rename_i h; have := (F.2 v h.1).2.1 c h.2; change -((2 ^ (S.embedding - 1) : ℕ) : ℤ) ≤ _ ∧ _ ≤ ((2 ^ (S.embedding - 1) : ℕ) : ℤ) - 1 at this; push_cast at this; rw [abs_le]; omega
end KL.Eval.Transformer
