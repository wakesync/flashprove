-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadHybridCurves.lean: the curves of the scheme int_hybrid are those of the rules. -/
import KL.EvalHybrid
import KL.SaysReachSuper
namespace KL.Eval.Hybrid
open Finset
theorem onBits_at (x : ℤ) (cs : List ℤ) : ∀ k first, (cs.mapIdx fun i a => a * bitOf (x / 2 ^ k) (first + i)).sum = Spec.weigh (Spec.bit x) (k + first) cs := by
  intro k
  induction cs with
  | nil => intro; rfl
  | cons c cs ih =>
    intro f; rw [List.mapIdx_cons, List.sum_cons, Spec.weigh, Nat.add_assoc k, ← ih (f + 1)]
    have : bitOf (x / 2 ^ k) f = Spec.bit x (k + f) := by
      rw [bitOf, Spec.bit, Int.ediv_ediv_of_nonneg (by positivity), ← pow_add]
    simp only [Nat.add_zero, this, Nat.add_assoc, Nat.add_comm 1]
theorem onBits_eq (x : ℤ) (k cs) : onBits cs (x / 2 ^ k) = Spec.weigh (Spec.bit x) k cs := by
  have := onBits_at x cs k 0; simpa [onBits] using this
theorem zip_at (cs : List ℤ) : ∀ (l : List ℤ) (b : ℕ → ℤ) (first : ℕ), (∀ k, l.getD k 0 = b (first + k)) → (List.zipWith (· * ·) cs l).sum = Spec.weigh b first cs := by
  induction cs with
  | nil => intros; rfl
  | cons c cs ih =>
    intro l b f h
    rcases l with _ | ⟨x, l⟩
    · have z : ∀ (cs : List ℤ) f, (∀ k, b (f + k) = 0) → Spec.weigh b f cs = 0 := by
        intro cs; induction cs with
        | nil => intros; rfl
        | cons c cs ih => intro f h; rw [Spec.weigh, ih (f + 1) fun k => by simpa [Nat.add_assoc, Nat.add_comm 1] using h (k + 1)]; simpa using .inr (h 0)
      rw [z _ f fun k => by simpa using (h k).symm]; simp
    · rw [List.zipWith_cons_cons, List.sum_cons, Spec.weigh, ih l b (f + 1) fun k => by simpa [Nat.add_assoc, Nat.add_comm 1] using h (k + 1)]
      have := h 0; simp at this; rw [this]
theorem near_eq : @Nemotron.near = @round := rfl
theorem digits (b : ℤ) (c m : ℕ) : b % 2 ^ (c + m) / 2 ^ c = b / 2 ^ c % 2 ^ m := by
  have hc : (0 : ℤ) < 2 ^ c := by positivity
  have hm : (0 : ℤ) < 2 ^ m := by positivity
  have e : b % 2 ^ (c + m) = b % 2 ^ c + 2 ^ c * (b / 2 ^ c % 2 ^ m) := by
    have h1 := Int.emod_add_mul_ediv b (2 ^ c); have h2 := Int.emod_add_mul_ediv (b / 2 ^ c) (2 ^ m)
    have r := Int.emod_nonneg b hc.ne'; have r' := Int.emod_lt_of_pos b hc
    have s := Int.emod_nonneg (b / 2 ^ c) hm.ne'; have s' := Int.emod_lt_of_pos (b / 2 ^ c) hm
    refine ((Int.emod_emod_of_dvd b (dvd_refl _)).symm.trans ?_)
    rw [Int.emod_emod_of_dvd _ (dvd_refl _)]
    have : b = (b % 2 ^ c + 2 ^ c * (b / 2 ^ c % 2 ^ m)) + 2 ^ (c + m) * (b / 2 ^ c / 2 ^ m) := by
      rw [pow_add]; linear_combination -h1 - 2 ^ c * h2
    conv_lhs => rw [this]
    rw [Int.add_mul_emod_self_left]
    refine Int.emod_eq_of_lt (by positivity) ?_
    rw [pow_add]; nlinarith
  rw [e, Int.add_mul_ediv_left _ _ hc.ne', Int.ediv_eq_zero_of_lt (Int.emod_nonneg b hc.ne') (Int.emod_lt_of_pos b hc), zero_add]
theorem short_eq {k n b : ℕ} (hn : 0 < n) (hb : b = n + 1) (a : ℤ) : Super.clamp k n a = requantize k b a := by
  subst hb
  obtain ⟨m, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  unfold Super.clamp requantize clampHigh; rw [show m + 1 + 1 - 2 = m from rfl]
  have r : round a k = (a + 2 ^ k / 2) / 2 ^ k := rfl
  simp only [r, Nat.add_sub_cancel, ← Nat.add_assoc]
  rw [digits]
  have hm : (0 : ℤ) < 2 ^ m := by positivity
  have d : (a + 2 ^ k / 2) / 2 ^ (k + m) = (a + 2 ^ k / 2) / 2 ^ k / 2 ^ m := by rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_add]
  rw [d]
  generalize (a + 2 ^ k / 2) / 2 ^ k = q
  have e : q + 2 ^ (m + 1) = q + 2 ^ m * 2 := by rw [pow_succ]
  rw [e, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ hm.ne']
  have : max (-2) (min (q / 2 ^ m) 1) + 2 = max 0 (min (q / 2 ^ m + 2) (2 ^ 2 - 1)) := by norm_num; omega
  rw [← this]; ring

theorem piece_eq (P : Nemotron.Pieces) (a : ℤ) (h : P.last = P.starts.length - 1) : pieceOf P.starts a = P.piece a := by
  unfold pieceOf Nemotron.Pieces.piece Nemotron.Pieces.start; rw [h]
def line (C : Super.Curve) : PiecewiseLinear := ⟨C.cut, C.closer, C.knots.starts, C.slopes, C.constants⟩
theorem line_eq (C : Super.Curve) (a) (h : C.knots.last = C.knots.starts.length - 1) : (line C).value a = C.value a := by
  unfold PiecewiseLinear.value Super.Curve.value
  simp only [line, piece_eq _ _ h]; rfl
theorem sigmoid_eq : sigmoid = line Super.sigmoid := rfl
theorem step_eq : logSoftplus = line Super.logStep := rfl

def bend (S : Super.Silu) : Silu := ⟨S.cut, S.slope, S.held, S.shift, S.runs.map fun r => ⟨r.width, r.start, r.slope, r.zero, r.more⟩⟩
theorem bend_eq (S : Super.Silu) (a) : (bend S).value a = S.value a := by
  have p (i) : (bend S).pieces.getD i ⟨0, 0, 0, 0, []⟩ = (let r := S.run i; ⟨r.width, r.start, r.slope, r.zero, r.more⟩) := by
    simp only [bend, Super.Silu.run, List.getD_eq_getElem?_getD, List.getElem?_map]; cases S.runs[i]? <;> rfl
  have q (C : Silu) (i : ℕ) : (C.pieces.map (2 ^ C.k * ·.start)).getD i 0 = 2 ^ C.k * (C.pieces.getD i ⟨0, 0, 0, 0, []⟩).start :=
    (List.getD_map (f := fun p : SiluPiece => 2 ^ C.k * p.start) ..).symm ▸ by simp
  unfold Silu.value pieceOf Super.Silu.value
  simp only [q, List.length_map]
  simp only [p, onBits_eq]
  have l : (bend S).pieces.length = S.runs.length := by simp [bend]
  simp only [l]
  rfl
theorem value_curve (f) : siluX f = bend (Super.xSilu f) := by cases f <;> rfl
theorem vector_curve : siluBC = bend Super.bcSilu := rfl
theorem gate_curve (f) : siluZ f = bend (Super.zSilu f) := by cases f <;> rfl

def doubling (D : Super.Doubling) (m : List ℤ) : Exp2 := ⟨D.coarse, D.read, D.steps, D.octaves.starts, m⟩
theorem valueIn_false (C : Exp2) (x) : C.valueInScan false x = C.value x := by simp [Exp2.valueInScan]
theorem doubling_eq (D : Super.Doubling) (a) (h : D.octaves.last = D.octaves.starts.length - 1) {m} : (doubling D m).value a = D.value a := by
  unfold Exp2.value Super.Doubling.value; simp only [doubling, piece_eq _ _ h]; rfl
theorem decay_curve : exp2Decay = doubling Super.decaying [3, 6, 12, 23] := rfl
theorem weight_curve : exp2Weight = doubling Super.weighing [12, 23, 46, 92] := rfl
theorem gain_curve : exp2Gain = doubling Super.gaining [] := rfl

theorem falling_eq (x : ℤ) : exp x = Super.Attention.falling x := by
  have p := piece_eq Super.Attention.steps x rfl
  have l : pieceOf Super.Attention.steps.starts x ≤ 16 := Nat.findGreatest_le _
  unfold Super.Attention.falling exp
  rw [← p]
  change (List.getD _ (pieceOf Super.Attention.steps.starts x) _) * (List.getD _ ((x - Super.Attention.steps.start (pieceOf Super.Attention.steps.starts x)) / 2 ^ 10 % 2 ^ 7).toNat _ - List.getD _ (pieceOf Super.Attention.steps.starts x) _) = _
  dsimp only
  generalize pieceOf Super.Attention.steps.starts x = i at l ⊢; generalize Super.Attention.steps.start i = s
  have a := Int.emod_nonneg ((x - s) / 2 ^ 10) (show (2 : ℤ) ^ 7 ≠ 0 by norm_num)
  have b := Int.emod_lt_of_pos ((x - s) / 2 ^ 10) (show (0 : ℤ) < 2 ^ 7 by norm_num)
  lift (x - s) / 2 ^ 10 % 2 ^ 7 to ℕ using a with q
  replace b : q < 128 := by norm_num at b; exact_mod_cast b
  clear p s; revert q; revert i; decide +kernel

theorem sigmoid_val (x) : sigmoid.value x = Super.sigmoid.value x := sigmoid_eq ▸ line_eq Super.sigmoid x rfl
theorem step_val (x) : logSoftplus.value x = Super.logStep.value x := step_eq ▸ line_eq Super.logStep x rfl
theorem value_val (f x) : (siluX f).value x = (Super.xSilu f).value x := value_curve f ▸ bend_eq ..
theorem vector_val (x) : siluBC.value x = Super.bcSilu.value x := vector_curve ▸ bend_eq ..
theorem gate_val (f x) : (siluZ f).value x = (Super.zSilu f).value x := gate_curve f ▸ bend_eq ..
theorem gain_val (x) : exp2Gain.value x = Super.gaining.value x := doubling_eq Super.gaining _ rfl
theorem lower_eq (L : Super.Lower) (h : L.plain.octaves.last = L.plain.octaves.starts.length - 1) (low : L.plain.octaves.starts.getD 1 0 = L.low) (four : L.means.length = 4) (x) :
    (doubling L.plain L.means).valueInScan true x = L.value x := by
  unfold Exp2.valueInScan Super.Lower.value Super.Lower.more Super.Lower.factor Super.Lower.mean Super.Lower.short
  rw [doubling_eq _ _ h]; simp only [doubling, low]
  generalize x / 2 ^ 22 - (L.low - 8) = j
  have past (h : 4 ≤ j) : L.means.getD j.toNat 0 = 0 := List.getD_eq_default _ _ (by omega)
  simp only [not_true, false_or]
  split_ifs <;> omega
theorem decay_far (x) : exp2Decay.valueInScan true x = Super.fading.value x := lower_eq Super.fading rfl rfl rfl x
theorem decay_near (x) : exp2Decay.valueInScan false x = Super.decaying.value x := (valueIn_false ..).trans (doubling_eq Super.decaying _ rfl)
def mem (s : Super.Words) : ScanState := ⟨s.depth, s.total, s.bucket, s.near, s.far⟩
theorem next_near (s : Super.Words) (f) (k : Super.Token) : (mem s).next false f k.height k.decay k.lift = mem (s.next f k) := by
  unfold ScanState.next Super.Words.next Super.Words.jump
  simp only [valueIn_false, weight_curve, doubling_eq Super.weighing _ rfl]; rfl
theorem next_far (s : Super.Words) (f) (k : Super.Token) : (mem s).next true f k.height k.decay k.lift = mem (Super.Low.next s f k) := by
  unfold ScanState.next Super.Low.next Super.Words.jump
  simp only [show ∀ x, exp2Weight.valueInScan true x = Super.lighter.value x from lower_eq Super.lighter rfl rfl rfl]; rfl
theorem walk_near (f : ℤ) (k : ℕ → Super.Token) (j) : walk (⟨-2 ^ 29, 0, 0, 0, 0⟩ : ScanState) (fun t old => old.next false f (k t).height (k t).decay (k t).lift) (j + 1) = mem (Super.walk f k j) := by
  induction j with
  | zero => exact next_near ⟨-2 ^ 29, 0, 0, 0, 0⟩ f (k 0)
  | succ j ih => rw [walk, ih]; exact next_near _ f _
theorem walk_far (f : ℤ) (k : ℕ → Super.Token) (j) : walk (⟨-2 ^ 29, 0, 0, 0, 0⟩ : ScanState) (fun t old => old.next true f (k t).height (k t).decay (k t).lift) (j + 1) = mem (Super.Low.walk f k j) := by
  induction j with
  | zero => exact next_far ⟨-2 ^ 29, 0, 0, 0, 0⟩ f (k 0)
  | succ j ih => rw [walk, ih]; exact next_far _ f _
theorem reads_near (a b : Super.Words) : (mem a).coefficient (mem b) = b.reads a := rfl
theorem reads_far (f : ℤ) (k : ℕ → Super.Token) (t j) : (mem (Super.Low.walk f k j)).coefficient (mem (Super.Low.walk f k t)) = Super.Low.reads (Super.Low.walk f k) t j := by
  have e : (Super.Low.walk f k j).near = Super.Low.step (Super.Low.walk f k) 13 j ∧ (Super.Low.walk f k j).far = Super.Low.step (Super.Low.walk f k) 21 j := by
    cases j <;> simp [Super.Low.step, Super.Low.carried, Super.Low.walk, Super.Low.next]
  simp only [ScanState.coefficient, mem, Super.Low.reads, e]
theorem largest_sup (f : ℕ → ℤ) (t) : largest f t = (range (t + 1)).sup' nonempty_range_add_one f := by
  induction t with
  | zero => simp [largest]
  | succ t ih => rw [largest, ih]; simp only [range_add_one (n := t + 1)]; rw [sup'_insert nonempty_range_add_one, max_comm]
theorem largest_ints (f : ℕ → ℤ) (t) : largest f t = Ints.largest f t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [largest, ih]; unfold Ints.largest; rw [Ints.first]; split <;> omega
theorem weights_eq (s : Vec ℤ) {t j} (le : j ≤ t) : Blockwise.weights ⟨8192, 2048, 22, 5⟩ s t j = Says.Menu.Distant.weight t s j := by
  simp only [Blockwise.weights, vec_get, falling_eq, largest_ints, Says.Reached.weight, Says.Reached.steps, Says.Reached.best, Says.Reached.start, Says.Reached.last, show 8192 * (t / 8192) ≤ 2048 * (j / 2048) ↔ 8192 * (t / 8192) ≤ j by omega]
  split; · rfl
  rw [min_eq_left (by omega)]; rfl
end KL.Eval.Hybrid
