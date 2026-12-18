-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenSteps.lean: steps lay an integer in one way, and a neuron is forced (after IntsSteps). -/
import KL.TenDeviceRules
namespace KL.Ten
open Finset Function Spec
open Ints hiding size Greedy fits stepRules stepValue neurons size_range size_short size_empty size_lays greedy value_plus value_minus
variable {W W' : World} {e : Env} {t : Cell} {q : ℕ → ℤ} {n last : ℕ} {S : Steps}

def size (q : ℕ → ℤ) (n : ℕ) : ℕ → List (ℕ × ℕ) → ℤ
  | _, [] => spell q 0 n
  | first, (bits, step) :: more => 2 ^ step * spell q first bits + size q n (first + bits) more
def Greedy (q : ℕ → ℤ) (n : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | first, (bits, step) :: more => (((∀ k < (more.headD (0, n)).1, q (first + bits + k) = 0) ∧ ∀ k < (more.headD (0, n)).2 - step, q (step + k) = 0) ∨
      ∀ k < bits, q (first + k) = 1) ∧ Greedy q n (first + bits) more
theorem size_range (h : Bits q last) (hn : n ≤ last) : ∀ l first, fits n last first l → 0 ≤ size q n first l ∧ size q n first l ≤ 2 ^ n + l.length * 2 ^ 30
  | [], _, _ => by have := h.spell 0 n; simp only [size, List.length_nil]; omega
  | (bits, step) :: more, first, f => by
    simp only [fits, decide_eq_true_eq] at f
    have := size_range h hn more _ f.2.2.2.2.2
    have a := h.spell first bits
    have := mul_nonneg (two_pow_pos step).le a.1
    have := (mul_le_mul_of_nonneg_left a.2.le (two_pow_pos step).le).trans (pow_add (2 : ℤ) step bits ▸ two_pow_le (m := 30) (by omega))
    simp only [size, List.length_cons]; omega
theorem size_short {first bits step more} (f : fits n last first ((bits, step) :: more)) (z : ∀ k < (more.headD (0, n)).2 - step, q (step + k) = 0) :
    spell q 0 (more.headD (0, n)).2 = spell q 0 step := by
  simp only [fits, decide_eq_true_eq] at f
  rw [← Nat.add_sub_cancel' f.2.2.1, spell_add, zero_add, spell_zeros z]; simp
theorem size_empty : ∀ l first, fits n last first l → Greedy q n first l → (∀ k < (l.headD (0, n)).1, q (first + k) = 0) → size q n first l = spell q 0 (l.headD (0, n)).2
  | [], _, _, _, _ => rfl
  | (bits, step) :: more, first, f, g, z => by
    have f' := f
    simp only [fits, decide_eq_true_eq] at f'
    have a := g.1.resolve_right fun a => by have := a 0 f'.1; have := z 0 f'.1; omega
    rw [size, spell_zeros (n := bits) z, size_empty more _ f'.2.2.2.2.2 g.2 a.1, size_short f a.2]; simp
theorem size_lays (h : Bits q last) (hn : n ≤ last) : ∀ l first, fits n last first l → Greedy q n first l →
    left l (size q n first l) = spell q 0 n ∧ ∀ k, first + k < last → stepBit l (size q n first l) k = q (first + k)
  | [], _, f, _ => ⟨rfl, fun k hk => by simp [fits] at f; omega⟩
  | (bits, step) :: more, first, f, g => by
    have f' := f
    simp only [fits, decide_eq_true_eq] at f'
    have a := h.spell first bits
    have key : taken bits step (size q n first ((bits, step) :: more)) = spell q first bits := by
      rw [taken, size]
      rcases g.1 with z | z
      · rw [size_empty more _ f'.2.2.2.2.2 g.2 z.1, size_short f z.2, h.floor (add_comm _ _)]; omega
      · have : spell q first bits = 2 ^ bits - 1 := by
          have := spell_flip q first bits
          rw [spell_zeros fun k m => by rw [z k m, sub_self]] at this; omega
        have := Int.le_ediv_of_mul_le (a := spell q first bits) (two_pow_pos step) (b := 2 ^ step * spell q first bits + size q n (first + bits) more)
          (by have := (size_range h hn more _ f'.2.2.2.2.2).1; linarith)
        omega
    have ih := size_lays h hn more _ f'.2.2.2.2.2 g.2
    simp only [left, stepBit, key]
    rw [size, add_sub_cancel_left]
    refine ⟨ih.1, fun k hk => ?_⟩
    split_ifs with c
    · exact (h.bit_spell c).symm
    · rw [ih.2 _ (by omega)]; congr 1; omega
theorem greedy (h : Bits q last) (hn : n ≤ last) (hl : last ≤ 100) {σ : ℤ} (hσ : σ * σ = 1) (h1 : ∀ k, t.bits W e k - t.bits W e n = σ * q k) (h2 : ∀ k, 1 - t.bits W e n - t.bits W e k = σ * (1 - q k)) :
    ∀ l first, fits n last first l → Zero (stepRules t n first l) W e → Greedy q n first l
  | [], _, _, _ => trivial
  | (bits, step) :: more, first, f, z => by
    simp only [fits, decide_eq_true_eq] at f
    simp only [stepRules, zero_cons, Ex.val_mul, Ex.val_add, Ex.val_upTo, Ex.val_sub, Cell.val_plane, Ex.val_one, h1, h2, ← mul_sum, ← mul_add] at z
    refine ⟨?_, greedy h hn hl hσ h1 h2 more _ f.2.2.2.2.2 z.2⟩
    have a : Bits (fun k => q (first + bits + k)) (more.headD (0, n)).1 := fun k m => h _ (by omega)
    have b : Bits (fun k => q (step + k)) ((more.headD (0, n)).2 - step) := fun k m => h _ (by omega)
    have c : Bits (fun k => 1 - q (first + k)) bits := fun k m => by have := h (first + k) (by omega); dsimp only; omega
    have a' := a.sum; have b' := b.sum; have c' := c.sum
    have z := z.1
    rw [mul_mul_mul_comm, hσ, one_mul] at z
    rcases never (A := 200) (B := 100) z (by rw [abs_le]; omega) (by rw [abs_le]; omega) with z | z
    · exact .inl ⟨zero_of_sum a (by omega), zero_of_sum b (by omega)⟩
    · exact .inr fun k m => by have := zero_of_sum c z k m; omega
theorem value_plus (s : t.bits W e n = 0) : ∀ l first, (stepValue t n first l).val W e = size (t.bits W e) n first l
  | [], _ => by simp [stepValue, size, s]
  | (_, _) :: more, _ => by simp [stepValue, size, s, value_plus s more]
theorem value_minus (s : t.bits W e n = 1) : ∀ l first, (stepValue t n first l).val W e = -1 - size (fun k => 1 - t.bits W e k) n first l
  | [], _ => by simp [stepValue, size, s, spell_flip]; ring
  | (_, _) :: more, _ => by simp [stepValue, size, s, value_minus s more, spell_flip]; ring
theorem Steps.left_lt (S : Steps) : S.left < S.planes := by unfold planes; omega
theorem size_plane (ok : S.ok) (h : Bits q S.planes) (s : q S.left = 0) (g : Greedy q S.left (S.left + 1) S.stages) {k} (hk : k < S.planes) : S.size (size q S.left (S.left + 1) S.stages) k = q k := by
  have l := S.left_lt
  have := size_lays h l.le S.stages _ (of_decide_eq_true ok).2.2.2.2.2 g
  rw [Steps.size, this.1]
  split_ifs with a b
  · simpa using (h.bit_spell (first := 0) a).symm
  · rw [b, s]
  · rw [this.2 _ (by omega)]; congr 1; omega
theorem steps_lay (ok : S.ok) {w} (h : Bits (t.bits W e) (S.planes + w)) (z : Zero (stepRules t S.left (S.left + 1) S.stages) W e) :
    |(stepValue t S.left (S.left + 1) S.stages).val W e| ≤ 2 ^ 41 ∧ ∀ k < S.planes, t.bits W e k = S.plane ((stepValue t S.left (S.left + 1) S.stages).val W e) k := by
  have l := S.left_lt; have o := of_decide_eq_true ok; have p := two_pow_le o.1
  replace h : Bits (t.bits W e) S.planes := fun k m => h k (by omega)
  rcases h _ l with s | s
  · have g := greedy h l.le o.2.1 (σ := 1) (by simp) (by simp [s]) (by simp [s]) _ _ o.2.2.2.2.2 z
    have := size_range h l.le _ _ o.2.2.2.2.2
    rw [value_plus s]
    exact ⟨by rw [abs_le]; omega, fun k hk => by rw [Steps.plane, if_neg (by omega), size_plane ok h s g hk]⟩
  · have h' : Bits (fun k => 1 - t.bits W e k) S.planes := fun k m => by have := h k m; dsimp only; omega
    have g := greedy h' l.le o.2.1 (σ := -1) (by simp) (by simp [s]) (by simp [s]) _ _ o.2.2.2.2.2 z
    have := size_range h' l.le _ _ o.2.2.2.2.2
    rw [value_minus s]
    exact ⟨by rw [abs_le]; omega, fun k hk => by rw [Steps.plane, if_pos (by omega), sub_sub_cancel, size_plane ok h' (by simp [s]) g hk]; simp⟩
theorem Steps.plane_bits (S : Steps) (x n) : Bits (S.plane x) n := fun k _ => by
  have s : ∀ l z k, stepBit l z k = 0 ∨ stepBit l z k = 1 := fun l => by
    induction l with
    | nil => simp [stepBit]
    | cons a l ih => intro z k; unfold stepBit; split_ifs; exacts [bit_bits _ _ _ k.lt_succ_self, ih ..]
  have p (z) : S.size z k = 0 ∨ S.size z k = 1 := by unfold size; split_ifs; exacts [bit_bits _ _ _ k.lt_succ_self, .inl rfl, s ..]
  have := p x; have := p (-1 - x); unfold plane; omega
/-- The sum of a form's coefficients' sizes. -/
def Steps.mass (S : Steps) (c : ℕ → ℤ) : ℤ := ∑ k ∈ range (S.planes + 1), |c k|
theorem Steps.abs_form {c p : ℕ → ℤ} (h : Bits p S.planes) : |S.form c p| ≤ S.mass c :=
  (abs_add_le' le_rfl ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun k m => by rcases h k (mem_range.1 m) with h | h <;> simp [h]))).trans_eq ((add_comm ..).trans (sum_range_succ' (|c ·|) _).symm)
theorem Steps.abs_curve (c : ℕ → ℕ → ℤ) (x) : |S.curve c x| ≤ S.mass (c 0) * S.mass (c 1) + S.mass (c 2) :=
  abs_add_le' (abs_mul_le (abs_form (S.plane_bits _ _)) (abs_form (S.plane_bits _ _))) (abs_form (S.plane_bits _ _))
variable {B : Batch} {i : ℕ} {half : String} {g j : Ix} {gate times : Ex} {coef : ℕ → ℕ → Ex} {D : Data}
theorem neurons_forced (ok : S.ok) (hW : Based D W) (h : (neurons B i half g j gate S coef times).own.At W e) {G U x : ℤ} {c : ℕ → ℕ → ℤ} (hG : prime ∣ gate.val W e - G) (hG' : |G| ≤ 2 ^ 40)
    (hU : W ⟨.cell, i, half ++ "u"⟩ (vals e (B.token ++ [g, j])) = U) (hU' : |U| ≤ 2 ^ 40) (ht : 0 ≤ times.val W e ∧ times.val W e ≤ 127) (hx : 96 * G = (1 + times.val W e) * x)
    (hc : ∀ f < 3, (∀ k ≤ S.planes, (coef f k).val W e = c f k) ∧ S.mass (c f) ≤ 2 ^ 40) :
    W ⟨.cell, i, half ++ "h"⟩ (vals e (B.token ++ [g, j])) = S.neuron c x U := by
  obtain ⟨b, z⟩ := tab_at h
  have o := of_decide_eq_true ok
  have hh := whole_at h (.head _)
  simp only [zero_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_ofNat, Ex.val_one, val_held, ixs_cell, val_pow2, Ex.val_upTo, Cell.val_plane, Cell.val_number, hU] at z hh
  obtain ⟨z0, za, zb, zs, zh, z⟩ := z
  obtain ⟨x1, x2⟩ := steps_lay ok b z
  generalize (stepValue _ _ _ S.stages).val W e = y at *
  have m := abs_le.1 (abs_mul_le (x := 1 + times.val W e) (A := 128) (by rw [abs_le]; omega) x1)
  have hy := zero_of_le (z0.sub (hG.mul_left 96)) (by rw [abs_le] at hG'; omega) (by rw [abs_le] at hG'; omega)
  obtain rfl : x = y := mul_left_cancel₀ (a := 1 + times.val W e) (by omega) (by omega)
  have f (f) (hf : f < 3) : (coef f 0).val W e + ∑ k ∈ range S.planes, (coef f (k + 1)).val W e * (cell i (half ++ "neurons") (B.token ++ [g, j])).bits W e k = S.form (c f) (S.plane x) :=
    congrArg₂ _ ((hc f hf).1 0 (by omega)) (sum_congr rfl fun k m => by rw [x2 k (mem_range.1 m), (hc f hf).1 _ (mem_range.1 m)])
  have a (f) (hf : f < 3) := (Steps.abs_form (c := c f) (S.plane_bits x _)).trans (hc f hf).2
  rw [f _ (by omega)] at za zb zs
  rw [eq_of_small za (hW.small ..) ((a 0 (by omega)).trans (by norm_num)), eq_of_small zb (hW.small ..) ((a 1 (by omega)).trans (by norm_num))] at zs
  have a3 := abs_add_le' (abs_mul_le (a 0 (by omega)) (a 1 (by omega))) (a 2 (by omega))
  rw [eq_of_small zs (hW.small ..) (a3.trans (by norm_num))] at zh
  have a4 := abs_le.1 (abs_mul_le a3 hU')
  have r := b.spell S.planes S.shift
  have p := two_pow_le o.2.2.2.2.1; have := two_pow_le (Nat.sub_le S.shift 1); have := two_pow_pos (S.shift - 1)
  have := abs_le.1 (abs_mul_le ((abs_of_pos (two_pow_pos _)).trans_le p) hh)
  have := zero_of_le zh (by omega) (by omega)
  exact round_eq b (sub_eq_zero.1 this)
theorem neurons_one (ok : S.ok) {Format : Tensors → Prop} (hn : half = "" ∨ half = "routed_") (hg : ∀ n ∈ gate.names, n ∉ (neurons B i half g j gate S coef times).cell.table :: (neurons B i half g j gate S coef times).inner)
    (hc : (∀ f k, ∀ n ∈ (coef f k).names, n.kind ≠ .cell) ∧ ∀ n ∈ times.names, n.kind ≠ .cell) (ht : ∀ W e, Ok e → Based D W → 0 ≤ times.val W e ∧ times.val W e ≤ 127) :
    (neurons B i half g j gate S coef times).One D Format := by
  intro W W' e he hW _ _ same h h' k hk
  have o := of_decide_eq_true ok
  have ht := ht _ e he hW
  have hg := gate.val_congr e fun n m => same n (hg n m)
  have hw (n : Nm) (m : n.kind ≠ .cell) : W' n = W n := same _ (by cases n; simp_all [neurons, tab, cell])
  have h1 (f k) := (coef f k).val_congr e fun n m => hw n (hc.1 f k n m)
  have h2 := times.val_congr e fun n m => hw n (hc.2 n m)
  have hu : W' ⟨.cell, i, half ++ "u"⟩ = W ⟨.cell, i, half ++ "u"⟩ := same _ (by rcases hn with rfl | rfl <;> simp [neurons, tab, cell])
  obtain ⟨b, z⟩ := tab_at h
  obtain ⟨b', z'⟩ := tab_at h'
  have p := two_pow_le o.2.2.2.2.1
  have hh := abs_le.1 (abs_mul_le ((abs_of_pos (two_pow_pos _)).trans_le p) (whole_at h (.head _)))
  have hh' := abs_le.1 (abs_mul_le ((abs_of_pos (two_pow_pos _)).trans_le p) (whole_at h' (.head _)))
  simp only [zero_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_ofNat, Ex.val_one, val_held, ixs_cell, val_pow2, Ex.val_upTo, Cell.val_plane, Cell.val_number, h1, h2, hu, hg] at z hh z' hh'
  obtain ⟨z0, za, zb, zs, zh, z⟩ := z
  obtain ⟨z0', za', zb', zs', zh', z'⟩ := z'
  obtain ⟨x1, x2⟩ := steps_lay ok b z
  obtain ⟨y1, y2⟩ := steps_lay ok b' z'
  generalize (stepValue _ _ _ S.stages).val W e = x at *
  generalize (stepValue _ _ _ S.stages).val W' e = y at *
  have : prime ∣ (1 + times.val W e) * (y - x) := by have := z0.sub z0'; rwa [sub_sub_sub_cancel_left, ← mul_sub] at this
  obtain rfl : y = x := by
    have := never (A := 128) (B := 2 ^ 42) this (by rw [abs_le]; omega) (by rw [abs_le] at *; omega)
    omega
  have low (k) (hk : k < S.planes) := (y2 k hk).trans (x2 k hk).symm
  by_cases c : k < S.planes
  · exact low k c
  have e (c : ℕ → ℤ) : ∑ k ∈ range S.planes, c k * (cell i (half ++ "neurons") (B.token ++ [g, j])).bits W' e k = _ := sum_congr rfl fun k m => by rw [low k (mem_range.1 m)]
  simp only [e] at za' zb' zs'
  rw [← Int.modEq_iff_dvd] at za zb zs zh za' zb' zs' zh'
  have s := (zs.symm.trans (((za.symm.trans za').mul (zb.symm.trans zb')).add_right _)).trans zs'
  have := ((zh.symm.sub zh'.symm).trans ((((s.mul_right _).add_right _).sub_right _).sub_right _)).dvd
  have r := b.spell S.planes S.shift
  have r' := b'.spell S.planes S.shift
  have := zero_of_le this (by omega) (by omega)
  exact b.inj b' (split_inj (q := W ⟨.cell, i, half ++ "h"⟩ _) (q' := W' ⟨.cell, i, half ++ "h"⟩ _) (by linarith) r r').1 (by omega) hk
end KL.Ten
