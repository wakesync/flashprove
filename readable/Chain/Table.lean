-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The look-up table at a point. -/
import Chain.Held
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Chain
open Finset Direct
open Model hiding heads
open Bfloat (heads source coordinates)
local notation "𝔽" => Direct.F
theorem getD_range {n i} {f : ℕ → ℤ} (h : i < n) : ((List.range n).map f).getD i 0 = f i := by simp [h]
variable [Setting] [M : Far] {eq : List ArrV}
def CodeShaped (eq : List ArrV) (ofKey : Bool) : Prop := eq.map (·.shape) = (ranks ofKey ++ [8, 16]).map ([·])
omit [Setting] in
theorem ranks_eq (o) : ranks o = (ranks o).head! :: if isTotal then [4] else [] := by
  unfold ranks; cases isTotal <;> cases o <;> rfl
theorem overAll_atCode (o) (u : List ℕ → 𝔽) (v) (e : ∀ i, InBox i (ranks o ++ [8, 16]) → u i = atCode v i) :
    overAll (ranks o ++ [8, 16]) u = overCodes o v := by
  rw [overAll_congr e, ranks_eq]; unfold overCodes atCode downs; cases isTotal <;> simp
theorem CodeShaped.cases {o} (h : CodeShaped eq o) : if isTotal then ∃ a d u v, eq = [a, d, u, v] else ∃ a u v, eq = [a, u, v] := by
  have := congrArg List.length h; rw [ranks_eq] at this; revert this
  rcases eq with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> cases isTotal <;> simp
omit [Setting] in
theorem code_cases {o i} (b : InBox i (ranks o ++ [8, 16])) : ∃ a < (ranks o).head!, ∃ d < downs, ∃ h < 8, ∃ l < 16,
    i = if isTotal then [a, d, h, l] else [a, h, l] := by
  rw [ranks_eq] at b; unfold downs; revert b; cases isTotal
  · rintro (_ | ⟨a, _ | ⟨h, _ | ⟨l, ⟨⟩⟩⟩⟩); exact ⟨_, a, 0, one_pos, _, h, _, l, rfl⟩
  · rintro (_ | ⟨a, _ | ⟨d, _ | ⟨h, _ | ⟨l, ⟨⟩⟩⟩⟩⟩); exact ⟨_, a, _, d, _, h, _, l, rfl⟩
theorem eqCode_eq {o i} (h : CodeShaped eq o) (b : InBox i (ranks o ++ [8, 16])) : (eq.zipWith (· [·]) i).prod = atCode (eqCode eq) i := by
  obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := code_cases b; have := h.cases; unfold atCode eqCode; revert this; cases isTotal
  exacts [fun ⟨_, _, _, e⟩ => by simp [e, mul_assoc], fun ⟨_, _, _, _, e⟩ => by simp [e, mul_assoc]]
omit M in
theorem makes_dense {shape values} : Makes (dense.V shape values) fun y => ∀ i, InBox i shape → y i = values.getD (digits.V (i.zip shape)) 0 :=
  makes_given_dense.mono fun y h i b => by
    have : KL.flat (tops shape) i = digits.V (i.zip shape) ∧ KL.volume (tops shape) = shape.prod := by
      clear h; induction b with
      | nil => exact ⟨rfl, rfl⟩
      | cons a b ih => rw [digitsV_cons _ _ b, ← ih.1, List.prod_cons, ← ih.2]; simp [KL.flat, KL.volume, tops, mul_comm]; omega
    rw [h.2 i (List.forall₂_map_right_iff.2 (b.imp fun _ _ => Nat.le_sub_one_of_lt)), this.1]
    by_cases c : digits.V (i.zip shape) < values.length <;> simp [c, cast_signed]
omit M in
theorem makes_define {a : ArrV} : Makes (V.define a) fun y => y.shape = a.shape ∧ ∀ i, InBox i a.shape → y i = a i :=
  .pure ⟨rfl, fun _ b => if_pos (List.forall₂_map_right_iff.2 (b.imp fun _ _ => Nat.le_sub_one_of_lt))⟩
theorem makes_productsAt {high low : ArrV} : let n := if isTotal then 16 else 27; Makes (productsAt.V high low) fun y => y.shape = [n + 1, 8, 16] ∧
    ∀ k ≤ n, ∀ u < 8, ∀ v < 16, y [k, u, v] = ∑ h ∈ range 8, ∑ l ∈ range 16,
      high [h] * low [l] * (if k = n then 0 else KL.Far.rounded (16 * h + l) (16 * u + v) k : ℤ) := by
  unfold productsAt.V; generalize (if isTotal then 16 else 27) = n, big : 2 ^ 14 = N
  refine makes_dense.bind fun y e => makes_define.bind fun z ⟨s, t⟩ => .pure ⟨s, fun k a u b v c => ?_⟩
  rw [t _ (by simp; omega)]; simp only [onFirst_cons, onNone_nil]
  refine sum_congr rfl fun h d => sum_congr rfl fun l f => ?_
  rw [mem_range] at d f
  rw [e _ (by simp; omega), show digits.V _ = 16 * (8 * (16 * (8 * k + h) + l) + u) + v by simp [digits.V],
    getD_range (by rw [← big]; omega), ← big]
  congr <;> omega
omit M in
theorem makes_pick {n size} {f : Fin n → ℕ} : Makes (V.given [n, size] (.pick (.ofFn f))) fun y => ∀ i lt (x : ℕ → 𝔽), f ⟨i, lt⟩ < size →
    ∑ k ∈ range size, y [i, k] * x k = x (f ⟨i, lt⟩) := makes_given_pick.mono fun y u i lt x m => by
  rw [sum_congr rfl (g := fun k => if k = f ⟨i, lt⟩ then x k else 0) fun k c => by simp [u i lt k (mem_range.1 c), lt]]; simp [m]
def Tables (eq : List ArrV) (table : 𝔽 → Direct.V LeafV) : Prop := ∀ c, Makes (table c) fun y => y.shape = ranks true ++ [8, 16] ∧
    ∀ i, InBox i y.shape → y i = atCode (fun b e u v => c * overCodes false fun a d h l =>
      eqCode eq a d h l * linkAt (downs * a + d + (downs * b + e)) (16 * h + l) (16 * u + v)) i
theorem makes_tableAt (h : CodeShaped eq false) : Makes (tableAt.V eq) (Tables eq) := by
  obtain ⟨on, high, low, e⟩ : ∃ on high low, eq.splitAt (eq.length - 2) = (on, [high, low]) ∧ eq = on ++ [high, low] := by
    have := h.cases; split at this
    exacts [let ⟨a, d, _, _, e⟩ := this; ⟨[a, d], _, _, by rw [e]; exact ⟨rfl, rfl⟩⟩, let ⟨a, _, _, e⟩ := this; ⟨[a], _, _, by rw [e]; exact ⟨rfl, rfl⟩⟩]
  unfold tableAt.V; rw [e.1]; refine makes_productsAt.bind fun rows ⟨s, row⟩ => ?_
  extract_lets a b n first bySum
  refine makes_pick.bind fun shift sh => ?_
  extract_lets jp
  refine (fun fin : ∀ whole : ℕ → Values, (∀ i < a.prod * b.prod, ∀ u < 8, ∀ v < 16, let k := i / b.prod + i % b.prod; whole i [u, v] = ∑ h ∈ range 8, ∑ l ∈ range 16,
      high [h] * low [l] * if isTotal ∧ 277 ≤ k then 2 ^ (k - 277) * (128 + (16 * h + l : ℕ)) * (128 + (16 * u + v : ℕ)) else 0) →
      Makes (jp whole) (Tables eq) => ?_) fun whole w => .pure fun c => makes_define.mono fun z ⟨s', t⟩ => ⟨s', fun i box => ?_⟩
  · clear_value jp; split <;> rename_i t
    · exact fin _ fun _ _ _ _ _ _ => by simp [show isTotal = false by simpa using t]
    refine makes_pick.bind fun power po => makes_dense.bind fun powers ps => makes_dense.bind fun size sz => fin _ fun i lt u hu v hv => ?_
    replace t : isTotal = true := by simpa using t
    replace sz h l (x : h < 8) (y : l < 16) : size [h, l] = 128 + (16 * h + l : ℕ) := by
      rw [sz _ (by simp [x, y]), show digits.V _ = 16 * h + l by simp [digits.V], List.getD_eq_getElem _ _ (by simp; omega)]; simp
    intro k; have few : k - 276 < 260 := by revert k lt; simp [a, b, ranks, t]; omega
    simp only [mul_assoc, ← mul_sum]; rw [po i lt _ few, ps _ (by simpa), show digits.V _ = k - 276 by simp [digits.V, k]]
    clear_value k; simp only [t, true_and, mul_sum]
    refine sum_congr rfl fun _ x => sum_congr rfl fun _ y => ?_
    rw [sz _ _ (mem_range.1 x) (mem_range.1 y), sz _ _ hu hv]; split
    · rw [show k - 276 = k - 277 + 1 by omega, List.getD_cons_succ, getD_range ((Nat.sub_succ_lt_self _ _ ‹_›).trans_le (Nat.le_of_lt_succ few))]; push_cast; ring
    · simp [show k - 276 = 0 by omega]
  have core i (lt : i < a.prod * b.prod) u (hu : u < 8) v (hv : v < 16) : ∑ k ∈ range (n + 1), shift [i, k] * rows [k, u, v] + whole i [u, v] =
      ∑ h ∈ range 8, ∑ l ∈ range 16, high [h] * low [l] * linkAt (i / b.prod + i % b.prod) (16 * h + l) (16 * u + v) := by
    have : n = if isTotal then 16 else 27 := by simp [n, s]
    rw [← this] at row
    rw [sh i lt (rows [·, u, v]) (by dsimp only; split <;> omega), row _ (by dsimp only; split <;> omega) u hu v hv, w i lt u hu v hv]
    simp only [← sum_add_distrib, ← mul_add, linkAt, ← this]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg (_ * ·) (congrArg (· + _) ?_)
    generalize i / b.prod + i % b.prod = k; unfold first; congr 1; split_ifs <;> first | rfl | omega
  rw [s'] at box; rw [t i box]; clear t s' w sh row jp bySum; clear_value n
  obtain ⟨x, hx, y, hy, u, hu, v, hv, rfl⟩ := code_cases box
  have := h.cases; replace e := e.2; revert this hx hy core
  simp only [a, b, atCode, overCodes, eqCode, ranks, downs]; cases isTotal <;> intro core hx hy
  · rintro ⟨p, _, _, rfl⟩; obtain ⟨rfl, ⟨⟩⟩ := List.append_inj' (s₁ := [p]) e rfl
    simp [digits.V, mul_sum] at core hx ⊢; refine sum_congr rfl fun j m => ?_; rw [mem_range] at m
    rw [core _ (by omega) u hu v hv, show _ / 27 + _ % 27 = j + x by omega]; simp only [mul_sum, mul_assoc]
  · rintro ⟨p, q, _, _, rfl⟩; obtain ⟨rfl, ⟨⟩⟩ := List.append_inj' (s₁ := [p, q]) e rfl
    simp [digits.V, mul_sum] at core hx hy ⊢; refine sum_congr rfl fun j m => sum_congr rfl fun k m' => ?_; rw [mem_range] at m m'
    rw [core _ (by omega) u hu v hv, show _ / 264 + _ % 264 = 4 * j + k + (4 * x + y) by omega]; simp only [mul_sum, mul_assoc]
end Readable.Chain
