-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberIntsKit.lean: heads, lines and rows of the family ints, in a member's and in the frame's indices. Cf. VCV-io and ArkLib (Copyright (c) 2026 Quang Dao; Copyright (c) 2024-2026 ArkLib Contributors; Apache-2.0) for a part. -/
import KL.ReadInts
import KL.TransformerTables
import KL.MemberLines
import KL.MemberEnds
import KL.AllowDenseFormat
namespace KL.Eval.Transformer
open Finset KL.Eval.Int
open Ints (Layer word)
open Spec (Tensors Reach)
open Conditions (innerOver)
theorem listed_get {α} {n i} {f : ℕ → α} (d) (h : i < n) : (listed n f).getD i d = f i := by simp [listed, h]
theorem listed_length {α} (n) (f : ℕ → α) : (listed n f).length = n := by simp [listed]
theorem listed_eq {α} {n} {f : ℕ → α} {l : List α} (d) (a : l.length = n) (b : ∀ i < n, f i = l.getD i d) : listed n f = l :=
  List.ext_getElem (by simp [listed, a]) fun i u v => by simp [listed, b i (a ▸ v), v]
theorem split_at (n a : ℕ) {b : ℕ} (h : b < n) : (n * a + b) / n = a ∧ (n * a + b) % n = b := by
  have p := h.trans_le' (Nat.zero_le _); simp [Nat.mul_add_div p, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
theorem below {n a b m : ℕ} (h : b < n) (k : a < m) : n * a + b < n * m := by nlinarith
variable {x : Layer} {D h : ℕ} {H : Helpers}
theorem head_iff {key head f M g scale r ℓ} (lines : ∀ p < 2, ∀ c < 64, f (head ++ [p, c]) = g (128 * h + (64 * p + c)) ∧ ∀ j < 3, ∀ d < D, x key (head ++ [p, c] ++ [j, d]) = M.get (128 * h + (64 * p + c)) (D * j + d))
    (s : ∀ c < 64, x ("words/" ++ key) (head ++ [c]) = (scale.getD h []).getD c 0) (a : x "words/cap" [0] = H.κ ∧ x "words/often" [0] = H.μ ∧ x "words/root" [0] = H.ϱ)
    (b : x ("words/" ++ key ++ "_reach") head = r ∧ x ("words/" ++ key ++ "_length") head = ℓ) :
    HeadFits H D M g scale h r ℓ ↔ (IsUnsigned 40 r ∧ IsUnsigned 22 ℓ ∧ ∀ c < 64, IsUnsigned 16 ((scale.getD h []).getD c 0)) ∧ Conditions.Dense.HeadFits x D key head f := by
  have m {u : ℕ × ℕ} (k : u ∈ range 2 ×ˢ range 64) : u.1 < 2 ∧ u.2 < 64 := by simpa using k
  have i {u v} (k : u ∈ range 2 ×ˢ range 64) (l : v ∈ range 2 ×ˢ range 64) : innerOver .finest D (x key) (head ++ [u.1, u.2]) (head ++ [v.1, v.2]) = gaugedInner gaugeOfThree D (M.get (128 * h + (64 * u.1 + u.2))) (M.get (128 * h + (64 * v.1 + v.2))) :=
    inner_eq fun j y d z => ⟨(lines _ (m k).1 _ (m k).2).2 j y d z, (lines _ (m l).1 _ (m l).2).2 j y d z⟩
  simp only [HeadFits, Conditions.Dense.HeadFits, a, b]
  exact and_congr_right' (and_congr (forall₂_congr fun u k => by rw [i k k, s _ (m k).2]) (and_congr_left' (HasRadius.congr fun u k v l => by
    rw [i k l, s _ (m k).2, s _ (m l).2, (lines _ (m k).1 _ (m k).2).1, (lines _ (m l).1 _ (m l).2).1]).symm))
theorem table_eq (d) (y : ℤ) : Conditions.cellsValue (Ints.exp16 17 d) y = (ExpTable.exp16 17).at y := (Allow.DenseEq.cells_eq ..).trans (Int.cells_eq (Ints.exp16 17 d) rfl y).symm
theorem table_end (d) : 2 ^ (Ints.exp16 17 d).cell * (Ints.exp16 17 d).units.length = 2 ^ 22 := by cases d <;> decide
attribute [local instance] Menu.Depth.reach
variable [Menu.Depth]
/-- The frame has chunks just past 8,192. -/
abbrev Spanned : Prop := Menu.Depth.far ↔ 8192 < Menu.Depth.context
theorem Spanned.long (k : Spanned) : Reach.long = decide (1024 < Menu.Depth.context) := by
  revert k; unfold Spanned Menu.Depth.far Menu.Depth.context Menu.Depth.reach; cases Menu.Depth.grade <;> simp; omega
theorem Spanned.rows (k : Spanned) : rowsFor Menu.Depth.context = 32 * Reach.spans := by
  have := k.long; unfold rowsFor; rcases Reach.is with ⟨a, b, -⟩ | ⟨a, b, -⟩ <;> rw [b] <;> simp only [a] at this <;> split <;> simp_all; omega
end KL.Eval.Transformer
