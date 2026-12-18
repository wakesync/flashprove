-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.ReadingEq
import Proofs.Checks.ValidEq

/-! The page's Reed–Solomon symbols and answers are the kernel's. -/

noncomputable section
namespace Proofs.Iop
open Statements Check
open HashCore.F128 (p128)

theorem box_eq (s) : indicesWithin s = KL.box s := by induction s <;> simp [indicesWithin, KL.box, *]

theorem bytesOf_eq (s) (x : List ℕ → Scalar) : bytesOf 16 s x = KL.writeLeaf s x := by
  simp only [bytesOf, box_eq]; rfl

theorem writeLeaf_one {n} (pos : 0 < n) (x : List ℕ → Scalar) :
    KL.writeLeaf [n - 1] x = (List.range n).flatMap fun r => littleEndian 16 (x [r]).val := by
  simp [KL.writeLeaf, KL.box, Nat.sub_add_cancel pos, List.flatMap_assoc]; rfl

theorem writeLeaf_two (s) (x : List ℕ → Scalar) :
    KL.writeLeaf (1 :: s) x = KL.writeLeaf s (fun l => x (0 :: l)) ++ KL.writeLeaf s fun l => x (1 :: l) := by
  simp [KL.writeLeaf, KL.box, List.range_succ, List.flatMap_map]

/-- The sizes that every accepted system has. -/
structure Sized (S : KL.System p128) (spare : ℕ) : Prop where
  pt : S.pt = KL.Word.point
  spare : spare < S.rows
  tail : S.tail < S.code.len
  short : ∀ b, (S.codeAt b).n ≤ 2 ^ 35

variable {S : KL.System p128} {spare : ℕ} (Z : Sized S spare) (c : (List ℕ → Scalar) → Prop) (arrays : List Bytes → Arrays Scalar) {frame : Bytes}
include Z

theorem values_from {M : ℕ → ℕ → Scalar} {R : List ℕ → Scalar} (same : ∀ r < S.rows, ∀ k < S.code.len, M r k = R [k, r])
    {count i} (lt : i < count) (x : List ℕ → Scalar) (first) :
    (Before.formatOf S spare c arrays frame).values M (x [i]) first =
      KL.column S.rows (KL.clip [count - 1, S.rows - 1] fun l => KL.pastF (fun c => R (c :: l.tail)) first S.code.len (x [l.headD 0])) i := by
  have a : S.rows - spare + spare = S.rows := Nat.sub_add_cancel Z.spare.le
  have b : S.tail + (S.code.len - S.tail) = S.code.len := Nat.add_sub_cancel' Z.tail.le
  rw [KL.column, writeLeaf_one (Nat.zero_lt_of_lt Z.spare)]
  simp only [CommitmentFormat.values, Before.formatOf, a, b]
  refine List.flatMap_congr fun r m => ?_
  rw [List.mem_range] at m
  rw [KL.clip, if_pos (by simp; omega), Finset.sum_Ico_eq_sum_range]
  congr 2
  exact Finset.sum_congr rfl fun k n => by rw [same r m _ (by have := Finset.mem_range.1 n; omega)]; rfl

theorem values_eq {M : ℕ → ℕ → Scalar} {R : List ℕ → Scalar} (same : ∀ r < S.rows, ∀ k < S.code.len, M r k = R [k, r])
    {count i} (lt : i < count) (x : List ℕ → Scalar) :
    (Before.formatOf S spare c arrays frame).values M (x [i]) = KL.column S.rows (KL.encoded count S.code.len S.rows x R) i := by
  rw [values_from Z c arrays same lt]; simp only [KL.pastF, Nat.zero_add]; rfl

theorem symbol_eq {M : ℕ → ℕ → Scalar} {τ w} (same : ∀ r < S.rows, ∀ k < S.code.len, M r k = S.rowsOf τ w [k, r])
    (copy : Bool) {i} (lt : i < (S.codeAt copy).n) :
    (Before.formatOf S spare c arrays frame).symbol M i = KL.column S.rows (S.wordOf τ w copy) i := by
  refine Eq.trans ?_ (values_eq (frame := frame) Z c arrays same lt (KL.domLeaf S.toGround))
  have := Z.short copy
  have e : KL.domLeaf S.toGround [i] = S.pt i := if_pos (.cons (by omega) .nil)
  exact congrArg ((Before.formatOf S spare c arrays frame).values M) ((domain_eq i).trans (e.trans (congrFun Z.pt i)).symm)

theorem answer_eq {M : ℕ → ℕ → Scalar} {R : List ℕ → Scalar} (same : ∀ r < S.rows, ∀ k < S.code.len, M r k = R [k, r])
    {point : Bytes} (short : point.length ≤ 32) : (Before.formatOf S spare c arrays frame).answer M point =
      KL.writeLeaf [1, S.rows - 1] (KL.answersF S.code S.rows (KL.samplePoints p128 point) R) := by
  refine Eq.trans ?_ (writeLeaf_two _ _).symm
  refine congrArg₂ _ (Eq.trans ?_ (values_from (frame := frame) Z c arrays same (i := 0) (count := 2) (by omega) (KL.samplePoints p128 point) S.code.skip))
    (Eq.trans ?_ (values_from (frame := frame) Z c arrays same (i := 1) (count := 2) (by omega) (KL.samplePoints p128 point) S.code.skip))
  · rw [number_eq_old, KL.samplePoints, KL.clip, if_pos (by simp)]; rfl
  · rw [number_eq_old, KL.samplePoints, KL.clip, if_pos (by simp), List.take_of_length_le (by simp; omega)]; rfl

omit Z in
/-- The kernel's tails, from the page's padding. -/
def tailsOf (padding : ℕ → ℕ → Scalar) : List ℕ → Scalar := fun l => padding (l.getD 1 0) (l.headD 0)

omit Z in
/-- The kernel's spare rows, from the page's padding. -/
def spareOf (tail : ℕ) (padding : ℕ → ℕ → Scalar) : List ℕ → Scalar := fun l => padding (l.getD 1 0) (tail + l.headD 0)

/-- The padded matrix is the kernel's, for any array `w` that holds the secret and then the spare rows. -/
theorem matrix_eq (secret : (Before.formatOf S spare c arrays frame).Secret) {padding : ℕ → ℕ → Scalar} {τ w : List ℕ → Scalar}
    (tails : ∀ r < S.rows, ∀ k < S.tail, padding r k = τ [k, r])
    (own : ∀ r < S.rows - spare, ∀ k < S.code.len - S.tail, arrayOf secret.1 [k, r] = w [k, r])
    (rest : ∀ r < S.rows, S.rows - spare ≤ r → ∀ k < S.code.len - S.tail, padding r (S.tail + k) = w [k, r]) :
    ∀ r < S.rows, ∀ k < S.code.len, (Before.formatOf S spare c arrays frame).matrix secret padding r k = S.rowsOf τ w [k, r] := by
  intro r hr k hk
  rw [KL.System.rowsOf, KL.joined, KL.clip, if_pos (by simp; omega), CommitmentFormat.matrix]
  simp only [List.headD_cons, List.tail_cons]
  by_cases t : k < S.tail
  · rw [if_pos t, dif_neg fun h => absurd (show S.tail ≤ k from h.2.1) (by omega)]; exact tails r hr k t
  rw [if_neg t]
  by_cases s : r < S.rows - spare
  · have u : k - S.tail < S.code.len - S.tail := by omega
    rw [dif_pos ⟨s, not_lt.1 t, u⟩, ← own r s _ u, arrayOf, within, if_pos, dif_pos ⟨s, u⟩]; rfl
    exact .cons (Nat.le_sub_one_of_lt u) (.cons (Nat.le_sub_one_of_lt s) .nil)
  · rw [dif_neg fun h => s h.1, ← rest r hr (not_lt.1 s) _ (by omega), Nat.add_sub_cancel' (not_lt.1 t)]

end Proofs.Iop
