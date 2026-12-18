-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WordGen.lean: arrays that hold a draw of DistGen give its matrix, with the fast products. -/
import KL.WordK
import KL.DistGen
namespace KL.Run
open Finset KL.Dist KL.Word Cube Cube2

/-- D holds the draw z. -/
structure Deal.Holds (D : Deal) (m : Dist.Mat) {P : Dl} (h : m.S = P.M * 2 ^ (P.r + 1)) (z : Dr (Fin m.S) (Fin (2 ^ 16)) P) : Prop where
  sizes : D.k = P.r + 1 ∧ D.blocks = P.B ∧ D.half = m.A / 2
  slot : ∀ x : Fin m.S, D.sl x = 2 * ((slotE h).symm (z.1.1 x) : ℕ) + (z.1.2 x).toNat
  block : ∀ f, (D.block.getD (P.emb f) 0).toNat = (z.2.1 (P.emb f)).1
  letter : ∀ f (l : Fin 16), (D.letter.get! (16 * P.emb f + l)).toNat = z.2.2 f l % m.A
theorem entry_eq {D : Deal} {m : Dist.Mat} {P : Dl} {h z} (H : D.Holds m (P := P) h z) (x : Fin m.S) (t : Fin (P.B * 16)) :
    D.entry x t = m.part z x (finProdFinEquiv.symm t) := by
  obtain ⟨h1, -, h3⟩ := H.sizes
  have hs := H.slot x
  set y := (slotE h).symm (z.1.1 x)
  have hy : z.1.1 x = slotE h y := (Equiv.apply_symm_apply _ _).symm
  have e1 : D.sl x / 2 = y := by cases g : z.1.2 x <;> simp [g] at hs <;> omega
  have e2 : (1 - 2 * (D.sl x % 2 : ℕ) : ℤ) = if z.1.2 x then -1 else 1 := by cases g : z.1.2 x <;> simp [g] at hs ⊢ <;> omega
  have e3 : ((z.1.1 x).1 : ℕ) = y / 2 ^ (P.r + 1) := by rw [hy]; rfl
  have e4 (q : Fin (P.r + 1)) : (z.1.1 x).2 q = ((y : ℕ) % 2 ^ (P.r + 1)).testBit q := by rw [hy]; exact cubeOf_snd ..
  rw [Deal.entry, Deal.row, e1, e2, h1, Mat.part, Fintype.sum_prod_type, sum_eq_single (z.1.1 x).1 (fun c _ hc => by simp [hc.symm]) (by simp),
    ← finSuccEquivLast.sum_comp, mul_sum, ← e3, sum_range]
  refine sum_congr rfl fun q _ => ?_
  have e5 : (P.emb ((z.1.1 x).1, finSuccEquivLast q) : ℕ) = (z.1.1 x).1 * (P.r + 1 + 1) + q := by simp [Dl.emb, add_comm, mul_comm]
  have e6 : inHalf (P.r + 1) (y % 2 ^ (P.r + 1)) q = inH (z.1.1 x).2 (finSuccEquivLast q) := by
    induction q using Fin.lastCases with
    | last => simp [inHalf, inH, e4]
    | cast q => simp [inHalf, inH, e4, q.2.ne]
  have e7 := H.letter ((z.1.1 x).1, finSuccEquivLast q) t.modNat
  simp only [Deal.mix, ← e5, e6, H.block, Mat.letter, h3, ← Fin.val_inj, finProdFinEquiv_symm_apply, Fin.coe_divNat, ← e7, Fin.coe_modNat, true_and]
  split_ifs <;> simp
variable {A B C : Deal} {m : Dist.Mat} {z : m.T} {n : ℕ}
/-- **The plain matrix is that of DistGen.** -/
theorem entryK_eq (a : A.Holds m m.hP z.1) (b : B.Holds m m.hQ z.2.1) (c : C.Holds m m.hR z.2.2) (x : Fin m.S) (hx : x < n) (t : Fin m.sums) :
    entryK n A B C x t = m.K z x t := by
  simp only [entryK, Mat.K, hx, if_true, a.sizes.2.1, b.sizes.2.1]
  induction t using Fin.addCases with
  | left t => rw [Fin.addCases_left, ← entry_eq a, Fin.val_castAdd, if_pos (by omega)]
  | right t => induction t using Fin.addCases with
    | left t => rw [Fin.addCases_right, Fin.addCases_left, ← entry_eq b, Fin.val_natAdd, Fin.val_castAdd, if_neg (by omega), if_pos (by omega)]; congr 1; omega
    | right t => rw [Fin.addCases_right, Fin.addCases_right, ← entry_eq c, Fin.val_natAdd, Fin.val_natAdd, if_neg (by omega), if_neg (by omega)]; congr 1; omega
end KL.Run
