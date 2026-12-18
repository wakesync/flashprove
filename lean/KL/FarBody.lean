-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarBody.lean: the far function's layers are forced, and its plates and coded tables have one setting. -/
import KL.FarAttend
import KL.Bf16Body
import KL.Bf16Plates
namespace KL.Far
open Finset Function Spec Nemotron Bf16 Dy Lin
variable {P : Setting} {Z : Frame} {B : Seats} {b b' : ℕ → ℤ}

/-- **The body's rules force the function.** -/
theorem forces (ok : P.ok Z B) : Forces P Z B := by
  intro Y W L u e n hA he based b h f hn hu t ht
  have K := (known based).beside b.same; have r := rows_lt ok he
  have lay (i) (hi : i < Z.layers) {R} (m) := (h.of_all (.tail _ (.tail _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))).of_all (R := R) m
  have C (i) (hi : i < Z.layers) : Ground P Z B Y W L i (numbers W.weights i) := ⟨ok, hA, K, b, spelled_out b (lay i hi (.head _))⟩
  have b' : Beside (Bf16.longData Z B.toBatch) W L := ⟨b.same, fun q m => b.data q (List.mem_append_left _ (List.mem_append_left _ m))⟩
  have all (i) : i ≤ Z.layers → ∀ r ≤ t, ∀ e', Row B f r e' → (streamEx Z B.toBatch i).val L e' = stream Z B.rows (numbers W.weights) u i r (e' Z.d) := by
    induction i with
    | zero => exact fun _ r _ e' H => by reals [streamEx, H.tok]; exact hu _ (by omega) _ (by have := H.ok Z.d; have := ok.1.1; simp at *; omega)
    | succ i ih =>
      exact fun hi r _ => second_forced (C i hi).basis (fun R m => lay i hi (.tail _ (List.mem_append_right _ m))) (have E := Early.of fun R m => lay i hi (.tail _ (List.mem_append_left _ (List.mem_append_left _ m)))
        middle_forced (C i hi) E.1 E.2.1 E.2.2 (fun R m => lay i hi (.tail _ (List.mem_append_left _ (List.mem_append_right _ m)))) hn (by omega) fun r _ => ih (by omega) r (by omega))
  intro i hi
  have at' := ok.2.1.at_row hA r.2.2.1 r.2.2.2.1 r.1
  simp only [Seats.at', List.cons.injEq] at at'
  have H : Row B f t e := ⟨he, at'.1.symm, at'.2.1.symm, at'.2.2.1.symm⟩
  unfold probedEx probed; split_ifs with c
  · exact normed_forced b' ok.1.1 (lay i c (.tail _ (.head _))) (all i hi t le_rfl) ((C i c).basis.weights ("numbers1", _) (by simp [Bf16.shapes, each])) ((C i c).basis.weights ("gain1", _) (by simp [Bf16.shapes, each])) e H
  · obtain rfl : i = Z.layers := by omega
    exact normed_forced b' ok.1.1 (h.of_all (.tail _ (.head _))) (all _ hi t le_rfl) (spelled_out b (h.of_all (.head _)) _ (.head _)) (spelled_out b (h.of_all (.head _)) _ (.tail _ (.head _))) e H

/-- **Each plate has one setting.** -/
theorem plates_one : ∀ t ∈ plates, t.One := by
  simp only [plates, List.map, List.forall_mem_append, List.forall_mem_cons]
  exact ⟨⟨single_one (X' := 0) (by listed) (by decide +kernel) nofun, single_one (X' := 0) (by listed) (by decide +kernel) nofun, nofun⟩, fun t m => Bf16.plates_one t (List.mem_of_mem_drop m)⟩
theorem Coded.same {h l p r h' l' p' r'} (c : Coded P b h l p r) (c' : Coded P b' h' l' p' r') (e : ∀ f ∈ P.code.hashed, f.val b' = f.val b) : Alike b b' 0 P.code.width := by
  obtain ⟨x, a1, a2, a3, a4, -, f, t⟩ := c; obtain ⟨x', b1, b2, b3, b4, -, f', t'⟩ := c'
  cases k : P.total <;> simp only [Setting.code, k, if_true, Bool.false_eq_true, if_false, First.code, Total.code, List.forall_mem_append] at x x' a1 a2 a3 a4 b1 b2 b3 b4 e ⊢
  · obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := e
    obtain rfl := spelled_same a2 b2 e1; obtain rfl := spelled_same a1 b1 e2; obtain rfl := spelled_same a3 b3 e3
    have e5 := e5 _ (.head _); rw [a4.weighed, b4.weighed] at e5
    have f := f k; have f' := f' k
    have z {b} (x : Bits b 75) (s : spell b 67 8 = 0) (k : Fin 8) := x.zero s k.2 (by omega)
    simp [spelled, planes, List.range_succ, show Nat.size 27 = 5 from rfl] at e4
    have : r' = r ∧ Alike b b' 67 8 := by
      by_cases r0 : r = 0
      · obtain rfl : r' = r := by simpa [r0] using e5
        simp only [State.among a4, State.among b4, add_right_inj] at e4
        exact ⟨rfl, fun k _ _ => by interval_cases k <;> simp only [e4]⟩
      have u := z x (f.2.2.2.1 (by omega)); have u' := z x' (f'.2.2.2.1 (by split_ifs at e5 <;> simp at e5; omega))
      simp only [Fin.forall_fin_succ] at u u'; simp at u u'
      exact ⟨(spelled_same a4 b4 (by simpa [spelled, List.range_succ, show Nat.size 27 = 5 from rfl, u, u'] using e4)), fun k _ _ => by interval_cases k <;> simp only [u, u']⟩
    obtain ⟨rfl, y⟩ := this
    exact ((((((State.alike a1 b1).trans (State.alike a2 b2)).trans (alike_of x x' 30 4 (by rw [f.2.2.2.2, f'.2.2.2.2]))).trans (State.alike a3 b3)).trans (State.alike a4 b4)).trans y :)
  · obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := e
    obtain rfl := spelled_same a2 b2 e1; obtain rfl := spelled_same a3 b3 e3; obtain rfl := spelled_same a4 b4 e4
    have t := t k; have t' := t' k
    simp only [List.forall_mem_map, List.mem_range, a1.weighed, b1.weighed] at e2
    obtain rfl : h' = h := by
      by_cases h0 : h = 0; · omega
      simp only [h0, show h' ≠ 0 by omega, if_false] at e2
      have := (show ∀ x < 16, ∀ y < 16, (∀ k < 4, (if x.testBit k then 1 else 0 : ℤ) = if y.testBit k then 1 else 0) → x = y by decide +kernel) (h' - 1) (by have := b1.1; omega) (h - 1) (by have := a1.1; omega) e2
      omega
    exact (((((State.alike a1 b1).trans (State.alike a2 b2)).trans (alike_of x x' 31 4 (by rw [t.2.2.2, t'.2.2.2]))).trans (State.alike a3 b3)).trans (State.alike a4 b4) :)
theorem code_one {t : Cell} {D F} : (P.code.coded t).One D F := fun W W' e _ _ _ _ o H H' k hk => by
  have small : ∀ f ∈ P.code.hashed, (∀ q ∈ f.ks, q.1 < P.code.width) ∧ f.size ≤ 100 := by unfold Setting.code; split_ifs <;> decide +kernel
  have l {W} (H : (P.code.coded t).own.At W e) := laid_coded (P := P) (t := t) (W := W) (e := e) ⟨fun _ m => H.zero _ (List.mem_append_left _ m), fun _ m => H.bits _ (List.mem_append_left _ m), nofun⟩
  obtain ⟨_, _, _, _, c⟩ := l H; obtain ⟨_, _, _, _, c'⟩ := l H'
  refine c.same c' (fun f m => ?_) k k.zero_le (by rwa [zero_add])
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem m
  have z {W} (H : (P.code.coded t).own.At W e) := H.zero _ (List.mem_append_right _ (List.mem_mapIdx.2 ⟨n, hn, rfl⟩))
  have y := dvd_sub (z H') (z H); have a := abs_le.1 (abs_val _ c.bits (small _ m).1); have a' := abs_le.1 (abs_val _ c'.bits (small _ m).1); have := (small _ m).2
  simp only [Ex.val_sub, val_ex, Cell.val_plane, zero_add] at y
  rw [Cell.bits, Cell.bits, o _ fun c => by simpa [Code.coded] using congrArg (·.key.length) (List.mem_singleton.1 c), sub_sub_sub_cancel_right] at y
  exact sub_eq_zero.1 (zero_of_le y (by omega) (by omega))
theorem codedTabs_one {D F} : ∀ t ∈ codedTabs P, t.One D F := by
  simp only [codedTabs, List.forall_mem_append, List.forall_mem_cons]
  exact ⟨⟨Site.coded_one (List.mem_append_left _ (by listed)) (by decide +kernel), code_one, code_one, Site.coded_one (List.mem_append_left _ (by listed)) (by decide +kernel), nofun⟩, fun t m => Bf16.codedTabs_one t (List.mem_of_mem_drop m)⟩
end KL.Far
