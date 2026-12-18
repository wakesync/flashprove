-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Placements
import Proofs.Earlier.Protocol
open Statements
namespace PlacementEq
/-- Tracks in an a by b table, read the other way. -/
def tr (n a b k : ℕ) : ℕ := n * (a * (k / n % b) + k / n / b) + k % n
variable {n a b k : ℕ}
theorem tr_mod : tr n a b k % n = k % n := by simp [tr]
theorem tr_div (h : 0 < n) : tr n a b k / n = a * (k / n % b) + k / n / b := by
  rw [tr, Nat.mul_add_div h, Nat.div_eq_of_lt (Nat.mod_lt _ h), Nat.add_zero]
theorem parts (h : k < n * (a * b)) : 0 < n ∧ 0 < a ∧ 0 < b ∧ k / n / b < a := by
  have n0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  have a0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  have b0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  exact ⟨n0, a0, b0, Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm b a]))⟩
theorem tr_lt (h : k < n * (a * b)) : tr n a b k < n * (a * b) := by
  obtain ⟨n0, a0, b0, l⟩ := parts h
  have x := Nat.mod_lt (k / n) b0; have y := Nat.mod_lt k n0
  have : a * (k / n % b) + k / n / b + 1 ≤ a * b := by nlinarith
  unfold tr; nlinarith
theorem tr_tr (h : k < n * (a * b)) : tr n b a (tr n a b k) = k := by
  obtain ⟨n0, a0, b0, l⟩ := parts h
  rw [tr, tr_div n0, tr_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt l, Nat.mul_add_div a0, Nat.div_eq_of_lt l, Nat.add_zero, Nat.div_add_mod, Nat.div_add_mod]
theorem pred_parts (n0 : 0 < n) (h : k % n ≠ 0) : (k - 1) / n = k / n ∧ (k - 1) % n = k % n - 1 := by
  have := Nat.mod_lt k n0; have := Nat.div_add_mod k n
  exact (Nat.div_mod_unique n0).2 ⟨by omega, by omega⟩
theorem tr_pred (n0 : 0 < n) (h : k % n ≠ 0) : tr n a b (k - 1) = tr n a b k - 1 := by
  unfold tr; rw [(pred_parts n0 h).1, (pred_parts n0 h).2]; omega

variable {B : BatchShape} (p : BatchLayout B)
theorem start_div (n0 : 0 < B.track) (i) : p.start i / B.track = i / B.track := by
  induction i using Nat.strong_induction_on with | _ i ih => ?_
  rcases p.runs i with h | ⟨-, z, h⟩; · rw [h]
  rw [h, ih _ (by rcases i with _ | i; simp at z; omega), (pred_parts n0 z).1]
theorem start_is (n0 : 0 < B.track) (i) : p.start i = B.track * (i / B.track) + p.start i % B.track := by rw [← start_div p n0, Nat.div_add_mod]

def ents (l : Bytes) : List ℕ := (List.range (l.length / 4)).map fun j => number ((l.drop (4 * j)).take 4)
theorem ents_cons (x l : Bytes) (h : x.length = 4) : ents (x ++ l) = number x :: ents l := by
  unfold ents; rw [List.length_append, h, show (4 + l.length) / 4 = l.length / 4 + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp [← h]
  · refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp, Nat.succ_eq_add_one]
    rw [show 4 * (j + 1) = x.length + 4 * j by omega, List.drop_length_add_append]
theorem le_succ (k m) : littleEndian (k + 1) m = m.toUInt8 :: littleEndian k (m / 256) := by
  unfold littleEndian; rw [List.range_succ_eq_map, List.map_cons, List.map_map]; congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp, Nat.succ_eq_add_one, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]; congr 2; ring
theorem number_le : ∀ k m, m < 256 ^ k → number (littleEndian k m) = m
  | 0, m, h => by simp at h; subst h; rfl
  | k + 1, m, h => by
    rw [le_succ]; show m.toUInt8.toNat + 256 * number _ = m
    rw [number_le k _ (by rw [pow_succ] at h; omega)]; simp; omega
theorem le_number : ∀ l : Bytes, littleEndian l.length (number l) = l
  | [] => rfl
  | x :: l => by
    have := x.toNat_lt
    rw [List.length_cons, le_succ, show number (x :: l) = x.toNat + 256 * number l from rfl, show (x.toNat + 256 * number l) / 256 = number l by omega, le_number l]
    congr 1; apply UInt8.toNat_inj.1; simp
theorem ents_bytes : ∀ es : List ℕ, (∀ e ∈ es, e < 2 ^ 32) → ents (es.flatMap (littleEndian 4)) = es
  | [], _ => rfl
  | e :: es, h => by
    rw [List.flatMap_cons, ents_cons _ _ (by simp [littleEndian]), number_le 4 e (h e (.head _)), ents_bytes es fun x m => h x (.tail _ m)]
theorem bytes_ents : ∀ s (l : Bytes), l.length = 4 * s → (ents l).flatMap (littleEndian 4) = l
  | 0, l, h => by rw [List.length_eq_zero_iff.1 h]; rfl
  | s + 1, l, h => by
    have t : (l.take 4).length = 4 := by simp; omega
    have := le_number (l.take 4); rw [t] at this
    rw [← List.take_append_drop 4 l, ents_cons _ _ t, List.flatMap_cons, this, bytes_ents s _ (by simp; omega)]
theorem bytes_length (es : List ℕ) : (es.flatMap (littleEndian 4)).length = 4 * es.length := by
  simp [List.length_flatMap, littleEndian, Nat.mul_comm]

/-- Several slots a track, and a multiple of 8 tracks. -/
structure Packed (B : BatchShape) (m : ℕ) : Prop where
  two : 2 ≤ B.track
  small : B.track ≤ 2 ^ 32
  slots : B.slots = B.track * (8 * m)
variable {m : ℕ} (P : Packed B m)
include P
theorem Packed.count : B.slots / B.track / 8 = m := by have := P.two; rw [P.slots, Nat.mul_div_cancel_left _ (by omega)]; omega
theorem Packed.slots' : B.slots = B.track * (m * 8) := by rw [P.slots, Nat.mul_comm 8]
theorem entries_is : p.entries = (List.range B.slots).map fun k => p.start (tr B.track 8 m k) % B.track := by
  have := P.two; unfold BatchLayout.entries; dsimp only; rw [if_neg (by omega), P.count]; rfl
theorem entry (h : k < B.slots) : p.entries.getD k 0 = p.start (tr B.track 8 m k) % B.track := by simp [entries_is p P, h]
theorem entry' {i} (h : i < B.slots) : p.entries.getD (tr B.track m 8 i) 0 = p.start i % B.track := by
  rw [entry p P (P.slots' ▸ tr_lt (P.slots' ▸ h)), tr_tr (P.slots' ▸ h)]
/-- The implementation's condition on entries. -/
def Good (B : BatchShape) (e : List ℕ) : Prop := e.length = B.slots ∧ ∀ j < B.slots,
  (e.getD j 0 = j % B.track ∨ 0 < j % B.track ∧ e.getD j 0 = e.getD (j - 1) 0) ∧ B.earliest (j % B.track) ≤ e.getD j 0
theorem good : Good B p.entries := by
  have n0 : 0 < B.track := by have := P.two; omega
  refine ⟨by simp [entries_is p P], fun j h => ?_⟩
  rw [entry p P h, entry p P (k := j - 1) (by omega)]
  refine ⟨?_, by simpa only [tr_mod] using p.late _ (P.slots ▸ tr_lt (P.slots ▸ h) : tr B.track 8 m j < _)⟩
  rcases p.runs (tr B.track 8 m j) with e | ⟨-, z, e⟩; · exact .inl (by rw [e, tr_mod])
  rw [tr_mod] at z; exact .inr ⟨by omega, by rw [e, tr_pred n0 z]⟩
theorem onto {e} (g : Good B e) : ∃ p : BatchLayout B, p.entries = e := by
  have n0 : 0 < B.track := by have := P.two; omega
  have small (j) : j < B.slots → e.getD j 0 < B.track := by
    induction j using Nat.strong_induction_on with | _ j ih => ?_
    intro h; rcases (g.2 j h).1 with x | ⟨z, x⟩ <;> rw [x]; · exact Nat.mod_lt _ n0
    exact ih _ (by rcases j with _ | j; simp at z; omega) (by omega)
  have lt {i} (h : i < B.slots) : tr B.track m 8 i < B.slots := P.slots' ▸ tr_lt (P.slots' ▸ h)
  let s i := if i < B.slots then B.track * (i / B.track) + e.getD (tr B.track m 8 i) 0 else i
  have sm {i} (h : i < B.slots) : s i % B.track = e.getD (tr B.track m 8 i) 0 := by
    simp only [s, if_pos h]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (small _ (lt h))]
  refine ⟨⟨s, fun i => ?_, fun i h => ?_⟩, ?_⟩
  · by_cases h : i < B.slots; swap; · exact .inl (if_neg h)
    rcases (g.2 _ (lt h)).1 with x | ⟨z, x⟩
    · left; simp only [s, if_pos h]; rw [x, tr_mod, Nat.div_add_mod]
    · rw [tr_mod] at z; refine .inr ⟨h, z.ne', ?_⟩
      simp only [s, if_pos h, if_pos (show i - 1 < B.slots by omega)]; rw [x, tr_pred n0 z.ne', (pred_parts n0 z.ne').1]
  · rw [sm h]; simpa only [tr_mod] using (g.2 _ (lt h)).2
  · rw [entries_is _ P]; refine List.ext_getElem (by simp [g.1]) fun k x y => ?_
    have h : k < B.slots := g.1 ▸ y
    simp only [List.getElem_map, List.getElem_range]
    rw [sm (P.slots ▸ tr_lt (P.slots ▸ h)), tr_tr (P.slots ▸ h), List.getD_eq_getElem _ _ y]
theorem ents_eq : ents p.bytes = p.entries := ents_bytes _ fun e h => by
  rw [entries_is p P] at h; obtain ⟨k, -, rfl⟩ := List.mem_map.1 h
  exact (Nat.mod_lt _ (by have := P.two; omega)).trans_le P.small
omit P in
theorem ext {p q : BatchLayout B} (h : ∀ i < B.slots, p.start i = q.start i) : p = q := by
  suffices p.start = q.start by cases p; cases q; cases this; rfl
  funext i; by_cases l : i < B.slots; · exact h i l
  rw [(p.runs i).resolve_right (l ·.1), (q.runs i).resolve_right (l ·.1)]
/-- Bytes determine the placement. -/
theorem bytes_inj {p q : BatchLayout B} (h : p.bytes = q.bytes) : p = q := by
  have n0 : 0 < B.track := by have := P.two; omega
  have e : p.entries = q.entries := by rw [← ents_eq p P, h, ents_eq q P]
  exact ext fun i l => by rw [start_is p n0, start_is q n0, ← entry' p P l, e, entry' q P l]
omit P in
theorem start_one (h : B.track = 1) (i) : p.start i = i := (p.runs i).resolve_right fun x => x.2.1 (by rw [h, Nat.mod_one])
end PlacementEq
