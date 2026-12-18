-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/FS/Inputs.lean: the oracle inputs read back.
-/
import HashCoreProof.FS.Path
noncomputable section
open scoped Classical ENNReal
namespace HashCore.Game

theorem use_hInput {u : ℕ} (hu : u < 128) (x : Bytes) : use (hInput u x) = u := by
  unfold hInput use
  split
  · next e => rw [if_neg (by simp; omega)]; simp; omega
  · next e => rw [if_neg (by simp; omega)]; simp; omega

theorem use_even {x : Bytes} (e : 2 ∣ x.length) : use x = 0 := if_pos (by omega)

theorem hInput_eq (u : ℕ) (x : Bytes) : ∃ t, hInput u x = x ++ t ∧ t.length ≤ 2 := by
  unfold hInput; split <;> exact ⟨_, rfl, by simp⟩

theorem length_hInput (u : ℕ) (x : Bytes) : (hInput u x).length ≤ x.length + 2 := by
  obtain ⟨t, e, l⟩ := hInput_eq u x; rw [e, List.length_append]; omega

/-- Inputs of one use and one length are read back. -/
theorem hInput_inj {u u' : ℕ} {x x' : Bytes} (l : x.length = x'.length)
    (e : hInput u x = hInput u' x') : x = x' := by
  obtain ⟨t, a, -⟩ := hInput_eq u x
  obtain ⟨t', b, -⟩ := hInput_eq u' x'
  exact (List.append_inj (a.symm.trans (e.trans b)) l).1

theorem unH_hInput {u : ℕ} (hu : u < 128) (x : Bytes) : unH (hInput u x) = x := by
  unfold hInput unH
  split
  · rw [if_pos (by simp; omega)]; simp
  · rw [if_neg (by simp; omega)]; simp

theorem digAt_eq (a c : Bytes) (d : Dig) {n} (e : a.length = n) : digAt (a ++ (d.bytes ++ c)) n = d := by
  rw [digAt, List.drop_left' e, List.take_left' d.length_bytes, Dig.ofBytes_bytes]

/-- A digest inside the argument of H. -/
theorem digAt_hInput (u : ℕ) (a c : Bytes) (d : Dig) {n} (e : a.length = n) :
    digAt (hInput u (a ++ (d.bytes ++ c))) n = d := by
  obtain ⟨t, q, -⟩ := hInput_eq u (a ++ (d.bytes ++ c))
  rw [q, List.append_assoc, List.append_assoc, digAt_eq _ _ _ e]

theorem name_hInput (u : ℕ) (d : Dig) (c : Bytes) : name (hInput u (d.bytes ++ c)) = d :=
  digAt_hInput u [] c d rfl

@[simp] theorem use_absorb (h l b) : use (absorbInput h l b) = 2 := use_hInput (by omega) _

@[simp] theorem name_absorb (h l b) : name (absorbInput h l b) = h := by
  simp only [absorbInput, List.append_assoc, name_hInput]

/-- The data of an absorb, with at most two bytes after them. -/
theorem drop_absorb (h : Dig) (l b : Bytes) {n} (e : 36 + l.length = n) :
    ∃ t, (absorbInput h l b).drop n = b ++ t := by
  obtain ⟨t, q, -⟩ := hInput_eq 2 (h.bytes ++ le 4 l.length ++ l ++ b)
  exact ⟨t, by rw [absorbInput, q, List.append_assoc,
    List.drop_left' (by simp [Dig.length_bytes, length_le]; omega)]⟩

@[simp] theorem use_work (h c) : use (workInput h c) = 44 := use_hInput (by omega) _
@[simp] theorem name_work (h c) : name (workInput h c) = h := name_hInput _ _ _
@[simp] theorem use_workAbsorb (h c) : use (workAbsorb h c) = 2 := use_absorb ..
@[simp] theorem name_workAbsorb (h c) : name (workAbsorb h c) = h := name_absorb ..
theorem short_work (h c) : (workInput h c).length ≤ 64 :=
  (length_hInput _ _).trans (by simp [Dig.length_bytes, length_le])
theorem short_workAbsorb (h c) : (workAbsorb h c).length ≤ 64 :=
  (length_hInput _ _).trans (by simp [Dig.length_bytes, length_le, lbl])

theorem testOf_absorb {h c} (hc : c < 2 ^ 64) : testOf (workAbsorb h c) = workInput h c := by
  obtain ⟨t, e⟩ := drop_absorb h (lbl "c") (le 8 c) (n := 37) rfl
  rw [testOf, name_workAbsorb, workAbsorb, e, List.take_left' (length_le _ _), ofLE_le, Nat.mod_eq_of_lt (by omega)]

theorem absorbOf_test {h c} (hc : c < 2 ^ 64) : absorbOf (workInput h c) = workAbsorb h c := by
  obtain ⟨t, e, -⟩ := hInput_eq 44 (h.bytes ++ le 8 c)
  rw [absorbOf, name_work, workInput, e, List.append_assoc, List.drop_left' h.length_bytes,
    List.take_left' (length_le _ _), ofLE_le, Nat.mod_eq_of_lt (by omega)]

end HashCore.Game
