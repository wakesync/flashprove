-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Public dyadic tensors, layouts and digits. -/
import Dyadic.Exact
noncomputable section
namespace Readable.Direct.Dy
open KL
variable [Setting] {ω : World} {A : Axes}
@[denD] theorem den_feed {x s : Leaf} {y} (h : den ω x y) : den ω (feed x s) (pure y) :=
  h.2 ▸ den_turn (m := monadLift (feed x s)) LeafV.of (Direct.den_feed h.1) fun _ _ _ => den_of
@[denD] theorem den_layout {shape u} : den ω (givenLayout shape u) (V.given shape (.first u)) := den_turn _ Direct.den_layout fun _ _ _ => den_of
def ArrV.digits (a : ArrV) (width count : ℕ) (signed : Bool) : LeafV := .of (digitsBy a.shape (fun l => ⌊(a l).rat⌋) width count signed)
@[denD] theorem den_digitsOf {a b width count signed} (h : den ω a b) : den ω (digitsOf a width count signed) (pure (b.digits width count signed)) :=
  den_turn LeafV.of (h.1 ▸ den_digits h.2 fun _ _ => rfl) fun _ _ _ => den_of
/-- Limbs spell the integer that they are the digits of. -/
theorem ArrV.limbs_digits {a : ArrV} {l} {x : ℤ} (i : In l (tops a.shape)) (e : a l = x) (h : |x| < 2 ^ 445) :
    (a.digits 64 7 true).limbs 7 0 l = x := by
  rw [LeafV.limbs, pow_zero, mul_one, ← limbs_fit (x := x) (bits := 445) (s := true) (Nat.size_le.2 (by zify; exact h)) fun _ => rfl]
  refine congrArg _ (Finset.sum_congr rfl fun j m => congrArg (· * _) ?_)
  have i : In (l ++ [j]) (tops (a.shape ++ [7])) := by
    rw [tops, List.map_append]; exact List.rel_append i (.cons (Nat.le_of_lt_succ (Finset.mem_range.1 m)) .nil)
  simp only [ArrV.digits, LeafV.of, digitsBy, clip, if_pos i, List.dropLast_concat, List.getLastD_concat, e, map_intCast, Int.floor_intCast, least_signed]
  exact signed_of (abs_le.2 ((KL.digit_within _ 64 _ _ j).imp (le_trans (by decide)) (le_trans · (by decide))))
theorem modest_limbs (x : LeafV) (l n) : Modest (127 + 64 * n) (x.limbs n 0 l) := by
  rw [LeafV.limbs, pow_zero, mul_one]; exact .int (limbed_le' ..)
omit [Setting] in
theorem modest_number {c : ℚ} {s} (d : Dyad c) (h : numberSize c ≤ s) : Modest s c := by
  obtain ⟨k, e⟩ := d; rw [numberSize, e, Nat.size_pow, max_le_iff, Nat.size_le] at h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ s by omega)
  refine ⟨c.num * 2 ^ j, ?_, ?_⟩
  · rw [Halved.cast_of (n := k) (m := c.num) (by rw [← c.mul_den_eq_num, e]; simp), pow_add, ← mul_assoc, mul_assoc _ _ (2 ^ k), Halved.half_pow]; simp
  · have := h.1.le; zify at this
    rw [abs_mul, abs_pow, abs_two, two_mul, pow_add 2 (k + j)]; gcongr <;> omega
twinD exactOn exactNumbers
theorem makes_exactOn (b : Bare A) {bits entry} (small : ∀ is, List.Forall₂ (· < ·) is (sizes A) → Modest (127 + bits) (entry is)) :
    Makes (exactOn.V A bits entry) (Shows · A fun η => entry (A.map η)) :=
  (makes_public b.unmasked (ts := []) nofun (.inl ⟨_, rfl⟩) (fun _ _ => rfl) (fun _ _ n => (n rfl).elim) (by rintro _ ⟨⟩; exact small)).mono
    fun y ⟨G, e, k, _⟩ => ⟨e, fun θ => ⟨good_atom.2 ⟨G, fun v m => (b v (e ▸ m)).1⟩, fun η _ => by rw [val_atom, atom_val_eq, k, e]; rfl⟩⟩
theorem makes_exactNumbers' (b : Bare A) {values : List ℚ} : Makes (exactNumbers.V A values) fun y =>
    Shows y A (fun η => values.getD (index A η) 0) ∧ values.length = Readable.volume A ∧ ∀ c ∈ values, Dyad c := by
  refine .bind .require fun _ l => ?_
  have l : values.length = Readable.volume A ∧ ∀ c ∈ values, Dyad c := by simpa using l
  have fin {e : Values} (h : ∀ is, In is (tops (sizes A)) → KL.flat (tops (sizes A)) is < values.length →
      e is = values.getD (KL.flat (tops (sizes A)) is) 0) := (makes_exactOn b (bits := largest (values.map numberSize)) (entry := e) fun is k => by
    have i : In is (tops (sizes A)) := List.forall₂_map_right_iff.2 (k.imp fun _ _ => Nat.le_sub_one_of_lt)
    have pos v (m : v ∈ A) : 0 < v.size := by
      replace k := List.forall₂_map_right_iff.1 k; clear * - k m; induction k <;> grind
    have lt := (KL.flat_lt i).trans_eq ((in_sizes pos .zero).2.2.trans l.1.symm); have m := List.getElem_mem lt
    rw [h is i lt, List.getD_eq_getElem _ _ lt]
    exact modest_number (l.2 _ m) ((le_foldMax (.inr (List.mem_map_of_mem m))).trans (Nat.le_add_left ..))).mono fun _ k => And.intro
      (k.of (g := fun η => values.getD (index A η) 0) fun p η r => have u := in_sizes p.2.2 r
        u.2.1 ▸ h _ u.1 (u.2.1 ▸ l.1 ▸ index_lt r p.volume_pos)) l
  obtain _ | ⟨z, _ | _⟩ := values
  on_goal 2 => exact fin fun _ _ u => by rw [Nat.lt_one_iff.1 u]; rfl
  all_goals exact makes_exactEntries.bind fun _ h => fin h.2
theorem makes_exactNumbers (b : Bare A) {values : List ℚ} (_ : Readable.volume A ≤ values.length) :
    Makes (exactNumbers.V A values) (Shows · A fun η => values.getD (index A η) 0) :=
  (makes_exactNumbers' b).mono fun _ => And.left
end Readable.Direct.Dy
