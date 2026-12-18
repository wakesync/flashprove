-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecExact.lean: exact rules on dyadic numbers, in a second world that also has long tensors. -/
import KL.SpecKit
namespace KL.Spec
open Finset Function

/-- An integer tensor over two to the point. -/
structure Dy where
  ex : Ex
  point : ℕ := 0
def Ex.doubled (a : Ex) (k : ℕ) : Ex := if k = 0 then a else .num (2 ^ k) * a
namespace Dy
def val (L : World) (e : Env) (a : Dy) : ℚ := a.ex.val L e / 2 ^ a.point
instance : Add Dy := ⟨fun a b => let p := max a.point b.point; ⟨a.ex.doubled (p - a.point) + b.ex.doubled (p - b.point), p⟩⟩
instance : Mul Dy := ⟨fun a b => ⟨a.ex * b.ex, a.point + b.point⟩⟩
instance : Neg Dy := ⟨fun a => ⟨-a.ex, a.point⟩⟩
instance : Sub Dy := ⟨fun a b => a + -b⟩
@[coe] def whole (a : Ex) : Dy := ⟨a, 0⟩
instance : Coe Ex Dy := ⟨whole⟩
instance (n : ℕ) : OfNat Dy n := ⟨whole (.num n)⟩
def two (k : ℤ) : Dy := ⟨.num (2 ^ k.toNat), (-k).toNat⟩
def sum (v : Var) (a : Dy) : Dy := ⟨.sum v a.ex, a.point⟩
def sums (vs : List Var) (a : Dy) : Dy := vs.foldr sum a
/-- A long tensor, which counts 2 ^ -point. -/
def leaf (n : Nm) (ixs : List Ix) (point : ℕ) : Dy := ⟨.leaf n ixs, point⟩

variable {L : World} {e : Env} (a b : Dy)
theorem doubled (a : Ex) (k) : (a.doubled k).val L e = 2 ^ k * a.val L e := by unfold Ex.doubled; split_ifs with h <;> simp [*]
@[simp] theorem val_add : (a + b).val L e = a.val L e + b.val L e := by
  have (x : ℚ) {i p : ℕ} (h : i ≤ p) : 2 ^ (p - i) * x / 2 ^ p = x / 2 ^ i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; rw [Nat.add_sub_cancel_left, pow_add]; field_simp
  show ((a.ex.doubled _ + b.ex.doubled _).val L e : ℚ) / 2 ^ max a.point b.point = _
  simp only [Ex.val_add, doubled, val]; push_cast; rw [add_div, this _ (le_max_left ..), this _ (le_max_right ..)]
@[simp] theorem val_mul : (a * b).val L e = a.val L e * b.val L e := by
  show ((a.ex * b.ex).val L e : ℚ) / 2 ^ (a.point + b.point) = _
  simp only [Ex.val_mul, val, pow_add]; push_cast; field_simp
@[simp] theorem val_neg : (-a).val L e = -a.val L e := by
  show ((-a.ex).val L e : ℚ) / 2 ^ a.point = _
  simp [val, neg_div]
@[simp] theorem val_sub : (a - b).val L e = a.val L e - b.val L e := by rw [sub_eq_add_neg, ← val_neg, ← val_add]; rfl
@[simp] theorem val_whole (a : Ex) : (whole a).val L e = a.val L e := by simp [val, whole]
@[simp] theorem val_ofNat (n : ℕ) [n.AtLeastTwo] : (no_index (OfNat.ofNat n) : Dy).val L e = (OfNat.ofNat n : ℚ) := (val_whole _).trans (Int.cast_natCast n)
@[simp] theorem val_zero : (0 : Dy).val L e = 0 := (val_whole _).trans Int.cast_zero
@[simp] theorem val_one : (1 : Dy).val L e = 1 := (val_whole _).trans Int.cast_one
@[simp] theorem val_two (k : ℤ) : (two k).val L e = 2 ^ k := by
  simp only [val, two, Ex.val_num]; push_cast
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ two_ne_zero]; congr 1; omega
@[simp] theorem val_sum (v) : (sum v a).val L e = ∑ i ∈ range (v.top + 1), a.val L (update e v i) := by simp [val, sum, sum_div]
@[simp] theorem sums_nil : a.sums [] = a := rfl
@[simp] theorem sums_cons (v vs) : a.sums (v :: vs) = sum v (a.sums vs) := rfl
theorem val_leaf (n ixs p) : (leaf n ixs p).val L e = L n (vals e ixs) / 2 ^ p := rfl
end Dy

/-- Tensors that are 0, tensors that are at most so large, and long tensors that are the numbers of the weights of the same name. -/
structure Exacts where
  zero : List Dy := []
  sized : List (Dy × ℕ) := []
  limbs : List (ℕ × String × List Ix) := []
def Exacts.all (l : List Exacts) : Exacts := ⟨l.flatMap (·.zero), l.flatMap (·.sized), l.flatMap (·.limbs)⟩
structure Exacts.At (X : Exacts) (L : World) (e : Env) : Prop where
  zero : ∀ a ∈ X.zero, a.val L e = 0
  sized : ∀ q ∈ X.sized, |q.1.val L e| ≤ q.2
  limbs : ∀ q ∈ X.limbs, L ⟨.long, q.1, q.2.1⟩ (vals e q.2.2) = ∑ h ∈ range 4, 2 ^ (64 * h) * L ⟨.weight, q.1, q.2.1⟩ (vals e q.2.2 ++ [h])
/-- Rules of both kinds. -/
structure Both where
  plain : Rules := {}
  exact : Exacts := {}
def Both.all (l : List Both) : Both := ⟨.all (l.map (·.plain)), .all (l.map (·.exact))⟩
structure Both.At (R : Both) (L : World) (e : Env) : Prop where
  plain : R.plain.At L e
  exact : R.exact.At L e
def Both.Hold (R : Both) (L : World) : Prop := ∀ e, Ok e → R.At L e
theorem Both.At.of_all {l R L e} (h : (Both.all l).At L e) (m : R ∈ l) : R.At L e :=
  ⟨h.plain.of_all (List.mem_map_of_mem m), fun a ha => h.exact.zero a (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem m, ha⟩),
    fun a ha => h.exact.sized a (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem m, ha⟩), fun a ha => h.exact.limbs a (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem m, ha⟩)⟩
theorem Both.Hold.of_all {l R L} (h : (Both.all l).Hold L) (m : R ∈ l) : R.Hold L := fun e he => (h e he).of_all m
/-- The second world adds long tensors, some of them public. -/
structure Beside (D : Data) (W L : World) : Prop where
  same : ∀ n, n.kind ≠ .long → L n = W n
  data : ∀ q ∈ D, ∀ l, List.Forall₂ (· ≤ ·) l q.2.1 → L q.1 l = q.2.2 l
/-- Some long tensors meet the rules. -/
def Both.Met (R : Both) (D : Data) (W : World) : Prop := ∃ L, Beside D W L ∧ R.Hold L

/-- A prescribed table whose own rules fix only its outputs; more rules, on its copies, fix all planes. -/
structure Plate where
  cell : Cell
  width : ℕ
  inner : List Nm
  (loose more : Both)
  outs : List Dy
/-- The loose rules without their sizes, which copies don't have. -/
def Plate.own (t : Plate) : Both := { t.loose with exact := { t.loose.exact with sized := [] } }
def Plate.One (t : Plate) : Prop := ∀ L L' e, Ok e → (∀ n ∉ t.cell.table :: t.inner, L' n = L n) → t.own.At L e → t.own.At L' e → t.loose.At L e ∨ t.more.At L e → t.loose.At L' e ∨ t.more.At L' e →
  (∀ a ∈ t.outs, a.val L' e = a.val L e) ∧ (t.more.At L e → t.more.At L' e → ∀ k < t.width, t.cell.bits L' e k = t.cell.bits L e k)

/-! ## Forms on an entry's planes -/
structure Lin where
  c : ℤ
  ks : List (ℕ × ℤ) := []
namespace Lin
def val (b : ℕ → ℤ) (f : Lin) : ℤ := f.c + (f.ks.map fun q => q.2 * b q.1).sum
instance : Add Lin := ⟨fun f g => ⟨f.c + g.c, f.ks ++ g.ks⟩⟩
instance : HMul ℤ Lin Lin := ⟨fun x f => ⟨x * f.c, f.ks.map fun q => (q.1, x * q.2)⟩⟩
instance : Sub Lin := ⟨fun f g => f + (-1 : ℤ) * g⟩
instance (n : ℕ) : OfNat Lin n := ⟨⟨n, []⟩⟩
def plane (k : ℕ) : Lin := ⟨0, [(k, 1)]⟩
def weighed (first n : ℕ) (v : ℕ → ℤ) : Lin := ⟨0, (List.range n).map fun i => (first + i, v i)⟩
def number (first n : ℕ) : Lin := weighed first n (2 ^ ·)
/-- A one-hot has no plane for its first state. -/
def pick (first n : ℕ) (v : ℕ → ℤ) : Lin := ⟨v 0, []⟩ + weighed first n fun i => v (i + 1) - v 0
def size (f : Lin) : ℕ := f.c.natAbs + (f.ks.map (·.2.natAbs)).sum
def ex (t : Cell) (first : ℕ) (f : Lin) : Ex := .total (.num f.c :: (f.ks.filter (·.2 ≠ 0)).map fun q => .num q.2 * t.plane (first + q.1))
variable {b : ℕ → ℤ} (f g : Lin)
@[simp] theorem val_add : (f + g).val b = f.val b + g.val b := by show val b ⟨_, _⟩ = _; simp [val]; ring
@[simp] theorem val_mul (x : ℤ) : (x * f).val b = x * f.val b := by
  show val b ⟨_, _⟩ = _; simp [val, mul_add, ← List.sum_map_mul_left, comp_def, mul_assoc]
@[simp] theorem val_sub : (f - g).val b = f.val b - g.val b := by show (f + (-1 : ℤ) * g).val b = _; rw [val_add, val_mul]; ring
@[simp] theorem val_const (c : ℤ) : val b ⟨c, []⟩ = c := by simp [val]
@[simp] theorem val_ofNat (n : ℕ) [n.AtLeastTwo] : (no_index (OfNat.ofNat n) : Lin).val b = (OfNat.ofNat n : ℤ) := val_const _
@[simp] theorem val_zero : (0 : Lin).val b = 0 := val_const _
@[simp] theorem val_one : (1 : Lin).val b = 1 := val_const _
@[simp] theorem val_plane (k) : (plane k).val b = b k := by simp [val, plane]
theorem val_weighed (first n v) : (weighed first n v).val b = ∑ i ∈ range n, v i * b (first + i) := by simp [val, weighed, comp_def, sum_map_range]
@[simp] theorem val_number (first n) : (number first n).val b = spell b first n := val_weighed ..
@[simp] theorem val_ex {W e} (t : Cell) (first) : (f.ex t first).val W e = f.val fun k => t.bits W e (first + k) := by
  obtain ⟨c, l⟩ := f
  simp only [ex, val, Ex.val_total, List.map_cons, List.sum_cons, Ex.val_num, add_right_inj]
  induction l with
  | nil => rfl
  | cons q l ih => by_cases h : q.2 = 0 <;> simp_all
theorem abs_val {w} (h : Bits b w) (hf : ∀ q ∈ f.ks, q.1 < w) : |f.val b| ≤ f.size := by
  obtain ⟨c, l⟩ := f
  simp only [val, size, Nat.cast_add, Int.natCast_natAbs]
  refine abs_add_le' le_rfl ?_
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Int.natCast_natAbs]
    refine abs_add_le' ?_ (ih fun x m => hf x (.tail _ m))
    rcases h _ (hf q (.head _)) with k | k <;> simp [k]
/-- The planes name the state j. -/
def State (b : ℕ → ℤ) (first n j : ℕ) : Prop := j ≤ n ∧ ∀ i < n, b (first + i) = if i + 1 = j then 1 else 0
theorem State.weighed {first n j} (h : State b first n j) (v) : (weighed first n v).val b = if j = 0 then 0 else v (j - 1) := by
  rw [val_weighed, sum_congr rfl fun i m => by rw [h.2 i (mem_range.1 m)]]
  rcases j with _ | j
  · simp
  · simp [Nat.lt_of_succ_le h.1]
theorem State.pick {first n j} (h : State b first n j) (v) : (pick first n v).val b = v j := by
  rw [Lin.pick, val_add, h.weighed]; rcases j with _ | j <;> simp
theorem exists_state {w first n} (h : Bits b w) (hw : first + n ≤ w) (s : (weighed first n 1).val b * ((weighed first n 1).val b - 1) = 0) : ∃ j, State b first n j := by
  have hb : Bits (fun i => b (first + i)) n := fun i m => h _ (by omega)
  simp only [val_weighed, Pi.one_apply, one_mul, mul_eq_zero, sub_eq_zero] at s
  rcases s with s | s
  · exact ⟨0, n.zero_le, fun i m => by simpa using (sum_eq_zero_iff_of_nonneg fun i m => (hb.le (mem_range.1 m)).1).1 s i (mem_range.2 m)⟩
  · obtain ⟨j, m, k⟩ := hb.one_hot s; exact ⟨j + 1, m, by simpa using k⟩
end Lin
/-- An entry rule: a sum of products is 0. -/
abbrev Never := List (Lin × Lin)
def Never.val (b : ℕ → ℤ) (r : Never) : ℤ := (r.map fun q => q.1.val b * q.2.val b).sum
def Never.ex (t : Cell) (first : ℕ) (r : Never) : Ex := .total (r.map fun q => q.1.ex t first * q.2.ex t first)
def Never.small (w : ℕ) (r : Never) : Bool := (∀ q ∈ r, (∀ x ∈ q.1.ks, x.1 < w) ∧ ∀ x ∈ q.2.ks, x.1 < w) ∧ (r.map fun q => q.1.size * q.2.size).sum < 2 ^ 100
theorem Never.val_ex {W e t first} (r : Never) : (r.ex t first).val W e = r.val fun k => t.bits W e (first + k) := by simp [ex, val, comp_def]
theorem Never.zero {b w} {r : Never} (h : Bits b w) (s : r.small w) (z : prime ∣ r.val b) : r.val b = 0 := by
  replace s := of_decide_eq_true s
  obtain ⟨a, s⟩ := s
  have : |r.val b| ≤ ((r.map fun q => q.1.size * q.2.size).sum : ℕ) := by
    clear s z; induction r with
    | nil => simp [val]
    | cons q r ih =>
      simp only [val, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]
      exact abs_add_le' (abs_mul_le (q.1.abs_val h (a q (.head _)).1) (q.2.abs_val h (a q (.head _)).2)) (ih fun x m => a x (.tail _ m))
  exact zero_of_small z (by rw [prime_val]; omega)
end KL.Spec
