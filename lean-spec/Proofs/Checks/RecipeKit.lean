-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.ProverDescriptions
import Proofs.Checks.RunEq
import Proofs.Standard.ProverPrograms
open Statements Finset
open KL (Ef Gf)
noncomputable section
namespace Check
theorem cube_map {F G : Type} [CommRing F] [CommRing G] (ψ : F →+* G) {τ : Arrays F} {τ' : Arrays G} (h : ∀ i l, ψ (τ i l) = τ' i l) (ts e ks) :
    ∀ (κ : CoinTable F) (κ' : CoinTable G), (∀ k i, ψ (κ k i) = κ' k i) → ψ (sumOverCube τ ts e ks κ) = KL.cube ks (KL.sumT τ' e ts) κ' := by
  induction ks with
  | nil => intro κ κ' k; simp only [sumOverCube, KL.cube, terms_eq, h, k]
  | cons a ks ih =>
    intro κ κ' k
    simp only [sumOverCube, KL.cube, map_add]
    congr 1 <;> refine ih _ _ fun j i => ?_ <;> by_cases e : j = a <;> simp [e, k]
theorem value_map {F G : Type} [CommRing F] [CommRing G] (ψ : F →+* G) {τ : Arrays F} {τ' : Arrays G} (h : ∀ i l, ψ (τ i l) = τ' i l) (ts) :
    ψ (valueOfTerms τ (fun k i => τ k.2 [i]) ts 0) = KL.sumT τ' (fun _ => 0) ts (KL.coinsAt τ') := cube_map ψ h ts 0 [] _ _ fun _ _ => h _ _
theorem boxes (s) : indicesWithin s = KL.box s := by induction s <;> simp_all [indicesWithin, KL.box]
theorem unique {K : Type} [CommRing K] [IsDomain K] {D} (g : ℕ → K) (inj : Set.InjOn g (Set.Iio (D + 1))) {a b : ℕ → K}
    (h : ∀ x, ∑ i ∈ range (D + 1), a i * x ^ i = ∑ i ∈ range (D + 1), b i * x ^ i) {i} (le : i ≤ D) : a i = b i := by
  have z := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (n := D + 1) (f := fun j => g j) (v := fun j => a j - b j)
    (fun x y e => Fin.ext (inj x.2 y.2 e)) fun j => by
      rw [Fin.sum_univ_eq_sum_range (fun i => (a i - b i) * g j ^ i)]; simp only [sub_mul, sum_sub_distrib, h, sub_self]
  exact sub_eq_zero.1 (congrFun z ⟨i, by omega⟩)
section
variable {F K : Type} [CommRing F] [CommRing K] [IsDomain K] (ψ : F →+* K) (bij : Function.Bijective ψ) {D : ℕ} (g : ℕ → K) (inj : Set.InjOn g (Set.Iio (D + 1)))
include bij inj
theorem coef_of {f : F → F} {a : ℕ → K} (h : ∀ x, ψ (f x) = ∑ i ∈ range (D + 1), a i * ψ x ^ i) {i} (le : i ≤ D) : ψ (coefficients id D f i) = a i := by
  have ex : ∃ b : ℕ → F, ∀ x, f x = ∑ i ∈ range (D + 1), b i * x ^ i :=
    ⟨fun i => (bij.2 (a i)).choose, fun x => bij.1 (by simp only [h, map_sum, map_mul, map_pow, (bij.2 _).choose_spec])⟩
  rw [coefficients_eq_old, coefficients_old, dif_pos ex]
  refine unique g inj (a := fun i => ψ (ex.choose i)) (fun y => ?_) le
  obtain ⟨x, rfl⟩ := bij.2 y
  rw [← h]; conv_rhs => rw [ex.choose_spec x]
  simp only [map_sum, map_mul, map_pow]
omit inj [IsDomain K] in
theorem coef_map {ε : K → F} (back : ∀ a, ψ (ε a) = a) {f : F → F} {f' : K → K} (h : ∀ x, ψ (f x) = f' (ψ x)) (i) : ψ (coefficients ε D f i) = KL.coefsOf D f' i := by
  have e : (fun a : ℕ → K => ∀ x, f x = ∑ i ∈ range (D + 1), ε (a i) * x ^ i) = fun a => ∀ y, f' y = ∑ i ∈ range (D + 1), a i * y ^ i := by
    funext a; simp only [← bij.1.eq_iff, map_sum, map_mul, map_pow, back, h]; exact propext (bij.2.forall (p := fun y => f' y = ∑ i ∈ range (D + 1), a i * y ^ i)).symm
  unfold coefficients KL.coefsOf chosen; rw [e]; split
  exacts [back _, map_zero ψ]
def mono (D : ℕ) (x : CoinTable K) : List (ℕ × ℕ) → ℕ → K | [], _ => 1 | k :: ks, e => x k 0 ^ (e % (D + 1)) * mono D x ks (e / (D + 1))
omit bij inj in
theorem mono_eq (x : CoinTable K) (ks e) : KL.prodF 0 x (KL.powers D ks e) (fun _ => 0) = mono D x ks e := by
  induction ks generalizing e with
  | nil => rfl
  | cons k ks ih => rw [KL.powers, KL.prodF_cons, ih]; rfl
omit bij inj in
theorem split_sum (f : ℕ → K) (n m : ℕ) : ∑ c ∈ range (m * n), f c = ∑ c ∈ range n, ∑ j ∈ range m, f (n * j + c) := by
  rw [sum_comm]; induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, Nat.mul_comm]
theorem joint_of (f : CoinTable F → F) (ks : List (ℕ × ℕ)) (nd : ks.Nodup) : ∀ (κ : CoinTable F) (a : ℕ → K),
    (∀ x : CoinTable F, (∀ k ∉ ks, x k = κ k) → ψ (f x) = ∑ e ∈ range ((D + 1) ^ ks.length), a e * mono D (fun k i => ψ (x k i)) ks e) →
    ∀ e < (D + 1) ^ ks.length, ψ (jointCoefficient D f ks κ e) = a e := by
  induction ks with
  | nil => intro κ a h e lt; obtain rfl : e = 0 := by simpa using lt
           simpa [jointCoefficient, mono] using h κ fun _ _ => rfl
  | cons k ks ih =>
    intro κ a h e lt
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    rw [List.length_cons, pow_succ] at lt
    conv_rhs => rw [← Nat.div_add_mod e (D + 1)]
    refine coef_of ψ bij g inj (a := fun i => a ((D + 1) * (e / (D + 1)) + i)) (fun y => ?_) (Nat.lt_succ_iff.1 (Nat.mod_lt _ D.succ_pos))
    refine ih nd _ (fun j => ∑ i ∈ range (D + 1), a ((D + 1) * j + i) * ψ y ^ i) (fun x same => ?_) _ ((Nat.div_lt_iff_lt_mul D.succ_pos).2 lt)
    rw [h x fun j m => (same j fun c => m (.tail _ c)).trans (Function.update_of_ne (fun c => m (by simp [c])) _ _), List.length_cons, pow_succ, split_sum, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]; refine sum_congr rfl fun i m => ?_
    have m := mem_range.1 m
    rw [mono, Nat.mul_add_mod, Nat.mod_eq_of_lt m, Nat.mul_add_div D.succ_pos, Nat.div_eq_of_lt m, Nat.add_zero, same k out, Function.update_self, mul_assoc]; rfl
end
theorem ψE_bij : Function.Bijective ψE := ⟨ψE_inj, fun a => ⟨_, (ψE_el _).trans (backE a)⟩⟩
theorem ψG_bij : Function.Bijective ψG := ⟨ψG_inj, fun a => ⟨_, (ψG_el _).trans (Gf.ofNat_toNat a)⟩⟩
theorem injE {D} (h : D < 2 ^ 64) : Set.InjOn mkE (Set.Iio (D + 1)) := fun a x b y e => by
  have := congrArg numE e; simp only [numE, mkE, to_of, Set.mem_Iio] at *; omega
variable [KL.Big modulus]
theorem storeE (vs : List KL.Var) (a : List ℕ → BinaryField) (b) (h : ∀ l, KL.In l (vs.map (·.top) ++ [1]) → ψE (a l.dropLast) = b l.dropLast) :
    wordsOf binaryElement vs a = KL.Bin.store (vs.map (·.top) ++ [1]) b := by
  unfold wordsOf KL.Bin.store
  refine within_clip fun l m => congrArg Nat.cast ?_
  rw [least_eq ψE ψE_inj _ mkE numE ψE_el backE (fun n => by simp only [numE, mkE, to_of]; omega), h l m]
  have k := last_le m
  generalize l.getLastD 0 = j at k
  generalize b l.dropLast = a
  have := bf_lt a.c0; have := bf_lt a.c1
  interval_cases j <;> simp [numE, Ef.co] <;> omega
theorem storeG' (vs : List KL.Var) (a : List ℕ → ThirdField) (b) (h : ∀ l, KL.In l (vs.map (·.top) ++ [1]) → ψG (a l.dropLast) = b l.dropLast) :
    wordsOf thirdElement vs a = KL.storeG (vs.map (·.top) ++ [1]) b := by
  unfold wordsOf KL.storeG
  refine within_clip fun l m => ?_
  rw [least_eq ψG ψG_inj _ Gf.ofNat Gf.toNat ψG_el Gf.ofNat_toNat (fun n => by rw [Gf.toNat_ofNat]; exact Nat.mod_le ..), h l m]
theorem lowE (vs : List KL.Var) (a : List ℕ → BinaryField) (b) (h : ∀ l, ψE (a l) = b l) :
    (fun l => wordsOf binaryElement vs a (l ++ [0])) = KL.lowOf (vs.map (·.top)) b := by
  rw [storeE vs a b fun _ _ => h _]; funext l
  have e : List.Forall₂ (· ≤ ·) (l ++ [0]) (vs.map (·.top) ++ [1]) ↔ List.Forall₂ (· ≤ ·) l (vs.map (·.top)) := by
    rw [← List.forall₂_reverse_iff]; simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.forall₂_cons, List.forall₂_reverse_iff, Nat.zero_le, true_and]
  simp only [KL.Bin.store, KL.lowOf, KL.clip, e]; simp [Ef.co]
variable {slots size : ℕ} (t : KL.Tape modulus slots size)
/-- The implementation's tape as the page's. -/
def tapeOf : RandomTape := fun i j => if h : i < slots ∧ j < size then ((t ⟨i, h.1⟩ ⟨j, h.2⟩).1, (t ⟨i, h.1⟩ ⟨j, h.2⟩).2.toNat) else 0
theorem cell_lt (i j) : (tapeOf t i j).2 < 2 ^ 64 := by unfold tapeOf; split; exacts [bf_lt _, by simp]
theorem array_eq {shape} (fits : KL.volume shape ≤ size) (s) : (tapeOf t).array s shape = KL.tapeLeaf t s shape := by
  refine within_clip fun l m => ?_
  have := (KL.flat_lt m).trans_le fits
  rw [flat_eq]; unfold tapeOf; by_cases h : s < slots <;> simp [h, this]
theorem words_eq (few : size ≤ 2 ^ 64) (s shape) : KL.wordsOf (KL.tapeLeaf t s) shape = KL.clip shape fun l => ((tapeOf t s (KL.flat shape l)).2 : Scalar) := by
  funext l
  simp only [KL.wordsOf, KL.tapeLeaf, KL.clip, List.forall₂_cons, le_refl, true_and, List.tail_cons]
  split; swap; · rfl
  rename_i m
  have := KL.flat_lt m
  rw [dif_neg (by simp only [KL.flat]; omega)]; unfold tapeOf; split <;> simp_all
theorem cell_val (i j) : (((tapeOf t i j).2 : ℕ) : Scalar).val = (tapeOf t i j).2 := ZMod.val_cast_of_lt ((cell_lt t i j).trans (by unfold modulus; norm_num))
theorem word_at (few : size ≤ 2 ^ 64) (s) {n j} (le : j ≤ n) : (KL.wordsOf (KL.tapeLeaf t s) [n] [j]).val = (tapeOf t s j).2 := by
  rw [words_eq t few, KL.clip, if_pos (by simpa using le), cell_val]; simp [KL.flat, KL.volume]
theorem tapeNumber_eq (few : size ≤ 2 ^ 64) (s n) : KL.longOf n (KL.tapeLeaf t s) = (tapeOf t).number s n := by
  unfold KL.longOf KL.long RandomTape.number
  refine congrArg (· % _) (sum_congr rfl fun j m => ?_)
  rw [word_at t few s (Nat.lt_succ_iff.1 (mem_range.1 m)), Nat.mod_eq_of_lt (cell_lt ..), pow_mul]
theorem far_at (s N) {n j} (le : j ≤ n) : KL.tapeLeaf t s [N, n] [N, j] =
    if N * (n + 1) + j < size then (tapeOf t s (N * (n + 1) + j)).1 else ((tapeOf t s j).2 : ℕ) := by
  rw [KL.tapeLeaf, KL.clip, if_pos (by simpa using le)]
  simp only [List.tail_cons, show KL.flat [N, n] [N, j] = N * (n + 1) + j by simp [KL.flat, KL.volume], show KL.flat [n] [j] = j by simp [KL.flat, KL.volume], tapeOf]
  split_ifs <;> simp_all
theorem farNumber_eq (N) (e : 2 ^ 64 = N) (s n) : KL.longOf n (KL.tapeLeaf t s) = RandomTape.number (fun line k =>
    if size ≤ N * (n / 64 + 1) + k then tapeOf t line k else (0, (tapeOf t line (N * (n / 64 + 1) + k)).1.val % N)) s n := by
  rw [KL.longOf, KL.long, RandomTape.number, sum_congr rfl fun j m => ?_]
  rw [pow_mul, KL.wordsOf, e, far_at t s _ (Nat.lt_succ_iff.1 (mem_range.1 m))]; simp only [← not_le, ite_not]; split; swap; · rfl
  rw [cell_val, Nat.mod_eq_of_lt ((cell_lt ..).trans_eq e)]
end Check
