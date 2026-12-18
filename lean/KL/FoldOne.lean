-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FoldOne.lean: one row weight. Tosses add rows to a single folded row, and the outside points are ready for them. -/
import KL.FoldLine
import KL.CodesMix
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve Polynomial CodesKit Single
open scoped NNRat
namespace Single
variable {F : Type} [Field F] {pt : ℕ → F} {m cnt : ℕ} (z : Fin m → F) {C : Code}
theorem evalF_join (k : Fin cnt → F) (w₀ w₁ len x) : evalF (joinF k w₀ w₁) len x = evalF w₀ len x + ∑ t, k t * evalF (w₁ t) len x := by
  simp only [evalF, joinF, add_mul, sum_add_distrib, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]
theorem sided_join (k : Fin cnt → F) (w₀ w₁ skip len X b) : sided skip len X (joinF k w₀ w₁) b = sided skip len X w₀ b + ∑ t, k t * sided skip len X (w₁ t) b := by
  simp only [sided, joinF, mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  split <;> simp [add_mul, sum_mul, mul_assoc]
theorem sided_congr {skip len X b} {w w' : ℕ → F} (h : ∀ c < len, w c = w' c) : sided skip len X w b = sided skip len X w' b := sum_congr rfl fun c hc => by rw [h c (mem_range.1 hc)]
theorem sided_both (skip len) (X w : ℕ → F) : sided skip len X w false + sided skip len X w true = ∑ c ∈ range len, w c * X c := by
  rw [sided, sided, ← sum_add_distrib]; exact sum_congr rfl fun c _ => by by_cases c < skip <;> simp [*]
theorem sided_past (skip len) (w : ℕ → F) (x) : sided skip len (x ^ ·) w false = pastF w skip len x := by
  rw [pastF_cut]; exact sum_congr rfl fun c _ => by by_cases h : c < skip; exacts [by simp [cut, h], by simp [cut, h, not_lt.1 h]]
theorem sided_ahead {skip len} (le : skip ≤ len) (X w : ℕ → F) : sided skip len X w true = ∑ c ∈ range skip, w c * X c := by
  rw [sided, ← sum_filter]; exact sum_congr (by ext; simp; omega) fun _ _ => rfl
/-- Both parts of each row at each point. -/
noncomputable def parts {Row : Type} (skip len : ℕ) (z : Fin m → F) : Words F Row len →ₗ[F] Fin m × Bool → Row → F where
  toFun c j r := sided skip len (z j.1 ^ ·) (c r).1.coeff j.2
  map_add' a b := funext₂ fun j r => by
    simp only [sided, Pi.add_apply, ← sum_add_distrib]; exact sum_congr rfl fun c _ => by split <;> simp [add_mul]
  map_smul' a b := funext₂ fun j r => by
    simp only [sided, Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]; exact sum_congr rfl fun c _ => by split <;> simp [mul_assoc]
theorem parts_finer {Row : Type} {skip len} (z : Fin m → F) (d : Words F Row len) (h : parts skip len z d = 0) : cols z d = 0 := funext₂ fun j r =>
  (evalF_coeff (low d r) _).symm.trans ((sided_both skip ..).symm.trans ((congrArg₂ (· + ·) (congrFun₂ h (j, false) r) (congrFun₂ h (j, true) r)).trans (add_zero _)))
theorem sided_polyOf (skip len X b) (w : ℕ → F) : sided skip len X (polyOf w len).coeff b = sided skip len X w b := sided_congr fun c hc => by rw [coeff_polyOf, if_pos hc]
theorem laps_johnson {l} (h : lapsFit C l) : C.johnson := by cases l; exacts [h, (of_decide_eq_true h).1]
variable {K : Type} [Field K] [Algebra F K] [Fintype F] [Fintype K] (β : K ≃ₗ[F] (Fin 2 → F)) (inj : Injective fun i : Fin C.n => pt i) (h : C.johnson)
include β inj h
/-- Two folds are one over the field of degree two. -/
theorem pair_count (b : ℕ → F) (a : Fin m × Bool → F) (W : Fin cnt → ℕ → F) (Y : Fin cnt → Fin m × Bool → F) :
    ∃ E : Finset (Fin 2 → Fin cnt → F), #E * Fintype.card F ^ 2 ≤ (cnt * C.line + C.list) * (Fintype.card F ^ cnt) ^ 2 ∧ ∀ k ∉ E, ∀ (c : Fin 2 → ℕ → F) B, #B ≤ C.e →
      (∀ s, ∀ i < C.n, i ∉ B → joinF (k s) (![b, 0] s) W i = evalF (c s) C.len (pt i)) → (∀ s j, joinF (k s) (![a, 0] s) Y j = sided C.skip C.len (z j.1 ^ ·) (c s) j.2) →
      ∃ w₀ w₁, fitsF pt z C b a w₀ ∧ (∀ t, fitsF pt z C (W t) (Y t) (w₁ t)) ∧ ∀ s, ∀ i < C.len, c s i = joinF (k s) (![w₀, 0] s) w₁ i := by
  classical
  obtain ⟨E, size, good⟩ := combination h ((algebraMap F K).injective.comp inj) (fun i => β.symm fun s => ![b, 0] s i) fun t i => algebraMap F K (W t i)
  obtain ⟨L, short, -, mem⟩ := lists inj h (Row := Option (Fin cnt)) (·.elim b W)
  choose R few fits using fun P : Option (Fin cnt) → F[X] => roots (fun j => β.symm ![a j - sided C.skip C.len (z j.1 ^ ·) (P none).coeff j.2, 0])
    fun j t => algebraMap F K (Y t j - sided C.skip C.len (z j.1 ^ ·) (P t).coeff j.2)
  have one : Injective fun (k : Fin 2 → Fin cnt → F) t => β.symm (k · t) := fun _ _ e => funext₂ fun s t => congrFun (β.symm.injective (congrFun e t)) s
  refine ⟨(E ∪ L.biUnion R).preimage _ one.injOn, ?_, fun k out c B small agree answers => ?_⟩
  · rw [← pow_mul, mul_comm cnt 2, pow_mul, show Fintype.card F ^ 2 = Fintype.card K by rw [Fintype.card_congr β.toEquiv]; simp, add_mul, mul_assoc]
    refine (Nat.mul_le_mul_right _ ((card_le_card_of_injOn _ (fun c hc => mem_preimage.1 hc) one.injOn).trans (card_union_le _ _))).trans ?_
    rw [add_mul]
    exact Nat.add_le_add size ((card_biUnion_mul _ _ fun P _ => few P).trans (Nat.mul_le_mul_right _ short))
  rw [mem_preimage, mem_union, not_or] at out
  obtain ⟨-, rest⟩ := good _ out.1 (off C.n B) (card_off _ _ small) ((codeWord_iff ..).2 ⟨fun i => β.symm (c · i), fun i hi => by
    refine β.injective (funext fun s => ?_)
    rw [coords]
    refine Eq.trans ?_ (descend ((LinearMap.proj s).comp β.toLinearMap) _ _ _).symm
    simpa [joinF] using agree s i i.2 (mem_off.1 hi)⟩)
  choose v hv using fun t => (codeWord_iff ..).1 (rest t)
  let φ : K →ₗ[F] F := ((LinearMap.proj 0).comp β.toLinearMap).comp (LinearMap.mulRight F (β.symm 1))
  have hφ (x : F) : φ (algebraMap F K x) = x := by simp [φ, ← Algebra.smul_def]
  obtain ⟨w₁, a₁⟩ : ∃ w₁ : Fin cnt → ℕ → F, ∀ i < C.n, i ∉ B → ∀ t, W t i = evalF (w₁ t) C.len (pt i) := ⟨fun t c => φ (v t c), fun i hi hB t => by
    have := congrArg φ (hv t ⟨i, hi⟩ (mem_off.2 hB))
    rwa [comp_apply, descend, hφ] at this⟩
  obtain ⟨w₀, a₀⟩ : ∃ w₀ : ℕ → F, ∀ i < C.n, i ∉ B → b i = evalF w₀ C.len (pt i) := ⟨joinF (-k 0) (c 0) w₁, fun i hi hB => by
    simp [evalF_join, ← agree 0 i hi hB, ← a₁ i hi hB, joinF]⟩
  have same (s) : ∀ i < C.len, c s i = joinF (k s) (![w₀, 0] s) w₁ i := unique' inj (johnson_iff.1 h).1 B small fun i hi hB => by
    rw [evalF_join, ← agree s i hi hB]
    fin_cases s <;> simp [joinF, a₀ i hi hB, a₁ i hi hB, evalF]
  have zero := fits _ _ (fun hin => out.2 (mem_biUnion.2 ⟨_, mem (·.elim w₀ w₁) B small fun i hi hB r => by cases r; exacts [a₀ i hi hB, a₁ i hi hB _], hin⟩)) fun j => by
    refine β.injective (funext fun s => ?_)
    have := answers s j
    rw [sided_congr (same s), sided_join, joinF] at this
    rw [coords]
    simp only [sided_polyOf, Option.elim, mul_sub, sum_sub_distrib, map_zero, Pi.zero_apply]
    fin_cases s <;> simp [show sided C.skip C.len (z j.1 ^ ·) 0 j.2 = 0 by simp [sided]] at this ⊢ <;> linear_combination this
  simp only [sided_polyOf, Option.elim, map_eq_zero, LinearEquiv.map_eq_zero_iff, sub_eq_zero] at zero
  exact ⟨w₀, w₁, ⟨fun j => sub_eq_zero.1 (congrFun (zero j).1 0), B, small, a₀⟩, fun t => ⟨fun j => (zero j).2 t, B, small, fun i hi hB => a₁ i hi hB t⟩, same⟩

open Classical in
/-- **One fold.** A uniform weight is a uniform point of a uniform line. -/
theorem one_count (s : Lap) (h' : (C.at s.e).johnson) (le : s.e ≤ C.e) (room : strayTop C.e s.e < s.pass) (b : ℕ → F) (W : Fin s.cnt → ℕ → F) :
    ∃ S : Finset (Fin m → F), #S * triples (strayTop C.e s.e) s.pass ≤ (Fintype.card F * (C.at s.e).list) ^ 3 * C.len ^ m ∧
      ∀ z ∉ S, ∀ a Y, #{k | ¬ splitsF pt z C s.e b a W Y k} ≤ s.miss (Fintype.card F) C * Fintype.card F ^ s.cnt := by
  obtain ⟨S, size, good⟩ := strays (C := C.at s.e) (m := m) inj h' univ (fun (k : Fin 2 → Fin s.cnt → F) i (_ : Unit) => joinF (k 0) b W i) (fun k i _ => joinF (k 1) 0 W i)
    le room (parts C.skip C.len) parts_finer (fun _ => univ) fun _ => card_univ.le
  refine ⟨S, size, fun z out a Y => ?_⟩
  obtain ⟨E, few, pair⟩ := pair_count z β inj h b a W Y
  have mean := good z out (fun k j _ => joinF (k 0) a Y j) fun k j _ => joinF (k 1) 0 Y j
  have line {ι : Type} (k : Fin 2 → Fin s.cnt → F) (x : F) (b : ι → F) (W i) : joinF (k 0 + x • k 1) b W i = joinF (k 0) b W i + x * joinF (k 1) 0 W i := by
    simp [joinF, add_mul, sum_add_distrib, mul_sum, mul_assoc, add_assoc]
  rw [← card_sigma] at mean
  have all := (card_le_card_of_injOn (fun q => (⟨![q.1 - q.2.2 • q.2.1, q.2.1], q.2.2⟩ : (_ : Fin 2 → Fin s.cnt → F) × F))
    (s := ({k | ¬ splitsF pt z C s.e b a W Y k} : Finset _) ×ˢ (univ : Finset ((Fin s.cnt → F) × F))) (fun ⟨k₀, k₁, x⟩ hq => ?_) fun ⟨k₀, k₁, x⟩ _ ⟨l₀, l₁, y⟩ _ e => ?_).trans
    ((card_union_le _ (E.sigma fun _ => univ)).trans (Nat.add_le_add_right mean _))
  · simp only [card_product, card_univ, card_sigma, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, sum_const, smul_eq_mul] at all
    have pos : (0 : ℚ≥0) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
    generalize Fintype.card F = q at *
    refine le_of_mul_le_mul_right (a := (q : ℚ≥0) ^ s.cnt * q * q) ?_ (by positivity)
    rw [← mul_assoc, Lap.miss]
    refine le_trans (b := ((s.pass * (q ^ s.cnt) ^ 2 * q + (s.cnt * C.line + C.list) * (q ^ s.cnt) ^ 2 : ℕ) : ℚ≥0)) ?_ (le_of_eq (by push_cast; field_simp))
    exact_mod_cast (Nat.mul_le_mul_right q all).trans (by rw [add_mul, mul_assoc #E, ← sq]; omega)
  · have bad := (mem_filter.1 (mem_product.1 hq).1).2
    refine mem_union.2 (or_iff_not_imp_right.2 fun fine => mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩)
    dsimp only at fine bad ⊢
    generalize hk : ![k₀ - x • k₁, k₁] = k at fine
    obtain rfl : k₀ = k 0 + x • k 1 := by simp [← hk]
    obtain ⟨w, hw⟩ := not_forall.1 bad
    obtain ⟨⟨fit, B, small, near⟩, no⟩ := Classical.not_imp.1 hw
    refine ⟨fun _ => ⟨polyOf w C.len, mem_degreeLT.2 (degree_polyOf _ _)⟩, ⟨B, small, fun i hi hB => funext fun _ => (line ..).symm.trans ((near i hi hB).trans (eval_polyOf ..).symm)⟩,
      funext₂ fun j _ => (sided_polyOf ..).trans ((fit j).symm.trans (line ..)), fun ⟨c₀, c₁, B, small, o₀, o₁, a₀, a₁, e⟩ => no ?_⟩
    obtain ⟨w₀, w₁, u, v, same⟩ := pair k (fun g => fine (mem_sigma.2 ⟨g, mem_univ _⟩)) ![(c₀ ()).1.coeff, (c₁ ()).1.coeff] B small
      (Fin.forall_fin_two.2 ⟨fun i hi hB => (congrFun (o₀ i hi hB) ()).trans (evalF_coeff (low c₀ ()) _).symm, fun i hi hB => (congrFun (o₁ i hi hB) ()).trans (evalF_coeff (low c₁ ()) _).symm⟩)
      (Fin.forall_fin_two.2 ⟨fun j => (congrFun₂ a₀ j ()).symm, fun j => (congrFun₂ a₁ j ()).symm⟩)
    refine ⟨w₀, w₁, u, v, fun i hi => ?_⟩
    have := congrArg (fun c => (c ()).1.coeff i) e
    rw [line, ← show (c₀ ()).1.coeff i = joinF (k 0) w₀ w₁ i from same 0 i hi, ← show (c₁ ()).1.coeff i = joinF (k 1) 0 w₁ i from same 1 i hi]
    simpa [coeff_polyOf, hi] using this
  · obtain ⟨e, rfl⟩ : _ ∧ x = y := by simpa only [Sigma.mk.injEq, heq_eq_eq] using e
    obtain rfl : k₁ = l₁ := congrFun e 1
    obtain rfl : k₀ = l₀ := sub_left_inj.1 (congrFun e 0)
    rfl
omit h inj β in
theorem triples_pos {e e' τ : ℕ} (le : e' ≤ e) (room : strayTop e e' < τ) : 0 < triples (strayTop e e') τ := by
  have : 0 < strayTop e e' := Nat.div_pos (by omega) (by omega)
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
omit h inj in
open Classical in
/-- **The running fold.** Few outside points are unready. -/
theorem ready_count : ∀ (plan : List (Lap × (List ℕ → F))) {C : Code}, (Injective fun i : Fin C.n => pt i) → lapsFit C (plan.map (·.1)) → ∀ b,
    #{z : Fin m → F | ¬ readyF pt z C b plan} ≤ lapsNeed (Fintype.card F) C (plan.map (·.1)) * C.len ^ m
  | [], _, _, _, _ => by simp [readyF]
  | s :: rest, C, inj, fit, b => by
    obtain ⟨h, le, room, fit⟩ := of_decide_eq_true fit
    obtain ⟨S, size, good⟩ := one_count (m := m) β inj h s.1 (laps_johnson fit) le room b (s.1.rows s.2)
    have later := later_le univ (fun k z => ¬ readyF pt z (C.at s.1.e) (joinF k b (s.1.rows s.2)) rest) (fun k _ => by convert ready_count rest (C := C.at s.1.e) inj fit _) (2 ^ s.1.gap)
    rw [List.map_cons, lapsNeed, add_mul, mul_assoc, div_mul_eq_mul_div]
    refine le_trans ?_ (add_le_add (a := (#S : ℚ≥0)) ((le_div_iff₀ (Nat.cast_pos.2 (triples_pos le room))).2 (by exact_mod_cast size)) (later.trans_eq (by push_cast; rfl)))
    rw [← Nat.cast_add, Nat.cast_le]
    refine le_trans (card_le_card fun z hz => mem_union.2 (or_iff_not_imp_left.2 fun out => ?_)) (card_union_le _ _)
    rw [mem_filter] at hz ⊢
    refine ⟨mem_univ _, fun g => hz.2 ⟨good z out, ?_⟩⟩
    convert g; simp
end Single
end KL
