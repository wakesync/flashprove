-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. VCV-io (Copyright (c) 2024, 2025, 2026 Devon Tuma; Copyright (c) 2025, 2026 Quang Dao; Copyright (c) 2026 Oleksandr Vovkotrub; Copyright (c) 2026 VCVio Contributors; Apache-2.0) for a part.
HashCoreProof/FS/Game.lean: a run under a fixed hash function with the list of its queries, and the
bound on an event by what each query adds given the queries before it.
-/
import VerifiableInference.RandomOracleModel
noncomputable section
open scoped Classical ENNReal
open VerifiableInference MeasureTheory
namespace HashCore.Game

abbrev Alg := RandomizedOracleAlgorithm
abbrev Qs := List BitString
abbrev μ := uniformRandomOracle

instance : IsProbabilityMeasure μ := by unfold μ uniformRandomOracle; infer_instance

/-- The mean over a finite type. -/
def avg {ι : Type} [Fintype ι] (f : ι → ℝ≥0∞) : ℝ≥0∞ := ∑ i, (Fintype.card ι : ℝ≥0∞)⁻¹ * f i

theorem avg_mono {ι : Type} [Fintype ι] {f g : ι → ℝ≥0∞} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_right (h i) _

theorem avg_const {ι : Type} [Fintype ι] [Nonempty ι] (c : ℝ≥0∞) : avg (fun _ : ι => c) = c := by
  rw [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

theorem avg_le {ι : Type} [Fintype ι] [Nonempty ι] {f : ι → ℝ≥0∞} {c} (h : ∀ i, f i ≤ c) :
    avg f ≤ c := (avg_mono h).trans (avg_const c).le

theorem avg_add {ι : Type} [Fintype ι] (f g : ι → ℝ≥0∞) :
    avg (fun i => f i + g i) = avg f + avg g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (f : κ → ℝ≥0∞) :
    avg (fun i => f (e i)) = avg f := by
  rw [avg, avg, Fintype.card_congr e]
  exact e.sum_comp fun k => (Fintype.card κ : ℝ≥0∞)⁻¹ * f k

theorem avg_prod {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι × κ → ℝ≥0∞) :
    avg f = avg fun k => avg fun i => f (i, k) := by
  simp only [avg, Fintype.sum_prod_type_right, Finset.mul_sum, Fintype.card_prod, Nat.cast_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.mul_inv (by simp) (by simp), mul_comm (_⁻¹) (_⁻¹), mul_assoc]

theorem prob_uniform {ι : Type} [Fintype ι] [Nonempty ι] (E : Set ι) :
    eventProbability (PMF.uniformOfFintype ι) E = avg fun i => if i ∈ E then 1 else 0 := by
  rw [eventProbability, PMF.toOuterMeasure_apply, tsum_fintype, avg]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ E <;> simp [h]

theorem lintegral_avg {ι : Type} [Fintype ι] {F : ι → Hash → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) :
    ∫⁻ h, avg (fun i => F i h) ∂μ = avg fun i => ∫⁻ h, F i h ∂μ := by
  unfold avg
  rw [lintegral_finset_sum _ fun i _ => (hF i).const_mul _]
  exact Finset.sum_congr rfl fun i _ => lintegral_const_mul _ (hF i)

variable {α β : Type}

/-- The mean of F on the result and the queries, newest first, of a run under h after the queries xs. -/
def ex (h : Hash) : Alg α → Qs → (α → Qs → ℝ≥0∞) → ℝ≥0∞
  | .done a, xs, F => F a xs
  | .query x k, xs, F => ex h (k (h x)) (x :: xs) F
  | .sample _ k, xs, F => avg fun i => ex h (k i) xs F

/-- The run can end in the result r with the queries ys. -/
def Reach (h : Hash) : Alg α → Qs → α → Qs → Prop
  | .done a, xs, r, ys => r = a ∧ ys = xs
  | .query x k, xs, r, ys => Reach h (k (h x)) (x :: xs) r ys
  | .sample _ k, xs, r, ys => ∃ i, Reach h (k i) xs r ys

theorem ex_mono {h : Hash} {F G : α → Qs → ℝ≥0∞} : ∀ (a : Alg α) (xs : Qs),
    (∀ r ys, Reach h a xs r ys → F r ys ≤ G r ys) → ex h a xs F ≤ ex h a xs G
  | .done _, _, e => e _ _ ⟨rfl, rfl⟩
  | .query _ k, _, e => ex_mono (k _) _ e
  | .sample _ k, _, e => avg_mono fun i => ex_mono (k i) _ fun r ys q => e r ys ⟨i, q⟩

theorem ex_const (h : Hash) (c : ℝ≥0∞) : ∀ (a : Alg α) (xs : Qs), ex h a xs (fun _ _ => c) = c
  | .done _, _ => rfl
  | .query _ k, _ => ex_const h c (k _) _
  | .sample _ k, xs => by simp only [ex, ex_const h c, avg_const]

theorem ex_add (h : Hash) (F G : α → Qs → ℝ≥0∞) : ∀ (a : Alg α) (xs : Qs),
    ex h a xs (fun r ys => F r ys + G r ys) = ex h a xs F + ex h a xs G
  | .done _, _ => rfl
  | .query _ k, _ => ex_add h F G (k _) _
  | .sample _ k, xs => by simp only [ex, ex_add h F G, avg_add]

theorem prob_run (h : Hash) (E : Set α) : ∀ (a : Alg α) (xs : Qs),
    eventProbability (a.run h) E = ex h a xs fun r _ => if r ∈ E then 1 else 0
  | .done a, _ => by
    simp only [RandomizedOracleAlgorithm.run, eventProbability, PMF.toOuterMeasure_pure_apply, ex]
  | .query _ k, _ => prob_run h E (k _) _
  | .sample _ k, xs => by
    simp only [RandomizedOracleAlgorithm.run, eventProbability, PMF.toOuterMeasure_bind_apply, ex, avg,
      tsum_fintype, PMF.uniformOfFintype_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (prob_run h E (k i) xs)

theorem reach_bind {h : Hash} {f : α → Alg β} {r ys} : ∀ {a : Alg α} {xs},
    Reach h (a.bind f) xs r ys → ∃ v zs, Reach h a xs v zs ∧ Reach h (f v) zs r ys
  | .done a, xs, e => ⟨a, xs, ⟨rfl, rfl⟩, e⟩
  | .query _ k, _, e => reach_bind (a := k _) e
  | .sample _ k, _, ⟨i, e⟩ => let ⟨v, zs, a, b⟩ := reach_bind (a := k i) e; ⟨v, zs, ⟨i, a⟩, b⟩

theorem Reach.bound {h : Hash} {r ys} : ∀ {a : Alg α} {xs n}, a.QueryBound n → Reach h a xs r ys →
    xs <:+ ys ∧ ys.length ≤ xs.length + n
  | .done _, _, _, _, e => by rw [e.2]; exact ⟨List.suffix_refl _, Nat.le_add_right ..⟩
  | .query _ _, _, 0, q, _ => q.elim
  | .query _ k, _, n + 1, q, e => by
    have := Reach.bound (a := k _) (q _) e
    exact ⟨(List.suffix_cons _ _).trans this.1, by simpa [add_assoc, add_comm 1] using this.2⟩
  | .sample _ k, _, n, q, ⟨i, e⟩ =>
    Reach.bound (a := k i) (by cases n <;> exact q i) e

theorem reach_log {h : Hash} {ys} : ∀ {a : Alg α} {r xs}, Reach h a.withQueryLog xs r ys →
    Reach h a xs r.1 ys ∧ ys.map (fun x => (x, h x)) = r.2.reverse ++ xs.map fun x => (x, h x)
  | .done _, _, _, ⟨a, b⟩ => by subst a b; exact ⟨⟨rfl, rfl⟩, rfl⟩
  | .query x k, _, xs, e => by
    obtain ⟨v, zs, a, rfl, rfl⟩ := reach_bind (a := (k (h x)).withQueryLog) e
    have := reach_log a
    exact ⟨this.1, by rw [this.2]; simp⟩
  | .sample _ k, _, _, ⟨i, e⟩ => (reach_log (a := k i) e).imp_left fun a => ⟨i, a⟩

/-- h, but h₀ on the queries xs. -/
def ov (xs : Qs) (h₀ h : Hash) : Hash := fun x => if x ∈ xs then h₀ x else h x

theorem measurable_ov (xs : Qs) (h₀ : Hash) : Measurable (ov xs h₀) :=
  measurable_pi_lambda _ fun x => by
    unfold ov; split
    exacts [measurable_const, measurable_pi_apply x]

theorem map_update (x : BitString) :
    ((PMF.uniformOfFintype Digest).toMeasure.prod μ).map
      (fun z => Function.update z.2 x z.1) = μ := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  by_cases hx : x ∈ s
  · have : (fun z : Digest × Hash => Function.update z.2 x z.1) ⁻¹' Set.pi s t
        = t x ×ˢ Set.pi (s.erase x) t := by
      ext ⟨d, h⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
      constructor
      · exact fun H => ⟨by simpa using H x hx, fun i hi => by simpa [hi.1] using H i hi.2⟩
      · intro H i hi
        by_cases e : i = x
        · subst e; simpa using H.1
        · simpa [e] using H.2 i ⟨e, hi⟩
    rw [this, Measure.prod_prod, μ, uniformRandomOracle, Measure.infinitePi_pi _ fun i _ => ht i,
      ← Finset.mul_prod_erase s _ hx]
  · have : (fun z : Digest × Hash => Function.update z.2 x z.1) ⁻¹' Set.pi s t
        = Set.univ ×ˢ Set.pi s t := by
      ext ⟨d, h⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ, true_and]
      exact forall₂_congr fun i hi => by
        rw [Function.update_of_ne (by rintro rfl; exact hx hi)]
    rw [this, Measure.prod_prod, μ, uniformRandomOracle, Measure.infinitePi_pi _ fun i _ => ht i]
    simp

/-- Drawing the value at one point afresh does not change the law of the hash function. -/
theorem resample (x : BitString) {F : Hash → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F h ∂μ = avg fun d => ∫⁻ h, F (Function.update h x d) ∂μ := by
  conv_lhs => rw [← map_update x]
  rw [lintegral_map hF (by fun_prop), lintegral_prod _ (by fun_prop), lintegral_fintype, avg]
  exact Finset.sum_congr rfl fun d _ => by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton d), mul_comm,
      PMF.uniformOfFintype_apply]

theorem ov_update {x : BitString} {xs : Qs} (n : x ∉ xs) (h₀ h : Hash) (d : Digest) :
    ov xs h₀ (Function.update h x d) = ov (x :: xs) (Function.update h₀ x d) h := by
  funext y
  by_cases e : y = x
  · subst e; simp [ov, n]
  · simp [ov, e]

/-- A new query has a uniform answer. -/
theorem ov_fresh {x : BitString} {xs : Qs} (n : x ∉ xs) (h₀ : Hash) {F : Hash → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ h, F (ov xs h₀ h) ∂μ
      = avg fun d => ∫⁻ h, F (ov (x :: xs) (Function.update h₀ x d) h) ∂μ := by
  refine (resample x (hF.comp (measurable_ov xs h₀))).trans ?_
  simp only [Function.comp, ov_update n]

/-- A comparison that holds given one more query holds without it. -/
theorem ov_le (x : BitString) (xs : Qs) (h₀ : Hash) {F G : Hash → ℝ≥0∞} (hF : Measurable F)
    (hG : Measurable G)
    (e : ∀ h₁, ∫⁻ h, F (ov (x :: xs) h₁ h) ∂μ ≤ ∫⁻ h, G (ov (x :: xs) h₁ h) ∂μ) :
    ∫⁻ h, F (ov xs h₀ h) ∂μ ≤ ∫⁻ h, G (ov xs h₀ h) ∂μ := by
  by_cases m : x ∈ xs
  · have : ov (x :: xs) h₀ = ov xs h₀ := by
      funext h y; by_cases q : y = x <;> simp [ov, q, m]
    simpa only [this] using e h₀
  · rw [ov_fresh m h₀ hF, ov_fresh m h₀ hG]
    exact avg_mono fun d => e _

/-- A weight on each query, given the queries before it. -/
abbrev Wt := Hash → BitString → Qs → ℝ≥0∞

/-- The weights of a list of queries. -/
def tot (Φ : Wt) (h : Hash) : Qs → ℝ≥0∞
  | [] => 0
  | x :: xs => Φ h x xs + tot Φ h xs

/-- The mean of the weights that a run adds. -/
def added (Φ : Wt) (h : Hash) : Alg α → Qs → ℝ≥0∞
  | .done _, _ => 0
  | .query x k, xs => Φ h x xs + added Φ h (k (h x)) (x :: xs)
  | .sample _ k, xs => avg fun i => added Φ h (k i) xs

theorem ex_tot (Φ : Wt) (h : Hash) : ∀ (a : Alg α) (xs : Qs),
    ex h a xs (fun _ ys => tot Φ h ys) = tot Φ h xs + added Φ h a xs
  | .done _, _ => (add_zero _).symm
  | .query x k, xs => by rw [ex, ex_tot Φ h, tot, added]; ring
  | .sample _ k, xs => by simp only [ex, ex_tot Φ h, added, avg_add, avg_const]

theorem measurable_at (x : BitString) {F : Digest → Hash → ℝ≥0∞} (hF : ∀ d, Measurable (F d)) :
    Measurable fun h => F (h x) h := by
  have : (fun h : Hash => F (h x) h) = fun h => ∑ d, if h x = d then F d h else 0 := by
    funext h; simp
  rw [this]
  exact Finset.measurable_sum _ fun d _ => Measurable.ite
    (measurableSet_eq_fun (measurable_pi_apply x) measurable_const) (hF d) measurable_const

theorem measurable_added {Φ : Wt} (m : ∀ x xs, Measurable fun h => Φ h x xs) :
    ∀ (a : Alg α) (xs : Qs), Measurable fun h => added Φ h a xs
  | .done _, _ => measurable_const
  | .query x k, xs => (m x xs).add (measurable_at x (F := fun d h => added Φ h (k d) (x :: xs))
      fun d => measurable_added m (k d) _)
  | .sample _ k, xs => by
    simp only [added, avg]
    exact Finset.measurable_sum _ fun i _ => (measurable_added m (k i) xs).const_mul _

theorem added_le {Φ Ψ : Wt} (mΦ : ∀ x xs, Measurable fun h => Φ h x xs)
    (mΨ : ∀ x xs, Measurable fun h => Ψ h x xs)
    (e : ∀ x xs h₀, ∫⁻ h, Φ (ov xs h₀ h) x xs ∂μ ≤ ∫⁻ h, Ψ (ov xs h₀ h) x xs ∂μ) :
    ∀ (a : Alg α) (xs : Qs) (h₀ : Hash),
      ∫⁻ h, added Φ (ov xs h₀ h) a xs ∂μ ≤ ∫⁻ h, added Ψ (ov xs h₀ h) a xs ∂μ
  | .done _, _, _ => le_rfl
  | .sample _ k, xs, h₀ => by
    simp only [added]
    rw [lintegral_avg fun i => (measurable_added mΦ (k i) xs).fun_comp (measurable_ov xs h₀),
      lintegral_avg fun i => (measurable_added mΨ (k i) xs).fun_comp (measurable_ov xs h₀)]
    exact avg_mono fun i => added_le mΦ mΨ e (k i) xs h₀
  | .query x k, xs, h₀ => by
    simp only [added]
    rw [lintegral_add_left ((mΦ x xs).fun_comp (measurable_ov xs h₀)),
      lintegral_add_left ((mΨ x xs).fun_comp (measurable_ov xs h₀))]
    refine add_le_add (e x xs h₀) (ov_le x xs h₀
      (F := fun h => added Φ h (k (h x)) (x :: xs)) (G := fun h => added Ψ h (k (h x)) (x :: xs))
      (measurable_at x (F := fun d h => added Φ h (k d) (x :: xs)) fun d => measurable_added mΦ _ _)
      (measurable_at x (F := fun d h => added Ψ h (k d) (x :: xs)) fun d => measurable_added mΨ _ _)
      fun h₁ => ?_)
    have : ∀ h, ov (x :: xs) h₁ h x = h₁ x := fun h => by simp [ov]
    simp only [this]
    exact added_le mΦ mΨ e (k _) _ h₁

/-- An event that needs T of the hash function or a weight Φ of at least 1 has chance at most that of
T plus the bound on the weights Ψ, if Ψ bounds Φ in the mean given the queries before. -/
theorem prob_le {a : Alg α} {E : Set α} {Φ Ψ : Wt} {T : Hash → ℝ≥0∞} {B : ℝ≥0∞}
    (mΦ : ∀ x xs, Measurable fun h => Φ h x xs) (mΨ : ∀ x xs, Measurable fun h => Ψ h x xs)
    (mT : Measurable T)
    (e : ∀ x xs h₀, ∫⁻ h, Φ (ov xs h₀ h) x xs ∂μ ≤ ∫⁻ h, Ψ (ov xs h₀ h) x xs ∂μ)
    (cover : ∀ h r ys, Reach h a [] r ys → r ∈ E → 1 ≤ T h + tot Φ h ys)
    (bound : ∀ h r ys, Reach h a [] r ys → tot Ψ h ys ≤ B) : Prob a E ≤ ∫⁻ h, T h ∂μ + B := by
  have nil : ∀ h₀ h, ov [] h₀ h = h := fun _ _ => funext fun _ => by simp [ov]
  have one : ∀ h, eventProbability (a.run h) E ≤ T h + added Φ h a [] := fun h => by
    rw [prob_run h E a []]
    refine (ex_mono (G := fun _ ys => T h + tot Φ h ys) a [] fun r ys q => ?_).trans ?_
    · split
      exacts [cover h r ys q ‹_›, zero_le]
    · rw [ex_add, ex_const, ex_tot, tot, zero_add]
  refine (lintegral_mono one).trans ?_
  rw [lintegral_add_left mT]
  refine add_le_add le_rfl ?_
  have := added_le mΦ mΨ e a [] default
  simp only [nil] at this
  refine this.trans ((lintegral_mono (g := fun _ => B) fun h => ?_).trans (by simp))
  have := ex_mono (h := h) (G := fun _ _ => B) a [] fun r ys q => bound h r ys q
  rwa [ex_tot, ex_const, tot, zero_add] at this

end HashCore.Game
