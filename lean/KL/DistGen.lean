-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DistGen.lean: the check matrix of MATRIX.md from a label's strings, and its tries against uniform draws. -/
import KL.DistUnion
import KL.DistBits
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option synthInstance.maxSize 2000
namespace KL.Dist
open Finset Function HZ Cube Cube2
open scoped Classical NNRat

/-- The stream of a dealing: a key for each place, a key for each first sum, 16 letters for each spot of the mix. -/
abbrev Str (S : ℕ) (P : Dl) := (Fin S → Fin (2 ^ 64)) × (Fin (P.B * P.c) → Fin (2 ^ 64)) × (Fin (P.B * P.c) → Fin 16 → Fin (2 ^ 16))
abbrev Dl.bits (S : ℕ) (P : Dl) : ℕ := S * 64 + (P.B * P.c * 64 + P.B * P.c * (16 * 16))
noncomputable def layS (S : ℕ) (P : Dl) : Lay (Str S P) (P.bits S) :=
  (Lay.many _ (.word 64)).pair ((Lay.many _ (.word 64)).pair (.many _ (.many _ (.word 16))))
/-- Slot y is in cube y div 2^k at address y mod 2^k. -/
def slotE {S : ℕ} {P : Dl} (h : S = P.M * 2 ^ (P.r + 1)) : Fin S ≃ Fin P.M × Lab (P.r + 1) := (finCongr h).trans (cubeOf _ _)
/-- Sorts, flips and letters. -/
noncomputable def parse {S : ℕ} {P : Dl} (h : S = P.M * 2 ^ (P.r + 1)) (y : Str S P) : Dr (Fin S) (Fin (2 ^ 16)) P :=
  (((Tuple.sort y.1).symm.trans (slotE h), fun x => bitOf 63 (y.1 x)), (Tuple.sort y.2.1).symm.trans finProdFinEquiv.symm,
    fun f => y.2.2 ((Tuple.sort y.2.1).symm (P.emb f)))

/-- The fields of the instruction; n + 1 tries. -/
structure Mat where
  (S A n : ℕ) (P Q R : Dl) (two : Bool)
  hP : S = P.M * 2 ^ (P.r + 1)
  hQ : S = Q.M * 2 ^ (Q.r + 1)
  hR : S = R.M * 2 ^ (R.r + 1)
namespace Mat
variable (m : Mat)
abbrev Raw := Str m.S m.P × Str m.S m.Q × Str m.S m.R
abbrev T := Try (Fin m.S) (Fin (2 ^ 16)) m.P m.Q m.R
abbrev bits : ℕ := (m.n + 1) * (m.P.bits m.S + (m.Q.bits m.S + m.R.bits m.S))
abbrev sums : ℕ := m.P.B * 16 + (m.Q.B * 16 + m.R.B * 16)
noncomputable def lay : Lay (Fin (m.n + 1) → m.Raw) m.bits := .many _ ((layS _ _).pair ((layS _ _).pair (layS _ _)))
/-- Dealing 0 puts place x in slot x. -/
def fix (z : m.T) : m.T := (((slotE m.hP, z.1.1.2), z.1.2), z.2)
noncomputable def tryOf (y : m.Raw) : m.T := m.fix (parse m.hP y.1, parse m.hQ y.2.1, parse m.hR y.2.2)
/-- The first try that passes, or the last. -/
noncomputable def pick (ω : Fin (m.n + 1) → m.Raw) : Fin (m.n + 1) := if h : (univ.filter fun i => ¬ Quad (m.tryOf (ω i))).Nonempty then min' _ h else Fin.last _
noncomputable def drawn (ω : Fin (m.n + 1) → m.Raw) : m.T := m.tryOf (ω (m.pick ω))
def letter (u : Fin (2 ^ 16)) : ℤ := ((u : ℕ) % m.A : ℕ) - (m.A / 2 : ℕ)
def part {P : Dl} (z : Dr (Fin m.S) (Fin (2 ^ 16)) P) (x : Fin m.S) (o : Fin P.B × Fin 16) : ℤ := ∑ f, if (z.2.1 (P.emb f)).1 = o.1 then
  (if (z.1.1 x).1 = f.1 ∧ inH (z.1.1 x).2 f.2 = true then (if z.1.2 x then -1 else 1) else 0) * m.letter (z.2.2 f o.2) else 0
/-- K of one side: the sums of dealings 0, 1, 2 in turn. -/
def K (z : m.T) (x : Fin m.S) : Fin m.sums → ℤ := Fin.addCases (fun t => m.part z.1 x (finProdFinEquiv.symm t))
  (Fin.addCases (fun t => m.part z.2.1 x (finProdFinEquiv.symm t)) fun t => m.part z.2.2 x (finProdFinEquiv.symm t))
noncomputable def one (ω : Fin (m.n + 1) → m.Raw) : Fin m.S → Fin m.sums → ℤ := m.K (m.drawn ω)
noncomputable def both (ω : (Fin (m.n + 1) → m.Raw) × (Fin (m.n + 1) → m.Raw)) : Fin (m.S + m.S) → Fin m.sums → ℤ := Fin.addCases (m.one ω.1) (m.one ω.2)
end Mat

/-! ## Keys against uniform sorts -/

theorem dom_keys (n : ℕ) : Dom (Real.exp ((n : ℝ) ^ 2 / (2 * (2 ^ 63 : ℕ)))) fun k : Fin n → Fin (2 ^ 64) => ((Tuple.sort k).symm, fun x => bitOf 63 (k x)) := by
  refine Dom.of_law _ _ fun ⟨τ, b⟩ => le_trans ?_ (sort_law n (2 ^ 63) (by norm_num) (Equiv.refl _))
  have h1 : share (fun k : Fin n → Fin (2 ^ 64) => ((Tuple.sort k).symm, fun x => bitOf 63 (k x)) = (τ, b)) ≤
      share (fun k : Fin n → Fin (2 ^ 63) => Tuple.sort k = Equiv.refl _) * share fun c : Fin n → Bool => c = b := by
    rw [← both, ← share_equiv ((itemsSplit2 n).trans ((Equiv.arrowCongr τ (Equiv.refl _)).prodCongr (Equiv.refl _)))]
    refine share_mono fun k hk => ⟨Tuple.sort_eq_refl_iff_monotone.2 fun i j hij => ?_, congrArg Prod.snd hk⟩
    obtain rfl : (Tuple.sort k).symm = τ := congrArg Prod.fst hk
    exact Nat.div_le_div_right (Tuple.monotone_sort k hij)
  have h2 : share (fun c : Fin n → Bool => c = b) * 2 ^ n = 1 := by 
    rw [share_eq, card_eq_one.2 ⟨b, by ext; simp⟩]; simp
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  push_cast
  rw [mul_mul_mul_comm, h2, mul_one]

theorem dom_parse {S : ℕ} {P : Dl} (h : S = P.M * 2 ^ (P.r + 1)) (hS : S ≤ 2 ^ 26) (hN : P.B * P.c ≤ 2 ^ 26) : Dom (1001 / 1000) (parse h) := by
  have ex : ∀ n M : ℕ, n ≤ 2 ^ 26 → 2 ^ 63 ≤ M → Real.exp ((n : ℝ) ^ 2 / (2 * M)) ≤ 1 + 1 / 2 ^ 11 := fun n M hn hM => by
    have h1 : (n : ℝ) ≤ 2 ^ 26 := by exact_mod_cast hn
    have h2 : (2 : ℝ) ^ 63 ≤ M := by exact_mod_cast hM
    have h3 : (n : ℝ) ^ 2 / (2 * M) ≤ (2 ^ 26) ^ 2 / (2 * 2 ^ 63) := by gcongr
    have := Par.exp_small (x := (n : ℝ) ^ 2 / (2 * M)) (by rw [abs_of_nonneg (by positivity)]; exact h3.trans (by norm_num))
    rw [abs_of_nonneg (by positivity)] at this
    norm_num at h3 this ⊢; linarith
  have d1 := ((dom_keys S).mono (ex S _ hS le_rfl)).comp (Dom.equiv ((Equiv.equivCongr (Equiv.refl _) (slotE h)).prodCongr (Equiv.refl _))) (by norm_num)
  have d2 : Dom 1 fun y : Equiv.Perm (Fin (P.B * P.c)) × (Fin (P.B * P.c) → Fin 16 → Fin (2 ^ 16)) =>
      (y.1.trans finProdFinEquiv.symm, fun f => y.2 (y.1 (P.emb f))) := fun g _ => by
    rw [one_mul, avg_prod, avg_prod g, ← avg_equiv (Equiv.equivCongr (Equiv.refl (Fin (P.B * P.c))) finProdFinEquiv.symm)]
    exact le_of_eq (avg_congr fun τ => avg_comp (fun f => τ (P.emb f)) (τ.injective.comp P.emb.2) fun l => g (τ.trans finProdFinEquiv.symm, l))
  have d3 := ((((Dom.sort _ (2 ^ 64) (by norm_num)).mono (ex _ _ hN (by norm_num))).prodMap (Dom.equiv (Equiv.refl _)) zero_le_one).comp d2 (by norm_num))
  exact Dom.congr (fun _ => rfl) ((d1.prodMap d3 (by norm_num)).mono (by norm_num))

/-- Places under other names. -/
def Dr.re {ι Λ : Type} {P : Dl} (τ : ι ≃ ι) : Dr ι Λ P ≃ Dr ι Λ P :=
  ((Equiv.equivCongr τ.symm (Equiv.refl _)).prodCongr (Equiv.arrowCongr τ.symm (Equiv.refl _))).prodCongr (Equiv.refl _)
def Try.re {ι Λ : Type} {P Q R : Dl} (τ : ι ≃ ι) (z : Try ι Λ P Q R) : Try ι Λ P Q R := (Dr.re τ z.1, Dr.re τ z.2.1, Dr.re τ z.2.2)
theorem quad_re {ι Λ : Type} {P Q R : Dl} (τ : ι ≃ ι) (z : Try ι Λ P Q R) : Quad (z.re τ) ↔ Quad z := by
  have s : ∀ {P : Dl} (z : Dr ι Λ P) (A : Finset ι), Same z (A.map τ.toEmbedding) ↔ Same (Dr.re τ z) A := fun z A => by
    simp only [Same, forall_mem_map]; rfl
  rw [Quad, Quad, τ.finsetCongr.surjective.exists (p := fun A => #A = 4 ∧ Same z.1 A ∧ Same z.2.1 A ∧ Same z.2.2 A)]
  simp only [Equiv.finsetCongr_apply, card_map, s]; rfl

namespace Mat
variable (m : Mat)
/-- The sizes that the tries need. -/
def sane : Bool := (0 < m.S ∧ m.n = 7) ∧ m.S ≤ 2 ^ 26 ∧ m.P.B * m.P.c ≤ 2 ^ 26 ∧ m.Q.B * m.Q.c ≤ 2 ^ 26 ∧ m.R.B * m.R.c ≤ 2 ^ 26 ∧
  m.S ^ 4 * 2 ^ 17 ≤ m.P.M ^ 3 * (m.Q.M ^ 3 * m.R.M ^ 3) ∧ 0 < m.A
theorem fix_le (E : m.T → Prop) (hE : ∀ τ z, E (Try.re τ z) → E z) : share (fun z => E (m.fix z)) ≤ share E := by
  let Ψ : m.T ≃ m.T := ((Equiv.prodAssoc _ _ _).trans (Equiv.prodAssoc _ _ _)).trans ((Equiv.prodShear (Equiv.refl _) fun e =>
    let τ := (slotE m.hP).trans e.symm
    (Equiv.arrowCongr τ.symm (Equiv.refl _)).prodCongr ((Equiv.refl _).prodCongr ((Dr.re τ).prodCongr (Dr.re τ)))).trans
      ((Equiv.prodAssoc _ _ _).trans (Equiv.prodAssoc _ _ _)).symm)
  rw [← share_equiv Ψ]
  refine share_mono fun z hz => hE ((slotE m.hP).trans z.1.1.1.symm) z ?_
  convert hz using 1
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
  exact Equiv.ext fun x => z.1.1.1.apply_symm_apply _
theorem try_le (hm : m.sane = true) (E : m.T → Prop) (hE : ∀ τ z, E (Try.re τ z) → E z) : share (fun y => E (m.tryOf y)) ≤ 1004 / 1000 * share E := by
  simp only [sane, decide_eq_true_eq] at hm
  obtain ⟨-, h1, h2, h3, h4, -⟩ := hm
  exact ((((dom_parse m.hP h1 h2).prodMap ((dom_parse m.hQ h1 h3).prodMap (dom_parse m.hR h1 h4) (by norm_num)) (by norm_num)).mono
    (C' := 1004 / 1000) (by norm_num)).share_le fun z => E (m.fix z)).trans (mul_le_mul_of_nonneg_left (m.fix_le E hE) (by norm_num))
/-- **The tries.** -/
theorem drawn_le (hm : m.sane = true) (E : m.T → Prop) (hE : ∀ τ z, E (Try.re τ z) → E z) :
    share (fun ω => E (m.drawn ω)) ≤ 1005 / 1000 * share (fun z => ¬ Quad z ∧ E z) + 1 / 2 ^ 168 := by
  have hb := m.try_le hm (fun z => ¬ Quad z ∧ E z) fun τ z h => ⟨mt (quad_re τ z).2 h.1, hE τ z h.2⟩
  have he := m.try_le hm Quad fun τ z => (quad_re τ z).1
  simp only [sane, decide_eq_true_eq] at hm
  obtain ⟨⟨h0, hn⟩, -, -, -, -, h5, -⟩ := hm
  have p1 : 0 < m.P.M := Nat.pos_of_mul_pos_right (m.hP ▸ h0)
  have p2 : 0 < m.Q.M := Nat.pos_of_mul_pos_right (m.hQ ▸ h0)
  have p3 : 0 < m.R.M := Nat.pos_of_mul_pos_right (m.hR ▸ h0)
  have hq : share (Quad : m.T → Prop) ≤ 1 / (24 * 2 ^ 17) := by
    refine (quad_le ⟨slotE m.hP⟩ ⟨slotE m.hQ⟩ ⟨slotE m.hR⟩ p1 p2 p3).trans ?_
    have h6 : (m.S : ℝ) ^ 4 * 2 ^ 17 ≤ m.P.M ^ 3 * (m.Q.M ^ 3 * m.R.M ^ 3) := by exact_mod_cast h5
    have h7 := Nat.choose_le_pow_div (α := ℝ) 4 m.S
    rw [Fintype.card_fin, one_div_mul_one_div, one_div_mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num [Nat.factorial] at h7 h6 ⊢; linarith
  refine (seeds_geo (n := m.n + 1) (fun y => ¬ Quad (m.tryOf y)) (fun y => E (m.tryOf y)) m.pick (fun ω ⟨i, hi⟩ => ?_) hb (e := 1 / 2 ^ 21) ?_).trans ?_
  · have hn : (univ.filter fun i => ¬ Quad (m.tryOf (ω i))).Nonempty := ⟨i, by simpa using hi⟩
    rw [pick, dif_pos hn]
    exact ⟨(mem_filter.1 (min'_mem _ hn)).2, fun j hj h => absurd (min'_le _ j (mem_filter.2 ⟨mem_univ _, h⟩)) (not_le.2 hj)⟩
  · simp only [not_not]; norm_num at hq he ⊢; linarith
  · have := share_nonneg fun z => ¬ Quad z ∧ E z
    simp only [hn, sum_range_succ, sum_range_zero]
    norm_num; linarith
end Mat
end KL.Dist
