-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Zero.lean. -/
import KL.Law
import KL.Algebra
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat

section
variable {F : Type} [CommRing F] {ι : Type} {d d' : ℕ} {f g : (ι → F) → F}
def Deg (d : ℕ) (f : (ι → F) → F) : Prop := ∃ p : MvPolynomial ι F, p.totalDegree ≤ d ∧ ∀ c, f c = MvPolynomial.eval c p
theorem Deg.const (x : F) : Deg d fun _ : ι → F => x := ⟨.C x, by simp, by simp⟩
theorem Deg.var (i : ι) : Deg 1 fun c : ι → F => c i := ⟨.X i, (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp), by simp⟩
theorem Deg.mono (h : Deg d f) (hd : d ≤ d') : Deg d' f := let ⟨p, h1, h2⟩ := h; ⟨p, h1.trans hd, h2⟩
theorem Deg.add (h : Deg d f) (h' : Deg d g) : Deg d fun c => f c + g c :=
  let ⟨p, h1, h2⟩ := h; let ⟨q, h3, h4⟩ := h'
  ⟨p + q, (MvPolynomial.totalDegree_add p q).trans (max_le h1 h3), by simp [h2, h4]⟩
theorem Deg.mul (h : Deg d f) (h' : Deg d' g) : Deg (d + d') fun c => f c * g c :=
  let ⟨p, h1, h2⟩ := h; let ⟨q, h3, h4⟩ := h'
  ⟨p * q, (MvPolynomial.totalDegree_mul p q).trans (add_le_add h1 h3), by simp [h2, h4]⟩
theorem Deg.pow (h : Deg d f) : ∀ i, Deg (i * d) fun c => f c ^ i
  | 0 => by simpa using Deg.const 1
  | i + 1 => by simpa [pow_succ, add_mul] using (h.pow i).mul h
theorem Deg.sum {f : ℕ → (ι → F) → F} (h : ∀ i, Deg d (f i)) : ∀ m, Deg d fun c => ∑ i ∈ range m, f i c
  | 0 => by simpa using Deg.const 0
  | m + 1 => by simpa [sum_range_succ] using (Deg.sum h m).add (h m)
theorem Deg.sumOver {f : (ι → F) → Env → F} (h : ∀ e, Deg d fun c => f c e) : ∀ bs e, Deg d fun c => sumOver bs (f c) e
  | [], e => h e
  | _ :: bs, _ => Deg.sum (fun _ => Deg.sumOver h bs _) _

variable {a : ℕ} {R : (ι → F) → Coins F} {σ : Leaves F} {e : Env}
theorem Head.deg_val (hR : ∀ k i, Deg (if k.1 = a then 1 else 0) fun c => R c k i) (f : Head) (xs) : Deg (f.deg a) fun c => f.val σ (R c) xs := by
  cases f with
  | vec k => exact hR k _
  | pow k i => exact ((hR k 0).pow i).mono (by simp [deg])
  | bit k b =>
    simp only [val, deg]
    by_cases h : xs.getD 0 0 / 2 ^ b % 2 = 1 <;> simp only [h, if_true, if_false]
    · exact hR k 0
    · simpa [sub_eq_add_neg] using (Deg.const 1).add (((Deg.const (d := 0) (-1)).mul (hR k 0)))
  | _ => exact .const _

theorem deg_cube {ts : List Term} (hd : ∀ t ∈ ts, t.deg a ≤ d) : ∀ (ks : List Name) (R : (ι → F) → Coins F),
    (∀ k i, Deg (if k.1 = a then 1 else 0) fun c => R c k i) → Deg d fun c => cube ks (sumT σ e ts) (R c)
  | [], R, hR => by
    induction ts with
    | nil => exact .const _
    | cons t ts ih =>
      simp only [cube, sumT_cons]
      refine Deg.add (Deg.mono ((Deg.const (d := 0) _).mul (Deg.sumOver (fun e => ?_) _ _)) (by simpa using hd t (by simp)))
        (ih fun t ht => hd t (by simp [ht]))
      unfold Term.deg
      induction t.fs with
      | nil => exact .const _
      | cons f fs ih => simpa using (f.1.deg_val hR _).mul ih
  | j :: ks, R, hR => by
    have key (x : F) := deg_cube hd ks (fun c => update (R c) j fun _ => x) fun k i => by
      by_cases h : k = j
      · simpa [h] using Deg.const x
      · simpa [h] using hR k i
    exact (key 0).add (key 1)
theorem Claim.le_deg (c : Claim) (a : ℕ) : ∀ t ∈ c.terms, t.deg a ≤ c.deg a := fun _ ht => le_foldr_max (List.mem_map_of_mem ht)

/-- A covered claim reads this round's coins inside the counts alone. -/
theorem covered_congr {c : Claim} {now} (room : ℕ → ℕ) (hc : ∀ t ∈ c.terms, ∀ f ∈ t.fs, ∀ k ∈ f.1.names, k.1 = now →
    (if f.1 = .vec k then (f.2.getD 0 (num 0)).most else 0) < room k.2) (he : Ok e) {r r' : Coins F}
    (h : ∀ k i, (k.1 = now → i < room k.2) → r k i = r' k i) : cube c.pending (sumT σ e c.terms) r = cube c.pending (sumT σ e c.terms) r' := by
  refine cube_rel (fun r r' => ∀ k i, (k.1 = now → i < room k.2) → r k i = r' k i) (fun a b k w h j i hi => ?_) (fun r r' h => ?_) _ _ _ h
  · by_cases hj : j = k
    · simp [hj]
    · simpa [hj] using h j i hi
  refine congrArg List.sum (List.map_congr_left fun t ht => congrArg _ (sumOver_congr _ he fun e he _ => ?_))
  refine congrArg List.prod (List.map_congr_left fun ⟨f, as⟩ hf => ?_)
  have := hc t ht _ hf
  cases f with
  | vec k =>
    refine h k _ fun hk => lt_of_le_of_lt ?_ (this k (by simp [Head.names]) hk)
    cases as with
    | nil => simp
    | cons x _ => simpa using x.val_le he
  | pow k i => simp only [Head.val, h k 0 fun hk => by simpa using this k (by simp [Head.names]) hk]
  | bit k i => simp only [Head.val, h k 0 fun hk => by simpa using this k (by simp [Head.names]) hk]
  | _ => rfl
end

variable {p : ℕ} [Big p] {counts : List ℕ} {σ : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {now : ℕ}
open Classical in
theorem Deg.zeros {n d : ℕ} {f : (Fin n → ZMod p) → ZMod p} (hf : Deg d f) {x0} (h0 : f x0 ≠ 0) : (#{x | f x = 0} / p ^ n : ℚ≥0) ≤ d / p := by
  obtain ⟨q, hq, hv⟩ := hf
  have := MvPolynomial.schwartz_zippel_totalDegree (p := q) (by rintro rfl; exact h0 (by simp [hv])) univ
  simp only [Fintype.piFinset_univ, card_univ, ZMod.card, ← hv] at this
  refine le_trans ?_ (this.trans (by gcongr))
  convert le_rfl
open Classical in
/-- Schwartz-Zippel for coins. -/
theorem law_deg {n d : ℕ} (place : Fin n → ℕ × ℕ) (inj : Injective place) (inside : ∀ i, (place i).2 < counts.getD (place i).1 0)
    (few : counts.sum ≤ 2 ^ 60) {f : (Fin n → ZMod p) → ZMod p} (hf : Deg d f) {x0} (h0 : f x0 ≠ 0) :
    Pr counts (fun raw => f (fun i => coinsOf p raw (place i).1 (place i).2) = 0) ≤ up (slack * d / p) := by
  refine (law_field place inj inside few fun x => f x = 0).trans (up_mono ?_)
  rw [mul_div_assoc, mul_div_assoc, Fintype.card_fin]
  exact mul_le_mul_right (by convert hf.zeros h0) _

/-- A false claim is a polynomial, not 0, in the coins that it names. -/
theorem claim_poly {c : Claim} (h : ¬ c.Holds σ ρ now) (hc : c.covered now counts) : ∃ (n : ℕ) (place : Fin n → ℕ × ℕ) (f : (Fin n → ZMod p) → ZMod p) (x0 : _),
    Injective place ∧ (∀ i, (place i).2 < counts.getD (place i).1 0 ∧ (now, (place i).1) ∈ names c.terms) ∧ Deg (c.deg now) f ∧ f x0 ≠ 0 ∧
    ∀ raw, c.Holds σ (drawAt ρ now (coinsOf p raw)) (now + 1) → f (fun i => coinsOf p raw (place i).1 (place i).2) = 0 := by
  simp only [Claim.Holds, not_forall] at h
  obtain ⟨e, he, r, hr, hne⟩ := h
  let S : Finset (ℕ × ℕ) := {q ∈ range counts.length ×ˢ range counts.sum | q.2 < counts.getD q.1 0 ∧ (now, q.1) ∈ names c.terms}
  have mem (l i) (h : i < if (now, l) ∈ names c.terms then counts.getD l 0 else 0) : (l, i) ∈ S := by
    split at h; swap; · cases h
    have hl : l < counts.length := not_le.1 fun g => by rw [List.getD_eq_default _ _ g] at h; omega
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 hl, mem_range.2 ((Nat.le_add_left _ _).trans_lt (Law.idx_lt h))⟩, h, ‹_›⟩
  let R (x : Fin #S → ZMod p) : Coins (ZMod p) := fun k i => if h : k.1 = now ∧ (k.2, i) ∈ S then x (S.equivFin ⟨_, h.2⟩) else r k i
  have hd := deg_cube (σ := σ) (e := e) (c.le_deg now) c.pending R fun k i => by
    by_cases h : k.1 = now ∧ (k.2, i) ∈ S
    · simp only [R, dif_pos h, if_pos h.1]; exact .var _
    · simp only [R, dif_neg h]; exact .const _
  refine ⟨_, fun i => (S.equivFin.symm i).1, _, fun i => r (now, (S.equivFin.symm i).1.1) (S.equivFin.symm i).1.2, Subtype.val_injective.comp S.equivFin.symm.injective,
    fun i => (mem_filter.1 (S.equivFin.symm i).2).2, hd, fun H => hne (Eq.trans (congrArg _ (funext fun k => funext fun i => ?_)) H), fun raw H => ?_⟩
  · simp only [R]
    split_ifs with h
    · simp [← h.1]
    · rfl
  · refine (covered_congr (now := now) (fun l => if (now, l) ∈ names c.terms then counts.getD l 0 else 0) (fun t a f b k d g => ?_) he fun k i hi => ?_).trans
      (H e he (drawAt r now (coinsOf p raw)) fun k hk => ?_)
    · rw [if_pos (c := _ ∈ _) (g ▸ mem_names.2 ⟨t, a, f, b, d⟩)]; exact hc t a f b k d g
    · by_cases hk : k.1 = now
      · simp [R, drawAt, hk, mem _ _ (hi hk)]
      · simp [R, drawAt, hk]
    · by_cases hk' : k.1 = now
      · simp [drawAt, hk']
      · simp only [drawAt, hk', if_false]; exact hr k (by omega)
/-- The one lemma on coins: a false claim stays false. -/
theorem draw_claim {c : Claim} (h : ¬ c.Holds σ ρ now) (hc : c.covered now counts) (few : counts.sum ≤ 2 ^ 60) :
    Pr counts (fun raw => c.Holds σ (drawAt ρ now (coinsOf p raw)) (now + 1)) ≤ up (slack * c.deg now / p) :=
  let ⟨_, _, _, _, inj, inside, hd, ne, zero⟩ := claim_poly h hc; (Pr_mono zero).trans (law_deg _ inj (inside · |>.1) few hd ne)
open Classical in
/-- Two false claims on different coins. -/
theorem draw_both {a b : Claim} (h : ¬ a.Holds σ ρ now) (h' : ¬ b.Holds σ ρ now) (hc : a.covered now counts) (hc' : b.covered now counts) (few : counts.sum ≤ 2 ^ 60)
    (apart : ∀ k ∈ names a.terms, k.1 = now → k ∉ names b.terms) :
    Pr counts (fun raw => a.Holds σ (drawAt ρ now (coinsOf p raw)) (now + 1) ∧ b.Holds σ (drawAt ρ now (coinsOf p raw)) (now + 1)) ≤ up (slack * (a.deg now / p * (b.deg now / p))) := by
  obtain ⟨n, u, f, _, inj, inside, hd, ne, zero⟩ := claim_poly h hc
  obtain ⟨m, v, g, _, inj', inside', hd', ne', zero'⟩ := claim_poly h' hc'
  refine (Pr_mono fun raw H => ⟨zero raw H.1, zero' raw H.2⟩).trans ((law_field (p := p) (Sum.elim u v) (inj.sumElim inj' fun i j e => apart _ (inside i).2 rfl (e ▸ (inside' j).2))
    (Sum.forall.2 ⟨(inside · |>.1), (inside' · |>.1)⟩) few fun x => f (x ∘ .inl) = 0 ∧ g (x ∘ .inr) = 0).trans (up_mono ?_))
  rw [mul_div_assoc]
  refine mul_le_mul_right (le_trans (le_of_eq ?_) (mul_le_mul' (hd.zeros ne) (hd'.zeros ne'))) _
  rw [div_mul_div_comm, ← pow_add, ← Nat.cast_mul, ← card_product, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  congr 2
  exact card_equiv (Equiv.sumArrowEquivProdArrow ..) fun x => by simp [Equiv.sumArrowEquivProdArrow]
/-- A round's polynomial has coefficients. -/
theorem round_poly {F : Type} [CommRing F] (σ : Leaves F) (ρ : Coins F) (e : Env) (k : Name) (rest : List Name) (ts : List Term) (D : ℕ) (hD : Claim.deg k.1 ⟨rest, ts⟩ ≤ D) :
    ∃ a : ℕ → F, ∀ x, cube rest (sumT σ e ts) (update ρ k fun _ => x) = ∑ i ∈ range (D + 1), a i * x ^ i := by
  obtain ⟨q, hq, hv⟩ := deg_cube (ι := Fin 1) (σ := σ) (e := e) (a := k.1) (d := D) (ts := ts)
    (fun t ht => (Claim.le_deg ⟨rest, ts⟩ _ t ht).trans hD) rest (fun c => update ρ k fun _ => c 0) fun j i => by
      by_cases hj : j = k
      · simpa [hj] using Deg.var 0
      · simpa [hj] using Deg.const _
  refine ⟨(MvPolynomial.aeval (fun _ => Polynomial.X) q : Polynomial F).coeff, fun x => (hv fun _ => x).trans ?_⟩
  rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (by
    simpa using MvPolynomial.aeval_natDegree_le q hq (fun _ => Polynomial.X) fun _ => Polynomial.natDegree_X_le))]
  clear hq hv
  induction q using MvPolynomial.induction_on <;> simp_all
end KL
