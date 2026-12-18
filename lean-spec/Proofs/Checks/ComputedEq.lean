-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.TermsEq
open Statements Polynomial
noncomputable section
namespace Check
open KL (Ef Gf)

theorem card_adjoin {R : Type} [CommRing R] {f : R[X]} (m : f.Monic) : Nat.card (AdjoinRoot f) = Nat.card R ^ f.natDegree := by
  rw [Nat.card_congr (AdjoinRoot.powerBasis' m).basis.equivFun.toEquiv, Nat.card_fun]; simp
theorem inj_of {A B : Type} (ψ : A → B) (s : Function.Surjective ψ) (n : ℕ) (a : Nat.card A = n) (b : Nat.card B = n) (z : n ≠ 0) : Function.Injective ψ := by
  have : Finite A := Nat.finite_of_card_ne_zero (a ▸ z)
  exact (s.bijective_of_nat_card_le (by rw [a, b])).1
/-- Words are those of the image under an injection. -/
theorem least_eq {A B : Type} (ψ : A → B) (inj : Function.Injective ψ) (el : ℕ → A) (mk : ℕ → B) (num : B → ℕ) (h : ∀ n, ψ (el n) = mk n)
    (back : ∀ b, mk (num b) = b) (le : ∀ n, num (mk n) ≤ n) (a : A) : sInf {n | el n = a} = num (ψ a) := by
  refine IsLeast.csInf_eq ⟨inj (by rw [h, back]), fun n k => ?_⟩
  rw [← show el n = a from k, h]; exact le n

def ψB : WordField →+* Ef := AdjoinRoot.lift (ZMod.castHom (dvd_refl 2) Ef) KL.Bin.x (by
  simp only [eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one]; decide +kernel)
theorem ψB_root : ψB (AdjoinRoot.root _) = KL.Bin.x := AdjoinRoot.lift_root _
theorem ψB_word (n) : ψB (wordElement n) = KL.Bin.word n := by
  simp only [wordElement, map_sum, KL.Bin.word_bits, apply_ite ψB, map_pow, ψB_root, map_zero, ite_mul, one_mul, zero_mul]
def ψE : BinaryField →+* Ef := AdjoinRoot.lift ψB KL.Bin.y (by
  simp only [eval₂_add, eval₂_X_pow, eval₂_X, eval₂_C, ψB_word]; decide +kernel)
theorem ψE_root : ψE (AdjoinRoot.root _) = KL.Bin.y := AdjoinRoot.lift_root _
theorem ψE_of (a) : ψE (AdjoinRoot.of _ a) = ψB a := AdjoinRoot.lift_of _
def mkE (n : ℕ) : Ef := ⟨.ofNat n, .ofNat (n / 2 ^ 64)⟩
theorem two_words (a b : ℕ) : KL.Bin.word a + KL.Bin.y * KL.Bin.word b = ⟨.ofNat a, .ofNat b⟩ := by
  simp [KL.Bin.word, KL.Bin.y, Ef.Y, Ef.ofB, Ef.mul_def, Ef.add_def]
theorem ψE_el (n) : ψE (binaryElement n) = mkE n := by
  simp only [binaryElement, map_add, map_mul, ψE_of, ψE_root, ψB_word, two_words, mkE]
theorem to_of (n) : (HashCore.Bf.ofNat n).toNat = n % 2 ^ 64 := by simp [HashCore.Bf.ofNat, HashCore.Bf.toNat]
theorem bf_lt (a : HashCore.Bf) : a.toNat < 2 ^ 64 := a.v.toNat_lt
theorem bf_ext {a b : HashCore.Bf} (h : a.toNat = b.toNat) : a = b := by cases a; cases b; exact congrArg _ (UInt64.toNat_inj.1 h)
def numE (a : Ef) : ℕ := a.c0.toNat + 2 ^ 64 * a.c1.toNat
theorem backE (a) : mkE (numE a) = a := by
  have := bf_lt a.c0; have := bf_lt a.c1
  ext1 <;> apply bf_ext <;> simp only [mkE, numE, to_of] <;> omega
theorem ψE_inj : Function.Injective ψE := by
  have : Nontrivial WordField := ψB.domain_nontrivial
  refine inj_of _ (fun a => ⟨binaryElement (numE a), by rw [ψE_el, backE]⟩) (2 ^ 128) ?_ (by rw [Nat.card_eq_fintype_card, Ef.card_eq]; rfl) (by positivity)
  have a : Nat.card WordField = 2 ^ 64 := by
    rw [card_adjoin (by monicity!), Nat.card_zmod]; refine congrArg (HPow.hPow (2 : ℕ)) ?_; compute_degree!
  have b : ∀ (R : Type) [CommRing R] [Nontrivial R] (c : R), Nat.card (AdjoinRoot (X ^ 2 + X + C c : R[X])) = Nat.card R ^ 2 := fun R _ _ c => by
    rw [card_adjoin (by monicity!)]; congr 1; compute_degree!
  rw [b, a]; rfl

def ψG : ThirdField →+* Gf := AdjoinRoot.lift (ZMod.castHom (dvd_refl 2) Gf) Gf.T (by
  simp only [eval₂_add, eval₂_X_pow, eval₂_one]; rw [add_assoc, ← Gf.T_root]; exact CharTwo.add_self_eq_zero _)
theorem ψG_root : ψG (AdjoinRoot.root _) = Gf.T := AdjoinRoot.lift_root _
theorem ψG_el (n) : ψG (thirdElement n) = Gf.ofNat n := by
  simp only [thirdElement, map_sum, Gf.ofNat_bits, apply_ite ψG, map_pow, ψG_root, map_zero]
theorem ψG_inj : Function.Injective ψG := by
  refine inj_of _ (fun a => ⟨thirdElement a.toNat, by rw [ψG_el, Gf.ofNat_toNat]⟩) (2 ^ 127) ?_ (by rw [Nat.card_eq_fintype_card, Gf.card_eq]) (by positivity)
  rw [card_adjoin (by monicity!), Nat.card_zmod]; refine congrArg (HPow.hPow (2 : ℕ)) ?_; compute_degree!

theorem basis_eq (j ζ) : ψE (novelBasis j ζ) = KL.Bin.basis j (ψE ζ) := by
  have e : ∀ k, ψE ((fun t => t ^ 2 + t)^[k] ζ) = KL.Bin.level (ψE ζ) k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', map_add, map_pow, ih]; rfl
  simp only [novelBasis, KL.Bin.basis, map_prod, apply_ite ψE, e, map_one]
theorem point_eq (i) : ψE (binaryPoint i) = KL.Bin.point i := by
  unfold binaryPoint KL.Bin.point
  rw [map_sum]
  refine Finset.sum_congr rfl fun k m => ?_
  rw [apply_ite ψE, ψE_of, ψB_word, map_zero]
  refine if_congr .rfl ?_ rfl
  have m := Finset.mem_range.1 m
  interval_cases k <;> decide +kernel
variable [KL.Big modulus]
theorem ext_eq (a : List ℕ → Scalar) (l) : ψE (binaryElement (pairAt a l)) = KL.Bin.ext a l := by
  rw [ψE_el]
  simp only [KL.Bin.ext, KL.extTop, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul, pow_one, two_words, mkE, pairAt]
  ext1 <;> apply bf_ext <;> simp only [to_of] <;> omega
theorem view_eq (σ : Arrays Scalar) (i l) : ψE (binaryView σ i l) = KL.Bin.view σ i l := by
  unfold binaryView KL.Bin.view
  have h := Nat.mod_lt i (show 0 < 8 by decide)
  generalize i % 8 = k at h
  interval_cases k <;> simp only [map_intCast, map_sum, map_mul, map_pow, ψE_of, ψE_root, ψB_root, ψB_word, ext_eq, basis_eq, point_eq]
theorem viewG_eq (σ : Arrays Scalar) (i l) : ψG (thirdView σ i l) = KL.viewG σ i l := by
  have p : ψG (thirdElement (pairAt (σ (i / 8)) l)) = KL.pairOf (σ (i / 8)) l := by
    rw [ψG_el]; apply Gf.ext_toNat; simp only [KL.pairOf, Gf.ofWords, Gf.toNat_ofNat, pairAt]; omega
  unfold thirdView KL.viewG
  have h := Nat.mod_lt i (show 0 < 8 by decide)
  generalize i % 8 = k at h
  interval_cases k <;> simp only [map_intCast, map_zero, map_one, apply_ite ψG, ψG_root, p]
theorem ints_eq {F : Type} [CommRing F] (σ : Arrays Scalar) (η : F) : integerView σ η = KL.ints σ η := by
  funext i l
  unfold integerView KL.ints
  have h := Nat.mod_lt i (show 0 < 8 by decide)
  generalize i % 8 = k at h
  interval_cases k <;> first | rfl | simp only [KL.limbed, mul_comm]
theorem in_eq {F G : Type} [CommRing F] [CommRing G] (ψ : F →+* G) {τ : Arrays F} {τ' : Arrays G} (h : ∀ i l, ψ (τ i l) = τ' i l) (vs : List KL.Var) (ts l) :
    ψ (definedIn τ vs ts l) = KL.bodyVal τ' (KL.coinsAt τ') vs [] ts l := by
  simp only [definedIn, defined_eq, h]; rfl
theorem wordsG (vs : List KL.Var) (a : List ℕ → ThirdField) (b) (h : ∀ l, ψG (a l) = b l) : wordsOf thirdElement vs a = KL.storeG (KL.tops vs ++ [1]) b := by
  unfold wordsOf KL.storeG; rw [tops_eq]
  refine within_clip fun l _ => ?_
  rw [least_eq ψG ψG_inj _ Gf.ofNat Gf.toNat ψG_el Gf.ofNat_toNat (fun n => by rw [Gf.toNat_ofNat]; exact Nat.mod_le ..), h]
theorem last_le {l s : List ℕ} {n} (h : List.Forall₂ (· ≤ ·) l (s ++ [n])) : l.getLastD 0 ≤ n := by
  have r := List.rel_reverse h
  rw [List.reverse_append] at r
  obtain ⟨a, u, le, _, e⟩ := List.forall₂_cons_right_iff.1 r
  rw [← List.reverse_reverse l, e]; simpa using le
theorem discrete_eq (a : ThirdField) : ((sInf {n | AdjoinRoot.root _ ^ n = a} : ℕ) : ZMod KL.ell) = (ψG a).log := by
  have e (n : ℕ) : AdjoinRoot.root _ ^ n = a ↔ Gf.exp n = ψG a := by rw [← ψG_inj.eq_iff, map_pow, ψG_root, Gf.exp_nat]
  by_cases z : ψG a = 0
  · rw [z, Gf.log_zero, Set.eq_empty_of_forall_notMem (s := {n | _}) fun n h => Gf.exp_ne _ (((e n).1 h).trans z), Nat.sInf_empty, Nat.cast_zero]
  · have := (e _).1 (Nat.sInf_mem (s := {n | AdjoinRoot.root _ ^ n = a}) ⟨(ψG a).log.val, (e _).2 (by rw [Gf.exp_nat]; exact Gf.exp_log z)⟩)
    exact Gf.exp_inj (this.trans (Gf.exp_log z).symm)
theorem viewL_eq (σ : Arrays Scalar) (i l) : exponentView σ i l = KL.viewL σ i l := by
  have p := viewG_eq σ (8 * (i / 8) + 2) l
  simp only [thirdView, KL.viewG, show (8 * (i / 8) + 2) % 8 = 2 by omega, show (8 * (i / 8) + 2) / 8 = i / 8 by omega] at p
  unfold exponentView KL.viewL
  dsimp only; rw [← p, ← discrete_eq]
  have h := Nat.mod_lt i (show 0 < 8 by decide)
  generalize i % 8 = k at h
  interval_cases k <;> rfl
theorem computed_all (σ : Arrays Scalar) (g : KL.Ghost) (plain : g matches .sum .. | .sumG .. | .exp .. | .residue .. | .digits .. | .bits .. | .inverse ..) : computedArray σ g = g.val σ := by
  cases g <;> first | exact absurd plain Bool.false_ne_true | skip
  case sum vs ts =>
    show wordsOf binaryElement vs (definedIn (binaryView σ) vs ts) = KL.Bin.store (KL.tops vs ++ [1]) _
    unfold wordsOf KL.Bin.store; rw [tops_eq]
    refine within_clip fun l h => congrArg Nat.cast ?_
    rw [least_eq ψE ψE_inj _ mkE numE ψE_el backE (fun n => by simp only [numE, mkE, to_of]; omega), in_eq ψE (view_eq σ)]
    have k := last_le h
    generalize l.getLastD 0 = j at k
    generalize KL.bodyVal (KL.Bin.view σ) _ _ _ _ _ = a
    have := bf_lt a.c0; have := bf_lt a.c1
    interval_cases j <;> simp [numE, Ef.co] <;> omega
  case sumG vs ts => exact wordsG vs _ _ (in_eq ψG (viewG_eq σ) vs ts)
  case exp vs ts =>
    refine wordsG vs (fun l => AdjoinRoot.root _ ^ (definedIn (exponentView σ) vs ts l).val) (fun l => .exp (KL.bodyVal (KL.viewL σ) (KL.coinsAt (KL.viewL σ)) vs [] ts l)) fun l => ?_
    rw [map_pow, ψG_root]
    refine congrArg (fun t : ZMod KL.ell => Gf.T ^ t.val) ?_
    exact in_eq (RingHom.id (ZMod KL.ell)) (viewL_eq σ) vs ts l
  case residue q vs ts =>
    have idle : computedArray σ (.residue q vs ts) = within (vs.map (·.top)) (computedArray σ (.residue q vs ts)) := funext fun l => by
      simp only [computedArray, definedIn, definedArray, within]; split <;> simp
    refine idle.trans (?_ : within (vs.map (·.top)) _ = KL.clip (KL.tops vs) _)
    rw [tops_eq]
    refine within_clip fun l _ => congrArg (fun t : ZMod (KL.oddPart (σ q [0])) => (t.val : Scalar)) ?_
    exact in_eq (RingHom.id _) (fun i l => congrFun₂ (ints_eq σ _) i l) vs ts l
  case digits vs ts shift width count signed =>
    show within (vs.map (·.top) ++ [count - 1]) _ = KL.clip (KL.tops vs ++ [count - 1]) _
    rw [tops_eq]
    refine within_clip fun l _ => congrArg (fun t : ℚ => ((KL.digitOf ⌊t * 2 ^ shift⌋ width count signed (l.getLastD 0) : ℤ) : Scalar)) ?_
    exact in_eq (RingHom.id _) (fun i l => congrFun₂ (ints_eq σ _) i l) vs ts l.dropLast
  case bits a shape => exact within_clip fun _ _ => rfl
  case inverse q x flag =>
    have e : KL.residues σ (KL.oddPart (σ q [0])) (8 * x) [] = ((σ x []).valMinAbs : ℤ) := by simp [KL.residues, KL.ints]
    refine within_clip fun _ _ => ?_
    simp only [e]; rfl
theorem computed_eq (σ : Arrays Scalar) (g : KL.Ghost) (plain : g.plain) : computedArray σ g = g.val σ :=
  computed_all σ g (by cases g <;> first | rfl | exact plain)
end Check
