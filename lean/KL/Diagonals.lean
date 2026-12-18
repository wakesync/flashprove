-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Diagonals.lean: subset sums on five diagonals catch a large entry. -/
import KL.DiagonalsCount
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
namespace Diag
section
variable {F : Type} [Field F] {I J U U' : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype U'] [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq U']
/-- An event that one of the two values of a bit always makes true is as likely as a fair bit, row by row. -/
theorem rows_half (P : (J → Bool) → Prop) [DecidablePred P] (j : J) (h : ∀ b, P (update b j true) ∨ P (update b j false))
    (g : (U' → Bool) → ℕ) (anti : ∀ T T' : U' → Bool, (∀ s, T s → T' s) → g T' ≤ g T) :
    (∑ B : U' → J → Bool, g fun s => P (B s)) * 2 ^ Fintype.card U' ≤ Fintype.card (U' → J → Bool) * ∑ T, g T := by
  let Ψ (x : (U' → J → Bool) × (U' → Bool)) : (U' → J → Bool) × (U' → Bool) :=
    (fun s => update (x.1 s) j (x.2 s == P (update (x.1 s) j true)), fun s => x.1 s j == P (update (x.1 s) j true))
  have inv : Involutive Ψ := fun x => by
    refine Prod.ext (funext fun s => ?_) (funext fun s => ?_) <;> simp only [Ψ, update_idem, update_self]
    · rw [show ∀ a b : Bool, ((a == b) == b) = a by decide, update_eq_self]
    · rw [show ∀ a b : Bool, ((a == b) == b) = a by decide]
  calc _ = ∑ x : (U' → J → Bool) × (U' → Bool), g fun s => P (x.1 s) := by
        rw [Fintype.sum_prod_type, sum_mul]; exact sum_congr rfl fun B _ => by
          show _ = ∑ _T : U' → Bool, g fun s => P (B s)
          simp [mul_comm]
    _ ≤ ∑ x, g (Ψ x).2 := sum_le_sum fun x _ => anti _ _ fun s hs => by
        simp only [Ψ, beq_iff_eq, decide_eq_true_eq] at hs ⊢
        rw [← update_eq_self j (x.1 s), hs]
        by_cases q : P (update (x.1 s) j true)
        · simp [q]
        · simpa [q] using (h _).resolve_left q
    _ = ∑ x : (U' → J → Bool) × (U' → Bool), g x.2 := inv.bijective.sum_comp fun x => g x.2
    _ = _ := by simp only [Fintype.sum_prod_type, sum_const, card_univ, smul_eq_mul]
theorem flip_big {R : ℤ} {v : J → F} {j : J} (big : ¬ smallF (2 * R) (v j)) (b : J → Bool) :
    ¬ smallF R (∑ i, if update b j true i then v i else 0) ∨ ¬ smallF R (∑ i, if update b j false i then v i else 0) := by
  by_contra! q
  have := smallF_sub _ _ _ q.1 q.2
  simp only [← add_sum_erase _ _ (mem_univ j), update_self] at this
  rw [sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)], sum_congr (f := fun i => if update b j false i then _ else _) rfl
    fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]] at this
  exact big (by simpa using this)
def passes (E : U → U' → Prop) (Y : I → J → F) (R : ℤ) (A : U → I → Bool) (B : U' → J → Bool) : Prop :=
  ∀ s s', E s s' → smallF R (∑ i, ∑ j, Y i j * ((if A s i then 1 else 0) * if B s' j then 1 else 0))
open Classical in
theorem graph_count (E : U → U' → Prop) {Y : I → J → F} {R : ℤ} {i₀ j₀} (big : ¬ smallF (4 * R) (Y i₀ j₀)) :
    #{x : (U → I → Bool) × (U' → J → Bool) | passes E Y R x.1 x.2} * (2 ^ Fintype.card U * 2 ^ Fintype.card U') ≤
      Fintype.card ((U → I → Bool) × (U' → J → Bool)) * ∑ T : U' → Bool, ∏ s, if ∃ s', E s s' ∧ T s' then 1 else 2 := by
  let z (b : J → Bool) (i : I) : F := ∑ j, if b j then Y i j else 0
  let g (T : U' → Bool) : ℕ := ∏ s, if ∃ s', E s s' ∧ T s' then 1 else 2
  have h1 := rows_half (fun b => ¬ smallF (2 * R) (z b i₀)) j₀ (flip_big (by rwa [← mul_assoc, show (2 * 2 : ℤ) = 4 from rfl])) g fun T T' h => prod_le_prod' fun s _ => by
      split_ifs with a b b <;> try omega
      exact absurd (b.imp fun s' q => ⟨q.1, h s' q.2⟩) a
  have h2 (B : U' → J → Bool) : #{A : U → I → Bool | passes E Y R A B} * 2 ^ Fintype.card U ≤
      Fintype.card (U → I → Bool) * g fun s => ¬ smallF (2 * R) (z (B s) i₀) := by
    let G (s : U) : Finset (I → Bool) := {a | ∀ s', E s s' → smallF R (∑ i, if a i then z (B s') i else 0)}
    calc _ ≤ #(Fintype.piFinset G) * 2 ^ Fintype.card U := Nat.mul_le_mul_right _ (card_le_card fun A hA => Fintype.mem_piFinset.2 fun s =>
          mem_filter.2 ⟨mem_univ _, fun s' e => by
            convert (mem_filter.1 hA).2 s s' e using 2 with i
            by_cases hb : A s i = true <;> simp [z, hb]⟩)
      _ = ∏ s, #(G s) * 2 := by rw [Fintype.card_piFinset, prod_mul_distrib, prod_const, card_univ]
      _ ≤ ∏ s, Fintype.card (I → Bool) * if ∃ s', E s s' ∧ decide (¬ smallF (2 * R) (z (B s') i₀)) then 1 else 2 := prod_le_prod' fun s _ => by
          split
          · next h =>
            obtain ⟨s', e, h⟩ := h
            have := Blocks.flips_count {()} (fun _ : I → Bool => True) (fun _ a => smallF R (∑ i, if a i then z (B s') i else 0)) (fun _ a => update a i₀ (!a i₀))
              (fun _ _ a => by simp) fun a _ _ _ => ⟨trivial, fun _ _ ne => absurd rfl ne, fun q q' => by
                rw [← update_eq_self i₀ a] at q
                generalize a i₀ = c at q q'
                cases c
                exacts [(flip_big (of_decide_eq_true h) a).elim (· q') (· q), (flip_big (of_decide_eq_true h) a).elim (· q) (· q')]⟩
            rw [mul_one]
            refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun a ha => ?_)) this
            simpa using (mem_filter.1 ha).2 s' e
          · exact Nat.mul_le_mul_right _ (card_le_univ _)
      _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fun (α := U)]
  calc _ = (∑ B : U' → J → Bool, #{A : U → I → Bool | passes E Y R A B} * 2 ^ Fintype.card U) * 2 ^ Fintype.card U' := by
        simp only [← sum_mul, card_filter, Fintype.sum_prod_type_right, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (sum_le_sum fun B _ => h2 B)
    _ ≤ _ := by rw [← mul_sum, mul_assoc, Fintype.card_prod, mul_assoc]; exact Nat.mul_le_mul_left _ h1
open Classical in
theorem graph_share (E : U → U' → Prop) {Y : I → J → F} {R : ℤ} {i₀ j₀} (big : ¬ smallF (4 * R) (Y i₀ j₀)) {N : ℕ}
    (h : ∑ T : U' → Bool, ∏ s, (if ∃ s', E s s' ∧ T s' then 1 else 2) ≤ N) :
    (#{x : U × I ⊕ U' × J → Bool | passes E Y R (fun s i => x (.inl (s, i))) fun s j => x (.inr (s, j))} : ℚ≥0) / 2 ^ Fintype.card (U × I ⊕ U' × J) ≤
      N / (2 ^ Fintype.card U * 2 ^ Fintype.card U') := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast
  refine (Nat.mul_le_mul_right _ (card_le_card_of_injOn (fun x => (fun s i => x (.inl (s, i)), fun s j => x (.inr (s, j)))) (fun x hx => ?_) fun x _ y _ e => ?_)).trans
    ((graph_count E big).trans ((Nat.mul_le_mul_left _ h).trans_eq ?_))
  · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩)
  · funext c
    obtain ⟨s, i⟩ | ⟨s, j⟩ := c
    · exact congrArg (fun f => f.1 s i) e
    · exact congrArg (fun f => f.2 s j) e
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_bool]; ring
end
theorem offs_iff {d : ℕ} : d ∈ offs ↔ ∃ k ≤ 4, diagonal k = d := by
  constructor
  · revert d; decide
  · rintro ⟨k, hk, rfl⟩; revert k; decide
end Diag
variable {p : ℕ} [Big p] {counts : List ℕ} (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p)
theorem diagonals_catch (l l' row col R : ℕ) (apart : l ≠ l') (fit : (Made.lanes (row + 1)).fits (counts.getD l 0))
    (fit' : (Made.lanes (col + 1)).fits (counts.getD l' 0)) (y : List ℕ → ZMod p) :
    Pr counts (fun raw => ¬ diagonalsF y ((Made.lanes (row + 1)).val gen (raw l)) ((Made.lanes (col + 1)).val gen (raw l')) row col R) ≤ up errDiagonals := by
  classical
  simp only [diagonalsF, Classical.not_imp]
  refine Pr_unless fun no => ?_
  obtain ⟨i₀, j₀, big⟩ : ∃ (i : Fin (row + 1)) (j : Fin (col + 1)), ¬ smallF (4 * R) (y [i, j]) := by
    by_contra! h
    refine no fun k hk => ?_
    obtain _ | ⟨hi, _ | ⟨hj, ⟨⟩⟩⟩ := hk
    exact h ⟨_, Nat.lt_succ_of_le hi⟩ ⟨_, Nat.lt_succ_of_le hj⟩
  have ins {c : ℕ} (x : Fin 128) (z : Fin (c + 1)) : In [x.1, z.1] [127, c + 1 - 1] := .cons x.is_le (.cons z.is_le .nil)
  have inj {c : ℕ} {x x' : Fin 128} {z z' : Fin (c + 1)} (e : lane x z = lane x' z') :
      x = x' ∧ z = z' := by simp only [Fin.ext_iff, lane] at e ⊢; omega
  let place : Fin 128 × Fin (row + 1) ⊕ Fin 128 × Fin (col + 1) → ℕ × ℕ
    | .inl (s, i) => (l, lane s i)
    | .inr (s, j) => (l', lane s j)
  let E (s s' : Fin 128) : Prop := ∃ d ∈ Diag.offs, (s + d) % 128 = s'
  refine (Pr_mono fun raw h s s' hE => ?_).trans ((law_bits place ?_ ?_ fun x => Diag.passes E (fun i j => y [i.1, j.1]) R
    (fun s i => x (.inl (s, i))) fun s j => x (.inr (s, j))).trans_le (up_mono ?_))
  · obtain ⟨d, hd, e⟩ := hE
    obtain ⟨k, hk, rfl⟩ := Diag.offs_iff.1 hd
    have := h [k, s] (.cons hk (.cons s.is_le .nil))
    simp only [sum_range, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, e, lanes_val gen (ins _ _)] at this
    exact this
  · rintro (⟨s, i⟩ | ⟨s, i⟩) (⟨s', i'⟩ | ⟨s', i'⟩) e
    · obtain ⟨rfl, rfl⟩ := inj (congrArg Prod.snd e); rfl
    · exact absurd (congrArg Prod.fst e) apart
    · exact absurd (congrArg Prod.fst e) apart.symm
    · obtain ⟨rfl, rfl⟩ := inj (congrArg Prod.snd e); rfl
  · rintro (⟨s, i⟩ | ⟨s, i⟩)
    · have := of_decide_eq_true fit; simp only [place, lane]; omega
    · have := of_decide_eq_true fit'; simp only [place, lane]; omega
  · have := Diag.graph_share E (Y := fun (i : Fin (row + 1)) (j : Fin (col + 1)) => y [i.1, j.1]) big (N := 2 ^ 141) (le_trans (sum_le_sum fun T _ => prod_le_prod' fun s _ => by
      split_ifs with a b b <;> try omega
      obtain ⟨d, hd, h⟩ := b
      exact absurd ⟨_, ⟨d, hd, rfl⟩, h⟩ a) (Diag.sum_weight _))
    refine le_trans (by convert this) ?_
    rw [Fintype.card_fin, errDiagonals]; norm_num
end KL
