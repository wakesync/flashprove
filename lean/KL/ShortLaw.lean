-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ShortLaw.lean: the bits of a toss as one pool, flips in an order, and fixing all bits but some. -/
import KL.Draws
import KL.Algebra
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
variable {counts : List ℕ}
/-- Bits by label and number. -/
abbrev BitPool := ℕ × ℕ → Bool
def tossBits (raw : Raw) : BitPool := fun a => (raw a.1 (a.2 / 256)).testBit (a.2 % 256)
def inToss (counts : List ℕ) (a : ℕ × ℕ) : Prop := a.2 < 256 * counts.getD a.1 0
def flipAt (X : BitPool) (a : ℕ × ℕ) : BitPool := update X a (!X a)
namespace Pooled
theorem inToss_finite : Finite {a // inToss counts a} := by
  refine Finite.of_injective (fun a => ((⟨_, Law.idx_lt (l := a.1.1) (i := a.1.2 / 256) (by have := a.2; unfold inToss at this; omega)⟩, ⟨a.1.2 % 256, by omega⟩) : Fin counts.sum × Fin 256)) fun a b e => ?_
  have h1 := Law.idx_inj (by have := a.2; unfold inToss at this; omega) (by have := b.2; unfold inToss at this; omega) (congrArg (·.1.1) e)
  have h2 : a.1.2 % 256 = b.1.2 % 256 := congrArg (·.2.1) e
  exact Subtype.ext (Prod.ext h1.1 (by omega))
noncomputable instance : Fintype {a // inToss counts a} := @Fintype.ofFinite _ inToss_finite
abbrev PoolBits (counts : List ℕ) := {a // inToss counts a} → Bool
open Classical in
noncomputable def spread (x : PoolBits counts) : BitPool := fun a => if h : inToss counts a then x ⟨a, h⟩ else false
open Classical in
theorem Pr_pool (E : BitPool → Prop) {q : ℚ≥0} (h : (#{x : PoolBits counts | E (spread x)} : ℚ≥0) ≤ q * Fintype.card (PoolBits counts)) :
    Pr counts (fun raw => E (tossBits raw)) ≤ up q := by
  refine (Eq.trans (congrArg (chance _) (funext fun coins => congrArg E (funext fun a => ?_)))
    (law_bits (fun a : {a // inToss counts a} => a.1) Subtype.val_injective (·.2) fun x => E (spread x))).trans_le (up_mono ?_)
  · unfold spread
    split
    · rfl
    · next h => rw [tossBits, rawOf, if_neg (by unfold inToss at h; omega), Nat.zero_testBit]
  · rw [div_le_iff₀ (by positivity)]
    rw [Fintype.card_fun, Fintype.card_bool] at h
    convert h; simp
/-- A map of pools that moves only inToss bits. -/
theorem spread_lift {X : BitPool} {x : PoolBits counts} (h : ∀ a, ¬ inToss counts a → X a = spread x a) : spread (counts := counts) (fun a => X a.1) = X := funext fun a => by
  unfold spread
  split
  · rfl
  · next g => rw [h a g, spread, dif_neg g]
theorem spread_at (x : PoolBits counts) (a) : spread x a.1 = x a := dif_pos a.2
open Classical in
theorem flips_ranked {Ω Λ ρ : Type} [Fintype Ω] [LinearOrder ρ] (r : Λ → ρ) (D : Λ → Ω → Prop) (φ : Λ → Ω → Ω) (s : Finset Λ) (inv : ∀ k ∈ s, Involutive (φ k))
    (once : ∀ k ∈ s, ∀ x, D k x → ¬ D k (φ k x)) (keeps : ∀ k ∈ s, ∀ j ∈ s, j ≠ k → r j ≤ r k → ∀ x, D j x → D j (φ k x)) :
    #{x | ∀ k ∈ s, D k x} * 2 ^ #s ≤ Fintype.card Ω := by
  induction s using Finset.induction_on_max_value r with
  | empty => simp
  | insert k s hk top ih =>
    have mem := mem_insert_self k s
    refine le_trans ?_ (ih (fun j h => inv j (mem_insert_of_mem h)) (fun j h => once j (mem_insert_of_mem h)) fun j h i g => keeps j (mem_insert_of_mem h) i (mem_insert_of_mem g))
    have h1 : #{x ∈ ({x | ∀ k ∈ s, D k x} : Finset Ω) | D k x} ≤ #{x ∈ ({x | ∀ k ∈ s, D k x} : Finset Ω) | ¬ D k x} :=
      card_le_card_of_injOn (φ k) (fun x hx => by
        simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
        exact ⟨fun j hj => keeps k mem j (mem_insert_of_mem hj) (fun e => hk (e ▸ hj)) (top j hj) x (hx.1 j hj), once k mem x hx.2⟩) (inv k mem).injective.injOn
    rw [card_insert_of_notMem hk, pow_succ', ← mul_assoc, ← card_filter_add_card_filter_not (s := ({x | ∀ k ∈ s, D k x} : Finset Ω)) (D k)]
    refine Nat.mul_le_mul_right _ (le_trans (le_of_eq ?_) (Nat.add_le_add_left h1 _))
    rw [mul_two, filter_filter]; simp only [forall_mem_insert, and_comm]
end Pooled
open Pooled
/-- Each event is undone by a bit of its own, which those before it don't feel. -/
theorem Pr_flips {Λ ρ : Type} [LinearOrder ρ] (r : Λ → ρ) (D : Λ → BitPool → Prop) (c : Λ → BitPool → ℕ × ℕ) (s : Finset Λ) (ins : ∀ k ∈ s, ∀ X, inToss counts (c k X))
    (stays : ∀ k ∈ s, ∀ X, c k (flipAt X (c k X)) = c k X) (once : ∀ k ∈ s, ∀ X, D k X → ¬ D k (flipAt X (c k X)))
    (keeps : ∀ k ∈ s, ∀ j ∈ s, j ≠ k → r j ≤ r k → ∀ X, D j X → D j (flipAt X (c k X))) : Pr counts (fun raw => ∀ k ∈ s, D k (tossBits raw)) ≤ up (1 / 2 ^ #s) := by
  classical
  have lift k (hk : k ∈ s) (x : PoolBits counts) := spread_lift (X := flipAt (spread x) (c k (spread x))) (x := x) fun a h => update_of_ne (by rintro rfl; exact h (ins k hk _)) _ _
  refine Pr_pool (fun X => ∀ k ∈ s, D k X) ?_
  have := flips_ranked r (fun k (x : PoolBits counts) => D k (spread x)) (fun k x a => flipAt (spread x) (c k (spread x)) a.1) s
    (fun k hk x => funext fun a => by simp only [lift k hk, stays k hk]; simp [flipAt, spread_at]) (fun k hk x => by rw [lift k hk]; exact once k hk _)
    fun k hk j hj a b x => by rw [lift k hk]; exact keeps k hk j hj a b _
  rw [one_div, mul_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  norm_cast; convert this
open Classical in
/-- It is enough to bound the share of the bits at c, whatever the others are. -/
theorem Pr_fiber {K : Type} [Fintype K] [DecidableEq K] (c : K → ℕ × ℕ) (inj : Injective c) (ins : ∀ k, inToss counts (c k)) (E : BitPool → Prop) {q : ℚ≥0}
    (h : ∀ X, (#{b : K → Bool | E (extend c b X)} : ℚ≥0) ≤ q * Fintype.card (K → Bool)) : Pr counts (fun raw => E (tossBits raw)) ≤ up q := by
  have lift b (x : PoolBits counts) := spread_lift (X := extend c b (spread x)) (x := x) fun a h => extend_apply' _ _ _ fun ⟨k, e⟩ => h (e ▸ ins k)
  let Ψ (z : PoolBits counts × (K → Bool)) : PoolBits counts × (K → Bool) := (fun a => extend c z.2 (spread z.1) a.1, spread z.1 ∘ c)
  have inv : Involutive Ψ := fun z => Prod.ext (funext fun a => by
    simp only [Ψ, lift]
    by_cases g : ∃ k, c k = a.1
    · obtain ⟨k, e⟩ := g
      rw [← e, inj.extend_apply, comp_apply, e, spread_at]
    · rw [extend_apply' _ _ _ g, extend_apply' _ _ _ g, spread_at]) (by simp only [Ψ, lift]; exact extend_comp inj _ _)
  refine Pr_pool E (le_of_mul_le_mul_right (a := (Fintype.card (K → Bool) : ℚ≥0)) ?_ (by exact_mod_cast Fintype.card_pos))
  calc _ = ∑ z : PoolBits counts × (K → Bool), if E (spread z.1) then (1 : ℚ≥0) else 0 := by
        rw [Fintype.sum_prod_type_right]; simp only [sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_comm]
    _ = ∑ z, if E (spread (Ψ z).1) then (1 : ℚ≥0) else 0 := (inv.bijective.sum_comp fun z => if E (spread z.1) then (1 : ℚ≥0) else 0).symm
    _ = ∑ x : PoolBits counts, (#{b : K → Bool | E (extend c b (spread x))} : ℚ≥0) := by rw [Fintype.sum_prod_type]; simp only [Ψ, lift, sum_boole]
    _ ≤ _ := (sum_le_sum fun x _ => h _).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul]; ring)
/-- In every group all lanes of some level are dead. -/
theorem Pr_levels {Γ κ ρ : Type} [Fintype Γ] [LinearOrder ρ] {n : ℕ} (K : ℕ → Finset κ) (r : Γ → ℕ → κ → ρ) (D : Γ → ℕ → κ → BitPool → Prop) (c : Γ → ℕ → κ → BitPool → ℕ × ℕ)
    (own : ∀ g, ∀ t < n, ∀ k ∈ K t, ∀ X, inToss counts (c g t k X) ∧ c g t k (flipAt X (c g t k X)) = c g t k X ∧ (D g t k X → ¬ D g t k (flipAt X (c g t k X))))
    (keeps : ∀ g, ∀ t < n, ∀ k ∈ K t, ∀ g', ∀ t' ≤ t, ∀ k' ∈ K t', (g', k') ≠ (g, k) → (t' = t → r g' t k' ≤ r g t k) → ∀ X, D g' t' k' X → D g' t' k' (flipAt X (c g t k X))) :
    Pr counts (fun raw => ∀ g, ∃ t < n, ∀ k ∈ K t, D g t k (tossBits raw)) ≤ up ((∑ t ∈ range n, 1 / 2 ^ #(K t)) ^ Fintype.card Γ) := by
  classical
  refine (Pr_mono fun raw h => ?_).trans ((Pr_list (univ : Finset (Γ → Fin n)).toList (fun τ raw => ∀ z ∈ univ.sigma fun g => K (τ g), D z.1 (τ z.1) z.2 (tossBits raw))
    (fun τ => ∏ g, 1 / 2 ^ #(K (τ g))) fun τ _ => ?_).trans_eq ?_)
  · choose τ lt h using h
    exact ⟨fun g => ⟨τ g, lt g⟩, by simp, fun z hz => h z.1 z.2 (mem_sigma.1 hz).2⟩
  · have o (z : (_ : Γ) × κ) (hz : z ∈ univ.sigma fun g => K (τ g)) := own z.1 _ (τ z.1).2 z.2 (mem_sigma.1 hz).2
    refine (Pr_flips (fun z => toLex ((τ z.1).1, r z.1 (τ z.1) z.2)) (fun z => D z.1 (τ z.1) z.2) (fun z => c z.1 (τ z.1) z.2) _ (fun z h X => (o z h X).1) (fun z h X => (o z h X).2.1)
      (fun z h X => (o z h X).2.2) fun z h u h' ne le => ?_).trans_eq ?_
    · rw [Prod.Lex.toLex_le_toLex] at le
      refine keeps _ _ (τ z.1).2 _ (mem_sigma.1 h).2 _ _ (by omega) _ (mem_sigma.1 h').2 (fun e => ne ?_) fun e => ?_
      · cases z; cases u; cases e; rfl
      · exact e ▸ (le.resolve_left (by omega)).2
    · rw [card_sigma, prod_div_distrib, prod_const_one, prod_pow_eq_pow_sum]
  · rw [sum_map_toList, sum_range, ← card_univ, ← prod_const, prod_univ_sum, Fintype.piFinset_univ]
end KL
