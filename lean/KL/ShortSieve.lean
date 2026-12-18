-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ShortSieve.lean: a sieve fails with at most its error. -/
import KL.ShortChain
import KL.ShortRing
set_option linter.unusedSectionVars false
namespace KL.Sieve
open Finset Function Strand
open scoped NNRat
variable {made : List (ℕ × ℕ × Made)} {counts : List ℕ} {p : ℕ} [Big p] (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p) {c : Sieve}
theorem le_most {x : ℚ≥0} : ∀ {l : List ℚ≥0}, x ∈ l → x ≤ l.foldr max 0
  | _ :: _, h => (List.mem_cons.1 h).elim (fun h => h ▸ le_max_left _ _) fun h => (le_most h).trans (le_max_right _ _)
theorem tier_mem {s : Strand} {u} (h : u < s.tiers.length) : s.tier u ∈ s.tiers := by rw [tier, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
theorem bound {σ₀ : Leaves (ZMod p)} {σ : Raw → Leaves (ZMod p)} (hσ : ∀ raw i q, made.lookup i = some q → σ raw i = q.2.val gen (raw q.1))
    (fit : ∀ i q, made.lookup i = some q → q.2.fits (counts.getD q.1 0)) (old : ∀ raw, ∀ i ∈ c.old, σ raw i = σ₀ i) (h : c.fits made) :
    Pr counts (fun raw => ¬ c.Says (σ raw)) ≤ up c.err := by
  replace h := of_decide_eq_true h
  replace old raw s hs := old raw _ (List.mem_map_of_mem (a := s) hs)
  refine (Pr_mono fun raw bad => ⟨(Classical.not_imp.1 bad).1, fun g => bad fun _ s hs => old raw s hs ▸ g s hs⟩).trans
    (Pr_unless (P := ∀ s ∈ c.all, withinF (σ₀ s.y) s.shape (-c.reach s) (c.reach s)) fun no => ?_)
  simp only [withinF, not_forall] at no
  obtain ⟨s, hs, l, hl, big⟩ := no
  have laid o (ho : o ∈ c.all) := of_decide_eq_true (h o ho).1
  obtain ⟨e₀, he₀, rfl⟩ := RulesKit.all_flat (laid s hs).1 hl
  have len o (ho : o ∈ c.all) (r : c.ring) : o.tiers.length = 3 := (of_decide_eq_true ((if_pos r).symm.trans (h o ho).2)).1
  let V (o : Strand) (X : BitPool) : Env → ZMod p := sumOver (o.bound o.tiers.length) fun e => (if c.ring then o.tied c.vs e else 1) * o.prod made (σ₀ o.y) X o.tiers.length e
  have val raw e (he : Ok e) : sumT (σ raw) e c.terms 0 = V s (tossBits raw) e + ((c.all.erase s).map (V · (tossBits raw) e)).sum := by
    rw [← List.sum_cons, ← List.map_cons (f := (V · (tossBits raw) e)), ← ((List.perm_cons_erase hs).map _).sum_eq, sumT, terms, List.map_map]
    refine congrArg _ (List.map_congr_left fun o ho => ?_)
    have v e he := o.val (e := e) gen (hσ raw) he _ fun u hu => ((laid o ho).2.1 u hu).1
    simp only [comp, V, ← old raw o ho]
    split
    · next r =>
      rw [len o ho r] at v ⊢
      exact (by rw [Term.val, coiled, Int.cast_one, one_mul] :  _ = _).trans (sumOver_congr _ he fun e he _ => by simp [v e he, tied])
    · exact (by rw [Term.val, chained, Int.cast_one, one_mul] :  _ = _).trans (sumOver_congr _ he fun e he _ => by rw [v e he, one_mul])
  have free X X' e (he : Ok e) (q : ∀ a, (∀ e, Ok e → (s.tier (s.tiers.length - 1)).tap.at made e ≠ a) → X a = X' a) : ((c.all.erase s).map (V · X e)).sum = ((c.all.erase s).map (V · X' e)).sum :=
    congrArg _ (List.map_congr_left fun o ho => sumOver_congr _ he fun e he _ => congrArg _ (o.prod_congr _ _ fun u hu => q _ fun _ a => (Tap.at_ne ((laid s hs).2.2 o ho _ (tier_mem hu)) he a).symm))
  obtain ⟨rest, hr⟩ : ∃ rest : BitPool → Env → ZMod p, ∀ X e, ((c.all.erase s).map (V · X e)).sum = rest X e := ⟨_, fun _ _ => rfl⟩
  simp only [hr] at free val
  refine le_trans (Pr_mono (E' := fun raw => ∀ e, Ok e → betweenF c.lo c.hi (V s (tossBits raw) e + rest (tossBits raw) e)) fun raw g e he => val raw e he ▸ g e he) (le_trans ?_ (up_mono (le_most (List.mem_map_of_mem hs))))
  have ok := (h s hs).2
  have lay := (laid s hs).2.1
  rw [reach] at big
  simp only [V]
  split_ifs at ok ⊢ with r
  · rw [len s hs r] at lay big free ⊢
    exact ring_catch fit ok lay rest free he₀ big
  · simp only [one_mul]
    exact chain_catch fit ok lay rest (fun X e e' he he' => free _ _ e he fun a q => update_of_ne (q e' he').symm _ _) he₀ big
theorem names_factors (s : Strand) : ∀ t, (s.factors t).flatMap (·.1.names) = [] | 0 => rfl | t + 1 => names_factors s t
theorem names_terms : names c.terms = [] := List.flatMap_eq_nil_iff.2 (List.forall_mem_map.2 fun s _ => by split <;> exact names_factors s _)
end KL.Sieve
