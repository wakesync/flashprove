-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The forms of a coded table fix its planes. -/
import Dyadic.SiteForms
import Direct.Stages
import KL.FarBody
noncomputable section
namespace Readable.Direct.Dy
open KL KL.Spec Readable.Bfloat Bfloat Bf16
theorem decodes [Setting] {E : Entry} (m : E ∈ allEntries) {rules} (h : ∀ r ∈ E.rules, r.map (.map (formOf E.width 0) (formOf
    E.width 0)) ∈ rules) :
    Decodes rules E.width (E.hashed.map (formOf E.width 0)) := by
  unfold Decodes; intro Kept
  have lift x (k : Kept x) : ∃ b : ℕ → ℤ, (∀ p, 0 + p < E.width → x (0 + p) = b p) ∧ E.Laid b := by
    have e p (lt : 0 + p < E.width) : x (0 + p) = (if x p = 1 then 1 else 0 : ℤ) := by
      rw [zero_add] at lt ⊢; obtain c | c := k.1 p lt <;> simp [c]
    have bits : Spec.Bits (fun p => if x p = 1 then 1 else 0) E.width := fun p _ => by dsimp only; split <;> simp
    exact ⟨_, e, bits, fun r i => Never.zero bits (rules_small m r i)
      (Direct.cast_zero.1 ((ruleOf_val (rules_small m r i) (zero_add _).le e).symm.trans (k.2 _ (h r i))))⟩
  have val {x : ℕ → Direct.F} {b : ℕ → ℤ} (e : ∀ p, 0 + p < E.width → x (0 + p) = b p) f (i : f ∈ E.hashed) :
      Form.of (formOf E.width 0 f) E.width x = f.val b := by
    have := (all_fine E m).2.2.1 f i
    rw [← formOf_val (by simpa using this.2) e, Form.at, show (formOf E.width 0 f).const = f.c from rfl, this.1]; simp [Form.of]
  intro x k; obtain ⟨b, e, L⟩ := lift x k
  refine ⟨List.forall_mem_map.2 fun f i => val e f i ▸ (L.hashed f i).imp (by simp [·]) (by simp [·]), fun y k' u p lt => ?_⟩
  obtain ⟨b', e', L'⟩ := lift y k'
  rw [← zero_add p, e p (by omega), e' p (by omega), L.formed.coded L'.formed (fun f i => ?_) p p.zero_le (by omega)]
  have := u _ (List.mem_map_of_mem i); rw [val e f i, val e' f i] at this
  obtain c | c := L.hashed f i <;> obtain d | d := L'.hashed f i <;> simp_all
theorem Bfloat.Site.V.decodes [Setting] {x : Site.V} {t : Ruled.V} (G : x.Good) (h : Site.liesIn.V x t) (c :
    t.toGrid.table.coded ≠ []) :
    Decodes t.toGrid.table.rules t.toGrid.table.width t.toGrid.table.coded := by
  obtain ⟨f, -, r, k, -⟩ := liesIn_iff.1 h; obtain ⟨-, w, e⟩ := k.resolve_left c
  have u := (at_frame (θ := 0) (η := 0) f).2.1; have := G.table.2.2
  simp only [Site.V.ruled, u, show x.first = 0 by omega, ← w] at r e ⊢
  exact e ▸ Dy.decodes G.entry r
open KL.Far
theorem hashed_bit {P : Far.Setting} {b h l p r} (c : Coded P b h l p r) : ∀ f ∈ P.code.hashed, f.val b = 0 ∨ f.val b = 1 := by
  have one {first n j} (s : Lin.State b first n j) : ∀ f ∈ Bf16.spelled first n, f.val b = 0 ∨ f.val b = 1 :=
    List.forall_mem_map.2 fun _ _ => by rw [State.among s]; split <;> simp
  obtain ⟨x, a1, a2, a3, a4, -, f, -⟩ := c
  cases k : P.total <;> simp only [Setting.code, k, if_true, Bool.false_eq_true, if_false, First.code, Total.code,
    List.forall_mem_append] at x a1 a2 a3 a4 ⊢
  · refine ⟨⟨⟨⟨one a2, one a1⟩, one a3⟩, ?_⟩, List.forall_mem_singleton.2 (by rw [a4.weighed]; split <;> simp)⟩
    have z (u : 0 < r) (j : Fin 8) := x.zero ((f k).2.2.2.1 u) j.2 (by omega)
    simp only [Fin.forall_fin_succ] at z
    simp [Bf16.spelled, Bf16.planes, List.range_succ, show Nat.size 27 = 5 from rfl, State.among a4] at z ⊢
    obtain rfl | u := r.eq_zero_or_pos
    · simp [x _ _]
    · simp [z u]; omega
  · exact ⟨⟨⟨one a2, List.forall_mem_map.2 fun _ _ => by rw [a1.weighed]; split_ifs <;> simp⟩, one a3⟩, one a4⟩
theorem decodes_code [Setting] {P : Far.Setting} {rules}
    (h : ∀ r ∈ P.code.rules, r.map (.map (formOf P.code.width 0) (formOf P.code.width 0)) ∈ rules) :
    Decodes rules P.code.width (P.code.hashed.map (formOf P.code.width 0)) := by
  unfold Decodes; intro Kept
  have lift x (k : Kept x) : ∃ b : ℕ → ℤ, (∀ p, 0 + p < P.code.width → x (0 + p) = b p) ∧ ∃ h l p r, Coded P b h l p r := by
    have e p (lt : 0 + p < P.code.width) : x (0 + p) = (if x p = 1 then 1 else 0 : ℤ) := by
      rw [zero_add] at lt ⊢; obtain c | c := k.1 p lt <;> simp [c]
    have bits : Spec.Bits (fun p => if x p = 1 then 1 else 0) P.code.width := fun p _ => by dsimp only; split <;> simp
    exact ⟨_, e, Far.coded bits fun r i => Never.zero bits (code_small _ r i)
      (Direct.cast_zero.1 ((ruleOf_val (code_small _ r i) (zero_add _).le e).symm.trans (k.2 _ (h r i))))⟩
  have fine : ∀ f ∈ P.code.hashed, f.c = 0 ∧ ∀ q ∈ f.ks, 0 + q.1 < P.code.width := by
    unfold Far.Setting.code; split_ifs <;> decide +kernel
  have val {x : ℕ → Direct.F} {b : ℕ → ℤ} (e : ∀ p, 0 + p < P.code.width → x (0 + p) = b p) f (i : f ∈ P.code.hashed) :
      Form.of (formOf P.code.width 0 f) P.code.width x = f.val b := by
    rw [← formOf_val (fine f i).2 e, Form.at, show (formOf P.code.width 0 f).const = f.c from rfl, (fine f i).1]; simp [Form.of]
  intro x k; obtain ⟨b, e, _, _, _, _, L⟩ := lift x k
  refine ⟨List.forall_mem_map.2 fun f i => val e f i ▸ (hashed_bit L f i).imp (by simp [·]) (by simp [·]), fun y k' u p lt => ?_⟩
  obtain ⟨b', e', _, _, _, _, L'⟩ := lift y k'
  rw [← zero_add p, e p (by omega), e' p (by omega), L.same L' (fun f i => ?_) p p.zero_le (by rwa [zero_add])]
  have := u _ (List.mem_map_of_mem i); rw [val e f i, val e' f i] at this
  obtain c | c := hashed_bit L f i <;> obtain d | d := hashed_bit L' f i <;> simp_all
end Readable.Direct.Dy
