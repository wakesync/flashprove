-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Seeds are uniform if they give back the places of the tape that they stand for, though these depend on the seeds. -/
import KL.HidesCover
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Function Finset

theorem uniform_of_fibres {Ω A : Type} [Fintype Ω] [Fintype A] [Nonempty Ω] [Nonempty A] (f : Ω → A)
    (le : ∀ a, #{t | f t = a} * Fintype.card A ≤ Fintype.card Ω) : (PMF.uniformOfFintype Ω).map f = PMF.uniformOfFintype A := by
  have all : ∑ a, #{t | f t = a} * Fintype.card A = ∑ _a : A, Fintype.card Ω := by
    rw [← sum_mul, ← card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) fun _ _ => mem_univ _, sum_const, card_univ, card_univ, smul_eq_mul, mul_comm]
  have eq a := (sum_eq_sum_iff_of_le fun a _ => le a).1 all a (mem_univ a)
  ext a
  have pos : #{t | f t = a} ≠ 0 := fun e => by have := eq a; rw [e, zero_mul] at this; exact Fintype.card_ne_zero this.symm
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, eq_comm (a := a)]
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← eq a, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc]
  convert one_mul _ using 2
  convert ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 pos) (ENNReal.natCast_ne_top _)

variable {p : ℕ} [Big p] {n slots size : ℕ}
abbrev SeedPlace (n size : ℕ) := Bool × Fin n × Fin size
def read (t : Tape p n size) (c : SeedPlace n size) : ZMod p := if c.1 then ((t c.2.1 c.2.2).2.toNat : ℕ) else (t c.2.1 c.2.2).1
theorem read_ext {t t' : Tape p n size} (h : ∀ c, read t c = read t' c) : t = t' :=
  funext₂ fun s i => Prod.ext (h (false, s, i)) (word_inj (h (true, s, i)))
def SeedsCounted (seeds : Tape p slots size → Tape p n size) (own : Tape p slots size → SeedPlace n size → SeedPlace slots size) : Prop :=
  (∀ t, Injective (own t) ∧ ∀ c, (own t c).1 = c.1) ∧
  ∀ t t', seeds t = seeds t' → own t = own t' ∧ ((∀ c, c ∉ Set.range (own t) → read t c = read t' c) → t = t')
variable {seeds : Tape p slots size → Tape p n size} {own}
theorem SeedsCounted.uniform (a : SeedsCounted seeds own) : (PMF.uniformOfFintype _).map seeds = PMF.uniformOfFintype _ := by
  refine uniform_of_fibres _ fun s => ?_
  let put (t : Tape p slots size) (u : Tape p n size) : Tape p slots size := fun x i =>
    (extend (own t) (fun c => (u c.2.1 c.2.2).1) (fun _ => (t x i).1) (false, x, i), extend (own t) (fun c => (u c.2.1 c.2.2).2) (fun _ => (t x i).2) (true, x, i))
  have hit t u c : read (put t u) (own t c) = read u c := by
    have e : ∀ b, c.1 = b → (b, (own t c).2.1, (own t c).2.2) = own t c := fun b e => Prod.ext (e.symm.trans ((a.1 t).2 c).symm) rfl
    unfold read; rw [(a.1 t).2]; cases h : c.1 <;> simp only [put, e _ h, (a.1 t).1.extend_apply] <;> rfl
  have off t u c (h : c ∉ Set.range (own t)) : read (put t u) c = read t c := by
    obtain ⟨_ | _, x, i⟩ := c <;> simp only [read, put, extend_apply' _ _ _ h] <;> rfl
  rw [← Fintype.card_subtype, ← Fintype.card_prod]
  refine Fintype.card_le_of_injective (fun x => put x.1.1 x.2) fun ⟨⟨t, ht⟩, u⟩ ⟨⟨t', ht'⟩, u'⟩ e => ?_
  change put t u = put t' u' at e
  obtain ⟨same, back⟩ := a.2 t t' (ht.trans ht'.symm)
  obtain rfl := back fun c h => by rw [← off t u c h, e, off t' u' c (same ▸ h)]
  exact Prod.ext rfl (read_ext fun c => by rw [← hit t u c, e, hit])
/-- A seed that reads one slot alone may be exchanged for it. -/
theorem SeedsCounted.apart (a : SeedsCounted seeds own) {j s} (only : ∀ t t', t s = t' s → seeds t j = seeds t' j) (x) :
    SeedsCounted (fun t => update (seeds (update t s x)) j (t s)) fun t => own (update t s x) := by
  refine ⟨fun t => a.1 _, fun t t' e => ?_⟩
  have : seeds (update t s x) = seeds (update t' s x) := funext fun i => by
    by_cases h : i = j
    · exact h ▸ only _ _ (by rw [update_self, update_self])
    · simpa only [update_of_ne h] using congrFun e i
  refine (a.2 _ _ this).imp_right fun back rest => funext fun r => ?_
  by_cases h : r = s
  · simpa only [update_self, ← h] using congrFun e j
  · have := back fun c hc => by
      by_cases g : c.2.1 = s
      · simp only [read, g, update_self]
      · simpa only [read, update_of_ne g] using rest c hc
    simpa only [update_of_ne h] using congrFun this r
theorem SeedsCounted.both (a : SeedsCounted seeds own) {j s j' s'} (only : ∀ t t', t s = t' s → seeds t j = seeds t' j)
    (only' : ∀ t t', t s' = t' s' → seeds t j' = seeds t' j') (ne : j ≠ j') (ne' : s ≠ s') (x y) : (PMF.uniformOfFintype _).map
    (fun t => update (update (seeds (update (update t s x) s' y)) j (t s)) j' (t s')) = PMF.uniformOfFintype _ := by
  have := ((a.apart only' y).apart (j := j) (s := s) (fun t t' e => by
    simp only [update_of_ne ne]; exact only _ _ (by rwa [update_of_ne ne', update_of_ne ne'])) x).uniform
  simpa only [update_of_ne ne'.symm, update_comm ne.symm] using this
end Readable.Direct
