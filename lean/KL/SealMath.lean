-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SealMath.lean: the sample of a seal parts any word's list from a given word, and rounds that query a word enforce what the rounds that hold it do. -/
import KL.Codes
import KL.PathsRun
import FaceProof.IopSound
set_option linter.constructorNameAsVariable false
namespace KL
open Finset FlashProve FlashProve.Compiler CodesKit
open scoped ENNReal
variable {p : ℕ} [Big p] {pt : ℕ → ZMod p} {C : Code}
theorem sample_among {P : (List ℕ → ZMod p) → Prop} (S : Finset (ZMod p × ZMod p)) {rows : ℕ} (size : #S ≤ rows * (C.list * C.len) ^ 2) (mem : ∀ z, ¬ P z → (z [0], z [1]) ∈ S) :
    chance (List.range 1) (fun point => ¬ P (samplePoints p point.flatten)) ≤ up (errSample rows C) := by
  classical
  let z (x : ℕ) : List ℕ → ZMod p := clip [1] fun l => (x / 256 ^ (16 * l.headD 0) % 256 ^ 16 : ℕ)
  have hz (point : Bytes) : samplePoints p point = z (number point) := by simp only [samplePoints, number_take, number_drop, z]
  have law := law_raw (counts := [1]) (fun _ : Unit => (0, 0)) (fun _ _ _ => rfl) (fun _ => Nat.one_pos) fun x => ¬ P (z (x ()))
  have same : chance (List.range 1) (fun point => ¬ P (samplePoints p point.flatten)) = Pr [1] fun raw => ¬ P (z (raw 0 0)) := chance_one fun point => by simp [hz, rawOf]
  have split : (2 : ℝ≥0∞) ^ 256 = 4 * (2 ^ 127) ^ 2 := by norm_num
  have right : up (errSample rows C) = ((4 * (rows * (C.list * C.len) ^ 2) : ℕ) : ℝ≥0∞) / (2 ^ 256) ^ Fintype.card Unit := by
    rw [Fintype.card_unit, pow_one, split, Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_div_mul_left _ _ (by simp) (by simp), up, errSample, div_pow, ← mul_div_assoc, NNRat.cast_div, ENNReal.coe_div (by simp)]
    simp only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_natCast, NNRat.cast_ofNat, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_natCast, ENNReal.coe_ofNat, Nat.cast_mul, Nat.cast_pow]
  rw [same, law, right]
  refine ENNReal.div_le_div_right (Nat.cast_le.2 (le_trans ?_ ((halves S).trans (Nat.mul_le_mul_left 4 size)))) _
  refine card_le_card_of_injOn (· ()) (fun x hx => ?_) fun x _ y _ e => funext fun _ => e
  simp only [coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset] at hx ⊢
  refine ⟨hx.1 (), ?_⟩
  have := mem _ hx.2
  simp only [z, clip] at this
  rwa [if_pos (by simp), if_pos (by simp), List.headD_cons, List.headD_cons, mul_zero, pow_zero, Nat.div_one, mul_one] at this
/-- **The sample parts the members of f's list from each other and from g.** -/
theorem sample_both (inj : Set.InjOn pt (Set.Iio (2 ^ 35))) (h : C.johnson) (g f : List ℕ → ZMod p) (rows : ℕ) :
    chance (List.range 1) (fun point => ¬ (outsideF pt f (samplePoints p point.flatten) rows C ∧ pinnedF pt g f (samplePoints p point.flatten) rows C)) ≤ up (errSample (2 * rows) C) := by
  classical
  obtain ⟨⟨S, a, b⟩, T, c, d⟩ := few_pairs inj h g f rows
  exact sample_among (P := fun z => outsideF pt f z rows C ∧ pinnedF pt g f z rows C) (S ∪ T) ((card_union_le ..).trans (by rw [two_mul, add_mul]; exact add_le_add a c))
    fun z n => mem_union.2 ((not_and_or.1 n).imp (b z) (d z))
namespace Paths
variable {Name α : Type} [DecidableEq Name] {name : Name} {word : ℕ → Bytes} {n : ℕ} {z : Oracle} (under : ∀ place < n, z[place]? = some (word place)) {claim : α → Prop}
include under
/-- **Rounds that query the word enforce what the rounds that hold it enforce.** -/
theorem enforces_inline (r : Rounds Name α) : ∀ {clear o e}, Calm name n r clear → (∀ x ∈ o, x.1 ≠ name) → (inline name word r).Enforces claim o e → r.Enforces claim (o ++ [(name, z)]) e := by
  induction r with
  | accept | reject => exact fun _ _ => id
  | message _ _ ih => exact fun c a k m l => ih m (c m) a (k m l)
  | oracle _ _ _ ih => exact fun c a k x l => ih c.2 (List.forall_mem_cons.2 ⟨c.1, a⟩) (k x l)
  | coins _ _ ih | draw _ _ ih => exact fun c a k => (Iop.Proof.chance_mono fun v no y => no (ih v (c v) a y)).trans k
  | work _ _ ih => exact fun c a k => ih c a k
  | query names places marked next ih =>
    intro _ o e c a k found f
    obtain ⟨x, y⟩ := lookup_last name z o a
    simp only [Calm, inline] at c k
    split at k <;> rename_i s
    · rw [if_pos s] at c; subst s
      have : places.mapM (fun place => z[place]?) = some (places.map word) := by
        have low := c.1.2.2.2; clear f c k; induction places with
        | nil => rfl
        | cons q l ih => rw [List.mapM_cons, ih fun q m => low q (List.mem_cons_of_mem _ m), under q (low q List.mem_cons_self)]; rfl
      simp only [answers, List.mapM_cons, List.mapM_nil, x, Option.bind_some, this] at f
      cases f; exact ih _ (c.2 _) a k
    · rw [if_neg s] at c
      refine ih _ (c.2 _) a (k found (.trans ?_ f))
      have none := c.1; clear f c k s; unfold answers; induction names with
      | nil => rfl
      | cons q l ih => rw [List.mapM_cons, List.mapM_cons, ih fun m => none (.tail _ m), y q fun e => none (e ▸ .head _)]
end Paths
end KL
