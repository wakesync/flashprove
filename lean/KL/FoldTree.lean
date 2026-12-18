-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FoldTree.lean: a table is halved line by line, several lines to a toss, over any finite field and basis. -/
import KL.FoldOne
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve Polynomial CodesKit Single
open scoped NNRat
namespace Lines
variable {F : Type} [Field F] {X : ℕ → F → F} {pt : ℕ → F} {C : Code} {m : ℕ} {z : Fin m → F}
theorem card_tuples (S : Finset F) : ∀ n, #(tuples S n) = #S ^ n | 0 => rfl | n + 1 => by rw [tuples, card_map, card_product, card_tuples S n, pow_succ']
theorem mem_tuples {S : Finset F} : ∀ {n l}, l ∈ tuples S n ↔ l.length = n ∧ ∀ x ∈ l, x ∈ S
  | 0, l => by cases l <;> simp [tuples]
  | n + 1, l => by cases l <;> simp [tuples, mem_tuples (n := n), and_left_comm]
theorem fold_congr {g g' : ℕ → F} : ∀ (ks : List F) {rows}, (∀ r < 2 ^ ks.length * rows, g r = g' r) → ∀ r < rows, fold ks g r = fold ks g' r
  | [], _, h => by simpa [fold] using h
  | k :: ks, _, h => fold_congr ks fun r hr => by
    rw [List.length_cons, pow_succ', mul_assoc] at h
    simp only [line]; rw [h _ (by omega), h _ (by omega)]
theorem unfolds.append {e e' e'' rows f ans ks js} (a : unfolds X pt C z e e' (2 ^ js.length * rows) f ans ks) (b : unfolds X pt C z e' e'' rows (fold ks <| f ·) (fold ks <| ans ·) js) :
    unfolds X pt C z e e'' rows f ans (ks ++ js) := fun w hw => by
  simp only [fold, List.foldl_append] at hw ⊢
  obtain ⟨u, hu, x⟩ := b w hw
  obtain ⟨v, hv, y⟩ := a u hu
  exact ⟨v, by rwa [List.length_append, pow_add, mul_assoc], fun c hc r hr => (x c hc r hr).trans (fold_congr js (y c hc) r hr)⟩
theorem unfolds.nil {e rows f ans} : unfolds X pt C z e e rows f ans [] := fun w hw => ⟨w, by simpa [fold] using hw, fun _ _ _ _ => rfl⟩
variable (spans : Spans X C.len)
include spans
theorem words (rows : ℕ) : (∀ w : ℕ → ℕ → F, ∃ c : Words F (Fin rows) C.len, ∀ v r, col v c r = enc X (w · r) C.len v) ∧
    ∀ c : Words F (Fin rows) C.len, ∃ w : ℕ → ℕ → F, ∀ v r, col v c r = enc X (w r) C.len v := by
  choose u hu using spans.1
  choose w hw using spans.2.1
  exact ⟨fun w => ⟨fun r => ⟨polyOf (u (w · r)) _, mem_degreeLT.2 (degree_polyOf ..)⟩, fun v r => (eval_polyOf ..).trans (hu ..).symm⟩,
    fun c => ⟨fun r => if h : r < rows then w (c ⟨r, h⟩).1.coeff else 0, fun v r => by simp only [dif_pos r.2, hw, evalF_coeff (low c r), col_at]⟩⟩
/-- The rows' two parts at the points are linear in the words, and vanish only with the values. -/
theorem parted (m rows : ℕ) : ∃ φ : (Fin m → F) → Words F (Fin rows) C.len →ₗ[F] Fin m × Bool → Fin rows → F, (∀ z d, φ z d = 0 → cols z d = 0) ∧
    ∀ z j c r w, (∀ v, col v c r = enc X w C.len v) → φ z c j r = sided C.skip C.len (X · (z j.1)) w j.2 := by
  choose u hu using spans.2.1
  have e (P : degreeLT F C.len) (v) : enc X (u P.1.coeff) C.len v = P.1.eval v := (hu ..).trans (evalF_coeff (mem_degreeLT.1 P.2) _)
  have is (z : Fin m → F) (j : Fin m × Bool) {P : degreeLT F C.len} {w} (h : ∀ v, P.1.eval v = enc X w C.len v) : sided C.skip C.len (X · (z j.1)) (u P.1.coeff) j.2 = sided C.skip C.len (X · (z j.1)) w j.2 :=
    sided_congr (spans.2.2 _ _ fun v => (e ..).trans (h v))
  refine ⟨fun z => ⟨⟨fun c j r => sided C.skip C.len (X · (z j.1)) (u (c r).1.coeff) j.2, fun a b => funext₂ fun j r => ?_⟩, fun a b => funext₂ fun j r => ?_⟩, fun z d h => funext₂ fun j r => ?_, fun z j c r w h => is z j h⟩
  · refine (is z j (w := fun k => u (a r).1.coeff k + u (b r).1.coeff k) fun v => ?_).trans ?_
    · simp only [enc, add_mul, sum_add_distrib] at e ⊢; simp [e]
    · simp only [sided, Pi.add_apply, ← sum_add_distrib]; exact sum_congr rfl fun c _ => by split <;> simp [add_mul]
  · refine (is z j (w := fun k => a * u (b r).1.coeff k) fun v => ?_).trans ?_
    · simp only [enc, mul_assoc, ← mul_sum] at e ⊢; simp [e]
    · simp only [sided, Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]; exact sum_congr rfl fun c _ => by split <;> simp [mul_assoc]
  · exact (e ..).symm.trans ((sided_both C.skip ..).symm.trans ((congrArg₂ (· + ·) (congrFun₂ h (j, false) r) (congrFun₂ h (j, true) r)).trans (add_zero _)))
theorem stray {e rows f ans} {s : Halving} {x : F} {φ : Words F (Fin rows) C.len →ₗ[F] Fin m × Bool → Fin rows → F}
    (hφ : ∀ j c r w, (∀ v, col v c r = enc X w C.len v) → φ c j r = sided C.skip C.len (X · (z j.1)) w j.2) (h : ¬ unfolds X pt C z e s.e rows f ans [x]) : Stray pt (C.under s) e φ (fun i (r : Fin rows) => f i (2 * r))
    (fun i r => f i (2 * r + 1) - f i (2 * r)) (fun j r => ans j (2 * r)) (fun j r => ans j (2 * r + 1) - ans j (2 * r)) x := by
  obtain ⟨w', hw⟩ := not_forall.1 h
  obtain ⟨⟨fit, B, few, near⟩, no⟩ := Classical.not_imp.1 hw
  obtain ⟨c, hc⟩ := (words spans rows).1 w'
  have one (g : ℕ → F) (r) : fold [x] g r = g (2 * r) + x * (g (2 * r + 1) - g (2 * r)) := by simp only [fold, List.foldl, line]; ring
  refine ⟨c, ⟨B, few, fun i hi hB => funext fun r => (one ..).symm.trans ((near i hi hB r r.2).trans (hc ..).symm)⟩,
    funext₂ fun j r => (hφ j c r _ (hc · r)).trans ((fit j r r.2).symm.trans (one ..)), fun ⟨c₀, c₁, B, few, o₀, o₁, a₀, a₁, e⟩ => no ?_⟩
  obtain ⟨u, hu⟩ := (words spans rows).2 c₀
  obtain ⟨d, hd⟩ := (words spans rows).2 (c₀ + c₁)
  obtain ⟨w, even, odd⟩ : ∃ w : ℕ → ℕ → F, (∀ c r, w c (2 * r) = u r c) ∧ ∀ c r, w c (2 * r + 1) = d r c :=
    ⟨fun c r => if r % 2 = 1 then d (r / 2) c else u (r / 2) c, by simp, fun c r => by simp [show (2 * r + 1) / 2 = r by omega]⟩
  have both (g : ℕ → F) (ψ : Words F (Fin rows) C.len →ₗ[F] Fin rows → F) (T : (ℕ → F) → F) (hT : ∀ c r w, (∀ v, col v c r = enc X w C.len v) → ψ c r = T w)
      (a : (fun r : Fin rows => g (2 * r)) = ψ c₀) (b : (fun r : Fin rows => g (2 * r + 1) - g (2 * r)) = ψ c₁) (r) (hr : r < 2 ^ 1 * rows) : g r = T (w · r) := by
    obtain ⟨k, rfl | rfl⟩ := r.even_or_odd'
    · simp only [even]; exact (congrFun a ⟨k, by omega⟩).trans (hT _ _ _ (hu · _))
    · simp only [odd]
      rw [← show _ = T (d k) from hT _ ⟨k, by omega⟩ _ (hd · _), map_add, ← a, ← b]; simp
  refine ⟨w, ⟨fun j => both _ ((LinearMap.proj j).comp φ) _ (hφ j) (congrFun a₀ j).symm (congrFun a₁ j).symm, B, few,
    fun i hi hB => both _ _ (enc X · C.len (pt i)) (fun _ _ _ h => h _) (o₀ i hi hB) (o₁ i hi hB)⟩, fun k hk r hr => ?_⟩
  refine spans.2.2 (w' · r) (fun k => fold [x] (w k) r) (fun v => ?_) k hk
  have a := hu v ⟨r, hr⟩
  have b := hd v ⟨r, hr⟩
  rw [← show _ = enc X (w' · r) _ _ from hc v ⟨r, hr⟩, e]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, enc, one, even, odd, add_mul, mul_assoc, sub_mul, sum_add_distrib, ← mul_sum, sum_sub_distrib] at a b ⊢
  rw [← a, ← b]; ring
variable [Fintype F] (inj : Injective fun i : Fin C.n => pt i)
include inj
open Classical in
/-- Few points fail to tell the members of a list apart on the columns that answers read. -/
theorem apart_count (h : C.johnson) (m rows : ℕ) (f : ℕ → ℕ → F) : #{z : Fin m → F | ¬ ∀ ans w w', member X pt C z C.e rows f ans w → member X pt C z C.e rows f ans w' →
    ∀ c < C.len, C.skip ≤ c → ∀ r < rows, w c r = w' c r} ≤ C.list ^ 2 * C.len ^ m := by
  obtain ⟨L, size, mem⟩ := list inj h fun i (r : Fin rows) => f i r
  choose c hc using (words spans rows).1
  choose u hu using (words spans rows).2
  let past (d : Words F (Fin rows) C.len) := c fun k r => cut C.skip (u d r) k
  refine (card_le_card (t := {q ∈ L ×ˢ L | past q.1 ≠ past q.2}.biUnion fun q => {z | cols z (past q.1 - past q.2) = 0}) fun z hz => ?_).trans
    ((card_biUnion_le_card_mul _ _ _ fun q hq => by convert rare m _ (sub_ne_zero.2 (mem_filter.1 hq).2)).trans (Nat.mul_le_mul_right _ ?_))
  · rw [mem_filter] at hz
    refine by_contra fun out => hz.2 fun ans w w' a b k hk le r hr => ?_
    have inside {w} (a : member X pt C z C.e rows f ans w) : c w ∈ L := let ⟨B, few, near⟩ := a.2; mem _ B few fun i hi hB => funext fun r => (near i hi hB r r.2).trans (hc ..).symm
    have val (w v) (r : Fin rows) : col v (past (c w)) r = enc X (cut C.skip (w · r)) C.len v := (hc ..).trans (sum_congr rfl fun k hk => by
      simp only [cut, spans.2.2 (u (c w) r) (w · r) (fun v => (hu ..).symm.trans (hc ..)) k (mem_range.1 hk)])
    have said (w : ℕ → ℕ → F) (v r) : enc X (cut C.skip (w · r)) C.len v = sided C.skip C.len (X · v) (fun k : ℕ => w k r) false := sum_congr rfl fun k _ => by
      by_cases h : k < C.skip; exacts [by simp [cut, h], by simp [cut, h, not_lt.1 h]]
    have same : past (c w) = past (c w') := by_contra fun ne => out (mem_biUnion.2 ⟨(c w, c w'), mem_filter.2 ⟨mem_product.2 ⟨inside a, inside b⟩, ne⟩, mem_filter.2 ⟨mem_univ _, by
      rw [map_sub, sub_eq_zero]; exact funext₂ fun j r => ((val ..).trans (said ..)).trans ((a.1 j r r.2).symm.trans ((b.1 j r r.2).trans ((val ..).trans (said ..)).symm))⟩⟩)
    simpa [cut, le] using spans.2.2 (cut C.skip (w · r)) (cut C.skip (w' · r)) (fun v => (val w v ⟨r, hr⟩).symm.trans (same ▸ val w' v ⟨r, hr⟩)) k hk
  · exact (card_filter_le ..).trans (by rw [card_product, sq]; exact Nat.mul_le_mul size size)
open Classical in
/-- **The lines of one toss.** -/
theorem toss_count (S : Finset F) (rows : ℕ) : ∀ (l : List Halving) {e}, linesFit C e l → ∀ {R : Type} (all : Finset R) (f : R → ℕ → ℕ → F),
    ∃ Z : Finset (Fin m → F), #Z ≤ linesNeed C e l * C.len ^ m ∧ ∀ z ∉ Z, ∀ ans : R → _,
      (∑ ρ ∈ all, #{ks ∈ tuples S l.length | ¬ unfolds X pt C z e (leftBy e l) rows (f ρ) (ans ρ) ks}) * #S ≤ linesMiss C l * #all * #S ^ l.length
  | [], _, _, _, _, _ => ⟨∅, by simp, fun z _ _ => by simp [tuples, leftBy, filter_singleton, unfolds.nil]⟩
  | s :: l, e, fit, R, all, f => by
    obtain ⟨h, le, room, fit⟩ := of_decide_eq_true fit
    obtain ⟨φ, finer, hφ⟩ := parted spans m (2 ^ l.length * rows)
    obtain ⟨Z, size, good⟩ := strays_line (C := C.under s) (m := m) inj h all (fun ρ i (r : Fin (2 ^ l.length * rows)) => f ρ i (2 * r)) (fun ρ i r => f ρ i (2 * r + 1) - f ρ i (2 * r)) le room φ finer
    obtain ⟨Z', size', good'⟩ := toss_count S rows l fit (all ×ˢ S) fun q i => fold [q.2] (f q.1 i)
    refine ⟨Z ∪ Z', ?_, fun z out ans => ?_⟩
    · rw [linesNeed, add_mul, div_mul_eq_mul_div]
      exact (Nat.cast_le.2 (card_union_le _ _)).trans ((Nat.cast_add ..).trans_le (add_le_add ((le_div_iff₀ (Nat.cast_pos.2 (triples_pos le room))).2 (by exact_mod_cast size)) size'))
    rw [mem_union, not_or] at out
    have a := Nat.mul_le_mul_right (#S ^ l.length * #S) (good z out.1 (fun ρ j r => ans ρ j (2 * r)) fun ρ j r => ans ρ j (2 * r + 1) - ans ρ j (2 * r))
    have b := good' z out.2 fun q j => fold [q.2] (ans q.1 j)
    rw [card_product, sum_product] at b
    refine le_trans ?_ ((Nat.add_le_add a b).trans_eq (by simp only [linesMiss, List.map_cons, List.sum_cons, List.length_cons]; ring))
    rw [← mul_assoc, ← add_mul, sum_mul, sum_mul all _ (_ ^ _), ← sum_add_distrib, sum_mul]
    refine sum_le_sum fun ρ _ => Nat.mul_le_mul_right _ ?_
    rw [List.length_cons, tuples, filter_map, card_map, ← card_tuples, ← card_sigma, ← smul_eq_mul, ← sum_const, ← card_sigma]
    refine le_trans (card_le_card_of_injOn (fun q => ⟨q.1, q.2⟩) (fun ⟨x, ks⟩ hq => ?_) fun _ _ _ _ e => by simpa [Prod.ext_iff] using e) (card_union_le _ _)
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq, coe_union, Set.mem_union, mem_coe, mem_sigma, mem_filter, mem_univ, true_and] at hq ⊢
    refine or_iff_not_imp_left.2 fun no => ⟨hq.1.1, hq.1.2, fun rest => hq.2 (unfolds.append (ks := [x]) (by_contra fun bad => no ⟨?_, hq.1.2⟩) rest)⟩
    exact stray spans (hφ z) ((mem_tuples.1 hq.1.2).1 ▸ bad)
open Classical in
/-- **A binary root's tosses.** Few outside points are unready. -/
theorem ready_count (S : Finset F) : ∀ (plan : Halvings) {e}, plan.fit C e → ∀ f, #{z : Fin m → F | ¬ ready X pt C z S e f plan} ≤ plan.need C e * C.len ^ m
  | [], _, _, _ => by simp [ready]
  | t :: rest, e, fit, f => by
    obtain ⟨now, fit⟩ := of_decide_eq_true fit
    obtain ⟨Z, size, good⟩ := toss_count (m := m) spans inj S (2 ^ Halvings.bits rest) t.1 now {()} fun _ => f
    have later := later_le (tuples S t.1.length) (fun ks z => ¬ ready X pt C z S (leftBy e t.1) (fold ks <| f ·) rest) (fun k _ => by convert ready_count S rest fit _) (2 ^ t.2)
    rw [Halvings.need, add_mul, mul_assoc]
    refine le_trans ?_ (add_le_add size (later.trans_eq (by push_cast; rfl)))
    rw [← Nat.cast_add, Nat.cast_le]
    refine le_trans (card_le_card fun z hz => mem_union.2 (or_iff_not_imp_left.2 fun out => ?_)) (card_union_le _ _)
    rw [mem_filter] at hz ⊢
    refine ⟨mem_univ _, fun g => hz.2 ⟨fun ans => by simpa using good z out fun _ => ans, ?_⟩⟩
    convert g; exact (card_tuples ..).symm
end Lines
end KL
