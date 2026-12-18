-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ShortRing.lean: a product of three 0/1 polynomials catches a large entry. -/
import KL.ShortTap
import KL.More
set_option linter.unusedSectionVars false
namespace KL.Strand
open Finset Function
open scoped NNRat
open Classical in
/-- If two rows share little, few entries pass. -/
theorem pair_share {A W : Type} [Fintype A] [Fintype W] [Nonempty A] (P : A → W → Prop) (s : ℚ≥0) (h : ∀ a a', a ≠ a' → (#{w | P a w ∧ P a' w} : ℚ≥0) ≤ s ^ 2 * Fintype.card W) :
    (#{z : A × W | P z.1 z.2} : ℚ≥0) ≤ (1 / Fintype.card A + s) * Fintype.card (A × W) := by
  let i (a : A) (w : W) : ℚ≥0 := if P a w then 1 else 0
  have h1 : (#{z : A × W | P z.1 z.2} : ℚ≥0) = ∑ w, ∑ a, i a w := by rw [← sum_boole, Fintype.sum_prod_type_right]
  have h2 : ∑ w, (∑ a, i a w) ^ 2 ≤ ∑ w, ∑ a, i a w + Fintype.card A * (Fintype.card A * (s ^ 2 * Fintype.card W)) := by
    simp only [sq (∑ _, _), sum_mul_sum]
    rw [sum_comm, sum_comm (f := fun w a => i a w), ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    rw [sum_comm, ← add_sum_erase _ _ (mem_univ a), ← nsmul_eq_mul]
    refine add_le_add (le_of_eq (sum_congr rfl fun w _ => by simp [i])) ((sum_le_card_nsmul _ _ _ fun a' ha => ?_).trans (nsmul_le_nsmul_left zero_le card_erase_le))
    refine le_trans (le_of_eq ?_) (h a a' (ne_of_mem_erase ha).symm)
    rw [← sum_boole]; exact sum_congr rfl fun w _ => ite_zero_mul_ite_zero .. |>.trans (by simp)
  have h3 := (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun w => ∑ a, i a w)).trans (mul_le_mul_right h2 _)
  have h4 : (Fintype.card A : ℚ≥0) ≠ 0 := by simp
  rw [h1, Fintype.card_prod, Nat.cast_mul, add_mul, ← mul_assoc, one_div_mul_cancel h4, one_mul]
  rw [card_univ, mul_add, show ∀ w a : ℚ≥0, w * (a * (a * (s ^ 2 * w))) = (s * (a * w)) ^ 2 from fun _ _ => by ring] at h3
  generalize ∑ w, ∑ a, i a w = T, s * _ = u, (Fintype.card W : ℚ≥0) = w at h3
  refine not_lt.1 fun lt => ?_
  obtain ⟨T, rfl⟩ := exists_add_of_le (le_self_add.trans lt.le)
  have := pow_lt_pow_left₀ (lt_of_add_lt_add_left lt) zero_le two_ne_zero
  rw [show (w + T) ^ 2 = w * (w + T) + (T ^ 2 + w * T) by ring] at h3
  exact this.not_ge (le_self_add.trans (le_of_add_le_add_left h3))
open Classical in
theorem box_share {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (P : (A → Bool) → (B → Bool) → (C → Bool) → Prop)
    (h : ∀ a a' b b' c c', a ≠ a' → b ≠ b' → c ≠ c' → (P a b c ∧ P a' b c) ∧ P a b' c ∧ P a' b' c → ¬ ((P a b c' ∧ P a' b c') ∧ P a b' c' ∧ P a' b' c')) :
    (#{x : A ⊕ B ⊕ C → Bool | P (x ∘ .inl) ((x ∘ .inr) ∘ .inl) ((x ∘ .inr) ∘ .inr)} : ℚ≥0) ≤
      (1 / 2 ^ Fintype.card A + (1 / 2 ^ (Fintype.card C / 4) + 2 ^ (Fintype.card C / 4) / 2 ^ (Fintype.card B + 1))) * Fintype.card (A ⊕ B ⊕ C → Bool) := by
  let φ := (Equiv.sumArrowEquivProdArrow A (B ⊕ C) Bool).trans ((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow B C Bool))
  rw [Fintype.card_congr φ, card_equiv φ (t := {z | P z.1 z.2.1 z.2.2}) fun x => by simp only [mem_filter, mem_univ, true_and]; rfl]
  have := pair_share (fun a (z : (B → Bool) × (C → Bool)) => P a z.1 z.2) (1 / 2 ^ (Fintype.card C / 4) + 2 ^ (Fintype.card C / 4) / 2 ^ (Fintype.card B + 1)) fun a a' ne => by
    have := pair_share (fun b c => P a b c ∧ P a' b c) ((1 / 2 ^ (Fintype.card C / 4)) ^ 2) fun b b' ne' => by
      refine (Nat.cast_le_one.2 (card_le_one.2 fun c hc c' hc' => by_contra fun q => h _ _ _ _ _ _ ne ne' q (by simpa using hc) (by simpa using hc'))).trans ?_
      rw [Fintype.card_fun, Fintype.card_bool, ← pow_mul, one_div, inv_pow, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat, one_le_inv_mul₀ (by positivity)]
      exact pow_le_pow_right₀ one_le_two (by omega)
    refine le_trans (by convert this) (mul_le_mul_left ?_ _)
    rw [add_sq, add_comm, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    exact le_add_right (le_of_eq (congrArg _ (by field_simp; ring)))
  rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] at this
  convert this
theorem extend_sum {A B α β : Type} {c : A → α} {c' : B → α} (inj : Injective (Sum.elim c c')) (b : A ⊕ B → β) (X : α → β) :
    extend (Sum.elim c c') b X = extend c (b ∘ .inl) (extend c' (b ∘ .inr) X) := funext fun a => by
  by_cases h : ∃ k, c k = a
  · obtain ⟨k, rfl⟩ := h
    exact (inj.extend_apply _ _ (.inl k)).trans (Injective.extend_apply (f := c) (inj.comp Sum.inl_injective) (b ∘ .inl) _ k).symm
  rw [extend_apply' _ _ _ h]
  by_cases h' : ∃ k, c' k = a
  · obtain ⟨k, rfl⟩ := h'
    exact (inj.extend_apply _ _ (.inr k)).trans (Injective.extend_apply (f := c') (inj.comp Sum.inr_injective) (b ∘ .inr) _ k).symm
  · rw [extend_apply' _ _ _ h', extend_apply' _ _ _ (by rintro ⟨k | k, e⟩; exacts [h ⟨k, e⟩, h' ⟨k, e⟩])]
theorem extend_base {A α β : Type} (c : A → α) (b : A → β) {X Y : α → β} {a} (h : X a = Y a) : extend c b X a = extend c b Y a := by
  classical simp only [extend_def, h]
variable {made : List (ℕ × ℕ × Made)} {e e' e₀ : Env} {counts : List ℕ} {F : Type} [Field F] {y : List ℕ → F} {ms : List Var} {r : Tier}
theorem plain_eq (fit : r.tap.fits made) (plain : ∀ x ∈ r.tap.slides, x.2.2 = none) (he : Ok e) (he' : Ok e') (q : r.tap.at made e = r.tap.at made e') : ∀ v ∈ r.tap.aff.vars, e v = e' v := fun v hv => by
  obtain ⟨x, hx, rfl | z⟩ := Tap.mem_vars.1 hv
  · simpa [plain x hx] using Tap.at_eq fit he he' q x hx
  · cases (plain x hx).symm.trans z
/-- The coefficients of the polynomial that belongs to the entry. -/
def coefAt (made : List (ℕ × ℕ × Made)) (r : Tier) (e₀ : Env) (k : (box (tops r.ks)).toFinset) : ℕ × ℕ := r.tap.at made (putAt e₀ r.ks k)
theorem coef_eq (fit : r.tap.fits made) (plain : ∀ x ∈ r.tap.slides, x.2.2 = none) (c : Tap.covers [r.tap] r.ks) (hn : r.ks.Nodup) (he₀ : Ok e₀) (he : Ok e) {k}
    (q : coefAt made r e₀ k = r.tap.at made e) : r.ks.map e = k ∧ ∀ v ∈ r.tap.aff.vars, v ∉ r.ks → e v = e₀ v := by
  obtain ⟨a, b⟩ := putAt_ok hn he₀ k.2
  have := plain_eq fit plain he a q.symm
  exact ⟨.trans (List.map_congr_left fun v hv => (of_decide_eq_true c v hv).elim (Tap.top_eq he a) fun ⟨_, m, z⟩ => this v (List.mem_singleton.1 m ▸ z)) b, fun v hv z => (this v hv).trans (putAt_off z)⟩
theorem coef_inj (fit : r.tap.fits made) (plain : ∀ x ∈ r.tap.slides, x.2.2 = none) (c : Tap.covers [r.tap] r.ks) (hn : r.ks.Nodup) (he₀ : Ok e₀) : Injective (coefAt made r e₀) := fun _ k' q =>
  Subtype.ext ((coef_eq fit plain c hn he₀ (putAt_ok hn he₀ k'.2).1 q).1.symm.trans (putAt_ok hn he₀ k'.2).2)
/-- Two polynomials differ by a unit in their lowest different coefficient. -/
theorem lowest (fit : r.tap.fits made) (plain : ∀ x ∈ r.tap.slides, x.2.2 = none) (c : Tap.covers [r.tap] r.ks) (hn : r.ks.Nodup) (he₀ : Ok e₀) (X : BitPool) {b b'} (ne : b ≠ b') :
    ∃ k ∈ (box (tops r.ks)).toFinset, ∀ e, Ok e → let d : F := bitF (extend (coefAt made r e₀) b X) (r.tap.at made e) - bitF (extend (coefAt made r e₀) b' X) (r.tap.at made e)
      (d ≠ 0 → flat (tops r.ks) k ≤ (radix r.ks).val e ∧ ∀ v ∈ r.tap.aff.vars, v ∉ r.ks → e v = e₀ v) ∧
      (r.ks.map e = k → (∀ v ∈ r.tap.aff.vars, v ∉ r.ks → e v = e₀ v) → d = 1 ∨ d = -1) := by
  have inj := coef_inj fit plain c hn he₀
  obtain ⟨k, hk, least⟩ := exists_min_image {k | b k ≠ b' k} (fun k => flat (tops r.ks) k.1) ((ne_iff.1 ne).imp fun k h => mem_filter.2 ⟨mem_univ _, h⟩)
  refine ⟨k, k.2, fun e he => ⟨fun d => ?_, fun a z => ?_⟩⟩
  · by_cases h : ∃ j, coefAt made r e₀ j = r.tap.at made e
    · obtain ⟨j, q⟩ := h
      obtain ⟨a, z⟩ := coef_eq fit plain c hn he₀ he q
      rw [val_radix, a]
      refine ⟨least j (mem_filter.2 ⟨mem_univ _, fun u => d ?_⟩), z⟩
      rw [← q, bitF, bitF, inj.extend_apply, inj.extend_apply, u, sub_self]
    · exact absurd (by rw [bitF, bitF, extend_apply' _ _ _ h, extend_apply' _ _ _ h, sub_self]) d
  · rw [show r.tap.at made e = coefAt made r e₀ k from Tap.at_congr _ fun v hv => if m : v ∈ r.ks then by rw [← a, putAt, if_pos m, envAt_map e m] else (z v hv m).trans (putAt_off m).symm,
      bitF, bitF, inj.extend_apply, inj.extend_apply]
    have := (mem_filter.1 hk).2
    revert this
    cases b k <;> cases b' k <;> simp
def tied (s : Strand) (ms : List Var) (e : Env) : F := if (radix ms).val e = (s.power 0).val e + ((s.power 1).val e + (s.power 2).val e) then 1 else 0
theorem ring_catch {s : Strand} (fit : ∀ i q, made.lookup i = some q → q.2.fits (counts.getD q.1 0)) (ok : s.coils ms)
    (laid : ∀ t < 3, (s.tier t).tap.fits made ∧ ∀ u < t, (s.tier u).tap.apart made (s.tier t).tap) (rest : BitPool → Env → F)
    (free : ∀ X X' e, Ok e → (∀ a, (∀ e, Ok e → (s.tier 2).tap.at made e ≠ a) → X a = X' a) → rest X e = rest X' e) {lo hi : ℤ} (he₀ : Ok e₀)
    (big : ¬ betweenF (-(2 ^ 2 * (hi - lo))) (2 ^ 2 * (hi - lo)) (s.prod made y 0 0 e₀)) :
    Pr counts (fun raw => ∀ e, Ok e → betweenF lo hi (sumOver (s.bound 3) (fun e => s.tied ms e * s.prod made y (tossBits raw) 3 e) e + rest (tossBits raw) e)) ≤ up s.errRing := by
  classical
  obtain ⟨len, n1, n2, cover, room, ok⟩ := of_decide_eq_true ok
  obtain ⟨id, axes, _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | _⟩⟩⟩⟩ := s <;> cases len
  simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, true_and, and_true, tier, List.getD_cons_succ, List.getD_cons_zero] at ok laid free
  obtain ⟨⟨⟨c0, v0, p0⟩, c1, v1, p1⟩, c2, v2, p2⟩ := ok
  obtain ⟨⟨f0, f1, a01⟩, f2, a02, a12⟩ := laid
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_append, List.forall_mem_append] at n2
  obtain ⟨⟨nm, ⟨k0, ⟨k1, k2, d12⟩, d0⟩, dm⟩, -, xm, x0, x1, x2⟩ := n2
  have o {r : Tier} (hn : r.ks.Nodup) (k : (box (tops r.ks)).toFinset) := (putAt_ok hn he₀ k.2).1
  have i12 : Injective (Sum.elim (coefAt made r1 e₀) (coefAt made r2 e₀)) := (coef_inj f1 p1 c1 k1 he₀).sumElim (coef_inj f2 p2 c2 k2 he₀) fun a b => Tap.at_ne a12 (o k1 a) (o k2 b)
  have inj := (coef_inj f0 p0 c0 k0 he₀).sumElim i12 (by rintro a (b | b); exacts [Tap.at_ne a01 (o k0 a) (o k1 b), Tap.at_ne a02 (o k0 a) (o k2 b)])
  generalize hs : Strand.mk id axes [r0, r1, r2] = s at *
  refine Pr_fiber _ inj (by rintro (a | a | a); exacts [Tap.at_in f0 fit (o k0 a), Tap.at_in f1 fit (o k1 a), Tap.at_in f2 fit (o k2 a)])
    (fun X => ∀ e, Ok e → betweenF lo hi (sumOver (s.bound 3) (fun e => s.tied ms e * s.prod made y X 3 e) e + rest X e)) fun X => ?_
  let W a b c := extend (coefAt made r0 e₀) a (extend (coefAt made r1 e₀) b (extend (coefAt made r2 e₀) c X))
  have := box_share (fun a b c => ∀ e, Ok e → betweenF lo hi (sumOver (s.bound 3) (fun e => s.tied ms e * s.prod made y (W a b c) 3 e) e + rest (W a b c) e)) fun a a' b b' c c' na nb nc h h' => big (by
    obtain ⟨l0, m0, h0⟩ := lowest (F := F) f0 p0 c0 k0 he₀ X na
    obtain ⟨l1, m1, h1⟩ := lowest (F := F) f1 p1 c1 k1 he₀ X nb
    obtain ⟨l2, m2, h2⟩ := lowest (F := F) f2 p2 c2 k2 he₀ X nc
    obtain ⟨o0, u0⟩ := putAt_ok k0 he₀ m0
    obtain ⟨o1, u1⟩ := putAt_ok k1 o0 m1
    obtain ⟨o2, u2⟩ := putAt_ok k2 o1 m2
    obtain ⟨lm, mm, sum⟩ := RulesKit.flat_onto ((add_le_add (Aff.val_le o2 _) (add_le_add (Aff.val_le o2 _) (Aff.val_le o2 _))).trans_lt room)
    obtain ⟨e, he, um, off⟩ := In.exists_env nm mm o2
    have w2 : r2.ks.map e = l2 := .trans (List.map_congr_left fun v m => off v fun z => (dm v z).2.2 v m rfl) u2
    have w1 : r1.ks.map e = l1 := .trans (List.map_congr_left fun v m => (off v fun z => (dm v z).2.1 v m rfl).trans (putAt_off fun z => d12 v m v z rfl)) u1
    have w0 : r0.ks.map e = l0 := .trans (List.map_congr_left fun v m => (off v fun z => (dm v z).1 v m rfl).trans ((putAt_off fun z => (d0 v m).2 v z rfl).trans (putAt_off fun z => (d0 v m).1 v z rfl))) u0
    have wa v (m : v ∈ axes.flatten) : e v = e₀ v := (off v fun z => xm v z v m rfl).trans ((putAt_off fun z => x2 v z v m rfl).trans ((putAt_off fun z => x1 v z v m rfl).trans (putAt_off fun z => x0 v z v m rfl)))
    have tie : (radix ms).val e = (radix r0.ks).val e + ((radix r1.ks).val e + (radix r2.ks).val e) := by
      subst hs
      rw [val_radix, um, sum]
      exact congrArg₂ _ (Aff.congr _ fun v m => (off v fun z => (dm v z).1 v (vars_radix r0.ks ▸ m) rfl).symm) (congrArg₂ _
        (Aff.congr _ fun v m => (off v fun z => (dm v z).2.1 v (vars_radix r1.ks ▸ m) rfl).symm) (Aff.congr _ fun v m => (off v fun z => (dm v z).2.2 v (vars_radix r2.ks ▸ m) rfl).symm))
    have same a b : rest (W a b c') e = rest (W a b c) e := free _ _ e he fun z hz => extend_base _ _ (extend_base _ _
      ((extend_apply' _ _ _ fun ⟨k, q⟩ => hz _ (o k2 k) q).trans (extend_apply' _ _ _ fun ⟨k, q⟩ => hz _ (o k2 k) q).symm))
    have split a b c e (he : Ok e) : s.prod made y (W a b c) 3 e = bitF (extend (coefAt made r2 e₀) c X) (r2.tap.at made e) * (bitF (extend (coefAt made r1 e₀) b X) (r1.tap.at made e) *
        (bitF (extend (coefAt made r0 e₀) a X) (r0.tap.at made e) * s.prod made y 0 0 e)) := by
      subst hs
      refine congrArg₂ _ (congrArg (if · = true then _ else _) ?_) (congrArg₂ _ (congrArg (if · = true then _ else _) ?_) (congrArg₂ _ (congrArg (if · = true then _ else _) ?_) rfl))
      · exact (extend_apply' _ _ _ fun ⟨k, q⟩ => Tap.at_ne a02 (o k0 k) he q).trans (extend_apply' _ _ _ fun ⟨k, q⟩ => Tap.at_ne a12 (o k1 k) he q)
      · exact (extend_apply' _ _ _ fun ⟨k, q⟩ => Tap.at_ne a01 (o k0 k) he q).trans (extend_base _ _ (extend_apply' _ _ _ fun ⟨k, q⟩ => Tap.at_ne a12 he (o k2 k) q.symm))
      · exact extend_base _ _ ((extend_apply' _ _ _ fun ⟨k, q⟩ => Tap.at_ne a01 he (o k1 k) q.symm).trans (extend_apply' _ _ _ fun ⟨k, q⟩ => Tap.at_ne a02 he (o k2 k) q.symm))
    have all := (((h.1.1 e he).sub (h'.1.1 e he)).sub ((h.2.1 e he).sub (h'.2.1 e he))).sub (((h.1.2 e he).sub (h'.1.2 e he)).sub ((h.2.2 e he).sub (h'.2.2 e he)))
    simp only [same, add_sub_add_right_eq_sub, ← sumOver_sub] at all
    rw [List.nodup_append] at n1
    have out {r : Tier} (h : r.tap.aff.vars ⊆ r.ks ++ axes.flatten) v (m : v ∈ r.tap.aff.vars) (z : v ∉ r.ks) := wa v ((List.mem_append.1 (h m)).resolve_left z)
    rw [sumOver_congr _ he fun u hu _ => by simp only [split _ _ _ u hu, ← mul_sub, ← sub_mul]; rfl, sumOver_single n1.2.1 he fun u hu near ⟨v, hv, ne⟩ => by_contra fun z => ne (by
      simp only [mul_eq_zero, not_or] at z
      obtain ⟨t, z2, z1, z0, -⟩ := z
      obtain ⟨b0, g0⟩ := (h0 u hu).1 z0
      obtain ⟨b1, g1⟩ := (h1 u hu).1 z1
      obtain ⟨b2, g2⟩ := (h2 u hu).1 z2
      rw [← w0, ← val_radix] at b0; rw [← w1, ← val_radix] at b1; rw [← w2, ← val_radix] at b2
      subst hs
      have t : _ = (radix r0.ks).val u + ((radix r1.ks).val u + (radix r2.ks).val u) := by_contra fun q => t (if_neg q)
      rw [Aff.congr (radix ms) fun v m => near v fun z => n1.2.2 v (vars_radix ms ▸ m) v z rfl, tie] at t
      obtain q | ⟨T, m, q⟩ := of_decide_eq_true cover v hv
      · exact Tap.top_eq hu he q
      simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl
      · exact if z : _ then radix_inj hu he (by omega) v z else (g0 v q z).trans (out v0 v q z).symm
      · exact if z : _ then radix_inj hu he (by omega) v z else (g1 v q z).trans (out v1 v q z).symm
      · exact if z : _ then radix_inj hu he (by omega) v z else (g2 v q z).trans (out v2 v q z).symm),
      show s.tied ms e = (1 : F) from hs ▸ if_pos tie, s.entry_congr y (X' := 0) (by subst hs; exact wa)] at all
    obtain ⟨n, n1, n2, q⟩ := all
    rcases (h0 e he).2 w0 (out v0) with z0 | z0 <;> rcases (h1 e he).2 w1 (out v1) with z1 | z1 <;> rcases (h2 e he).2 w2 (out v2) with z2 | z2 <;>
      simp only [z0, z1, z2, one_mul, neg_mul, neg_neg] at q <;>
      first | exact ⟨n, by omega, by omega, q⟩ | exact ⟨-n, by omega, by omega, by rw [Int.cast_neg, ← q, neg_neg]⟩)
  subst hs
  simp only [extend_sum inj, extend_sum i12]
  simp only [Fintype.card_coe, card_box] at this
  convert this; rfl
end KL.Strand
