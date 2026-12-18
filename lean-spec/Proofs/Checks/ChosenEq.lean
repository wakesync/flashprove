-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.RecipeKit
open Statements Finset
open KL (Ef Gf)
noncomputable section
namespace Check
variable [KL.Big modulus]
theorem allBut_iff (e n) (P : ℕ → Prop) : AllBut e n P ↔ ∃ B : Finset ℕ, #B ≤ e ∧ ∀ i < n, i ∉ B → P i := by
  classical
  unfold AllBut; rw [Nat.count_eq_card_filter_range]
  refine ⟨fun h => ⟨_, h, fun i a b => by simpa [a] using b⟩, fun ⟨B, a, b⟩ => (card_le_card fun i m => ?_).trans a⟩
  simp only [mem_filter, mem_range] at m; by_contra k; exact m.2 (b i m.1 k)
theorem chosen_eq {α β : Type} {P Q : α → Prop} (e : ∀ x, P x ↔ Q x) (d : β) (f : α → β) [i : Decidable (∃ x, Q x)] :
    (chosen P).elim d f = if h : ∃ x, Q x then f h.choose else d := by
  obtain rfl : P = Q := funext fun x => propext (e x)
  unfold chosen; split <;> rfl
theorem terms_self {R : Type} [CommRing R] (σ : Arrays R) (κ ts e) : valueOfTerms σ κ ts e = KL.sumT σ e ts κ := terms_eq (RingHom.id R) σ κ ts e
theorem every_env (P : KL.Env → Prop) : (∀ e : KL.Var → ℕ, (∀ v, e v ≤ v.top) → P e) ↔ ∀ e, KL.Ok e → P e :=
  ⟨fun h e ok => h (fun v => e ⟨v.top, v.name⟩) fun v => ok ⟨v.top, v.name⟩, fun h e ok => h _ fun v => ok v⟩
theorem rows_eq (σ : Arrays Scalar) (O : KL.Word) : decodedRows σ O = KL.valueF codePoint (σ O.f) (σ O.ans) (σ O.z) O.rows O.code := by
  classical
  refine within_clip fun l _ => chosen_eq (fun w => ?_) _ _
  simp [allBut_iff, KL.rowF, KL.memberF, KL.evalF, KL.pastF, Finset.sum_Ico_eq_sum_range]
theorem near_eq (σ : Arrays Scalar) (N : KL.Near) : nearbyArray σ N = N.val σ := by
  classical
  refine within_clip fun l _ => congrFun ?_ l
  have s (x : List ℕ → Scalar) : (∀ t < N.m, ∀ l ∈ indicesWithin N.rows, σ N.y (t :: l) = ∑ i ∈ range N.n, x (i :: l) * σ N.K [i, t]) ↔ KL.sumsF x (σ N.K) (σ N.y) N.n N.m N.rows := by
    simp only [boxes, KL.mem_box]; rfl
  refine if_congr (s _) rfl ?_
  rw [show ∀ o : Option (List ℕ → Scalar), o.getD 0 = o.elim 0 id from fun o => by cases o <;> rfl]
  refine chosen_eq (i := (_)) (Q := fun x => KL.sumsF x (σ N.K) (σ N.y) N.n N.m N.rows ∧ KL.closeF x (σ N.r) N.n N.rows N.e) (fun x => and_congr (s x) ?_) 0 id
  simp only [allBut_iff, boxes, KL.mem_box]; rfl
theorem solves_iff (σ : Arrays Scalar) (id inner ps i x) (P : Arrays Scalar → KL.Env → Prop) : SolvesAt σ id inner ps i x (fun τ e => P τ e) ↔
    ∃ τ : Arrays Scalar, τ id = x ∧ (∀ j ∉ id :: inner, τ j = σ j) ∧ ∀ e, KL.Ok e → (KL.radix ps).val e = i → P τ e := by
  refine exists_congr fun τ => and_congr_right' (and_congr_right' ?_)
  simp only [KL.val_radix, flat_eq]; exact every_env fun e => KL.flat (KL.tops ps) (ps.map e) = i → P τ e
theorem vol_eq (ps : List KL.Var) : (ps.map (·.top + 1)).prod = KL.volume (KL.tops ps) := by simp [KL.volume, KL.tops, Function.comp_def]
theorem solved_eq (σ : Arrays Scalar) (T : KL.Table) : solvedArray σ T = T.ref σ := by
  classical
  unfold solvedArray; rw [vol_eq]
  refine within_clip fun l _ => chosen_eq (i := (_)) (Q := (T.meets σ · (l.headD 0))) (fun x => ?_) _ _
  simp only [terms_self]
  exact solves_iff σ _ _ _ _ x fun τ e => (∀ r ∈ T.rules, KL.sumT τ e r 0 = 0) ∧ ∀ w ∈ T.wholes, ∃ n : ℤ, w.2.1 ≤ n ∧ n ≤ w.2.2 ∧ KL.sumT τ e w.1 0 = n
theorem meets_iff (σ : Arrays Scalar) (T : KL.Chart) (strict : Bool) (i x) : MeetsRequirements σ T (if strict then T.more else T.loose) i x ↔ T.meets σ strict i x := by
  unfold MeetsRequirements; dsimp only
  refine Iff.trans (iff_of_eq (congrArg _ (funext₂ fun τ e => propext ?_))) (solves_iff σ T.T T.inner T.ps i (x ·.tail) fun τ e =>
    (∀ r ∈ (T.rules strict).plain, KL.sumT τ e r 0 = 0) ∧ ∀ r ∈ (T.rules strict).exact, r.Met τ e)
  simp only [KL.Chart.rules, List.forall_mem_append, terms_self, ints_eq, KL.Extent.Met]
  exact and_and_and_comm
theorem best_eq (σ : Arrays Scalar) (T : KL.Chart) (outer) : bestSolvedArray σ T outer = (KL.Ghost.chart T outer).val σ := by
  classical
  unfold bestSolvedArray; dsimp only; rw [vol_eq]
  refine within_clip fun l _ => ?_
  rw [show ∀ (a b : Option (List ℕ → Scalar)) (f : _ → Scalar), (a.or b).elim 0 f = a.elim (b.elim 0 f) f from fun a _ _ => by cases a <;> rfl]
  rw [chosen_eq (Q := T.meets (KL.listed σ outer) true (l.headD 0)), chosen_eq (Q := T.meets (KL.listed σ outer) false (l.headD 0))]
  · unfold KL.Chart.best; split_ifs <;> rfl
  exacts [meets_iff _ T false _, meets_iff _ T true _]
theorem coef_back (a : Ef) : ψE (binaryElement (a.c0.v.toNat + 2 ^ 64 * a.c1.v.toNat)) = a := (ψE_el _).trans (backE a)
theorem view_two (σ : Arrays Scalar) (a l) : KL.Bin.view σ (8 * a + 2) l = KL.Bin.ext (σ a) l := by
  simp [KL.Bin.view, Nat.mul_add_div]
theorem sum_from (s n : ℕ) (f : ℕ → Ef) : ∑ k ∈ Ico s n, f k = ∑ k ∈ range n, if s ≤ k then f k else 0 := by
  rw [← sum_filter]; exact sum_congr (by ext; simp; omega) fun _ _ => rfl
theorem binary_eq (σ : Arrays Scalar) (O : KL.Root) : decodedBinary σ O = (KL.Ghost.value O).val σ := by
  classical
  refine within_clip fun l h => ?_
  obtain ⟨a, b, c, rfl, le⟩ : ∃ a b c, l = [a, b, c] ∧ c ≤ 1 := by
    rcases h with _ | ⟨_, _ | ⟨_, _ | ⟨le, _ | _⟩⟩⟩; exact ⟨_, _, _, rfl, le⟩
  rw [chosen_eq (Q := O.Has σ [])]
  · dsimp only; split <;> interval_cases c <;> rfl
  intro w
  simp only [allBut_iff, ← ψE_inj.eq_iff, map_sum, map_mul, coef_back, basis_eq, point_eq, view_eq, view_two, KL.view_word, Nat.Ico_zero_eq_range]
  have e (X u : ℕ → Ef) : ∑ k ∈ Ico O.code.skip O.code.len, u k * X k = KL.sided O.code.skip O.code.len X u false := by rw [sum_from]; simp [KL.sided]
  refine and_congr ⟨fun h j r m => (h j (Nat.le_of_lt_succ j.2) r m).trans (e ..), fun h j le r m => (h ⟨j, Nat.lt_succ_of_le le⟩ r m).trans (e ..).symm⟩ Iff.rfl
theorem fold_pt (i j) : KL.Bin.x ^ j * KL.Bin.point (2 ^ 31 + i % 2 ^ 31) = Ef.ofB (KL.Fold.pt i j) := by
  let φ : HashCore.Bf →+* Ef := Ef.ofBHom
  show _ = φ _
  rw [KL.Fold.pt, KL.Fold.cp_eq, map_mul, map_pow, map_sum]
  refine congrArg₂ _ rfl (sum_congr rfl fun k m => ?_)
  rw [apply_ite φ, map_zero]; refine if_congr ?_ rfl rfl
  rcases Nat.lt_succ_iff_lt_or_eq.1 (mem_range.1 m) with lt | rfl
  · rw [Nat.testBit_two_pow_add_gt lt, Nat.testBit_mod_two_pow]; simp [lt, lt.ne]
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_mod_two_pow]; simp
theorem word_back (a : HashCore.Bf) : ψE (binaryElement a.v.toNat) = Ef.ofB a := coef_back (Ef.ofB a)
theorem folded_eq (σ : Arrays Scalar) (O : KL.Folded) : decodedFolded σ O = (KL.Ghost.folded O).val σ := by
  classical
  refine within_clip fun l _ => chosen_eq (i := (_)) (Q := O.Has σ) (fun w => ?_) _ _
  have agree (i) : (∀ j < 16, binaryView σ (8 * O.f + 1) [i, j] = ∑ k ∈ range O.code.len, binaryElement (w k).v.toNat * (binaryView σ 5 [] ^ j * binaryPoint (2 ^ 31 + i % 2 ^ 31)) ^ k) ↔
      KL.Fold.Agree O.code.len (KL.Bin.leafWords (σ O.f)) w i := by
    refine forall₂_congr fun j _ => ?_
    let φ : HashCore.Bf →+* Ef := Ef.ofBHom
    have inj : Function.Injective φ := fun a b h => congrArg Ef.c0 h
    rw [← ψE_inj.eq_iff, ← inj.eq_iff, KL.Fold.ev]
    simp only [map_sum, map_mul, map_pow, word_back, point_eq, view_eq, KL.view_word, show KL.Bin.view σ 5 [] = KL.Bin.x from rfl, fold_pt]
    rfl
  dsimp only; simp only [Nat.Ico_zero_eq_range, agree]
  show _ ↔ (_ ∧ _) ∧ _
  rw [and_assoc]
  refine and_congr (forall₂_congr fun k _ => ⟨fun h => congrArg HashCore.Bf.mk h, fun h => congrArg HashCore.Bf.v h⟩) (and_comm.trans (and_congr ?_ ?_))
  · rw [Nat.count_eq_card_filter_range]
    exact ⟨fun h => ⟨_, filter_subset _ _, h, fun a m => (mem_filter.1 m).2⟩, fun ⟨A, s, le, all⟩ => le.trans (card_le_card fun a m => mem_filter.2 ⟨s m, all a m⟩)⟩
  · simp only [← ψE_inj.eq_iff, map_sum, map_mul, map_pow, word_back, view_eq, view_two, sum_from, KL.Fold.evK, KL.Fold.past, apply_ite Ef.ofB, Ef.ofB_zero, ite_mul, zero_mul]; rfl
end Check
