-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FoldLuck.lean: what the outside points and the tosses of a single fold over p make true, and their errors. -/
import KL.FoldOne
import KL.Codes
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve CodesKit Single
open scoped NNRat
section
variable {F : Type} [Field F] [Fintype F] {pt : ℕ → F} {z : List ℕ → F} {m : ℕ} {C : Code}
theorem addedF_cons (s : Lapped F) (done pick) : addedF (s :: done) pick = joinF (s.k ·) (addedF done pick) (s.lap.rows (pick s)) := funext fun i => by
  rw [addedF, List.map_cons, List.sum_cons, add_comm, sum_range]; rfl
theorem unfolds_cons {s : Lapped F} {done} (two : 2 ≤ m) (le : (C.after (done.map (·.lap))).e ≤ C.e) (h : unfoldsF pt z m C done)
    (g : splitsF pt (fun j : Fin m => z [j]) (C.after (done.map (·.lap))) s.lap.e (addedF done (·.f)) (fun j => addedF done (·.said j.2) j.1) (s.lap.rows s.f) (fun t j => s.lap.rows (s.said j.2) t j.1) (s.k ·)) :
    unfoldsF pt z m C (s :: done) := fun w hw => by
  simp only [addedF_cons] at hw ⊢
  obtain ⟨w₀, w₁, a, b, c⟩ := g w hw
  have row (t : Fin s.lap.cnt) : rowF pt (w₁ t) s.f s.ans z (s.lap.lo + t) C :=
    row_iff.2 ⟨fun j hj => ((b t).1 (⟨j, hj.trans_le two⟩, false)).trans (sided_past ..), (b t).2.imp fun B x => ⟨x.1.trans le, x.2⟩⟩
  refine ⟨List.forall_mem_cons.2 ⟨fun t ht => ⟨_, row ⟨t, ht⟩⟩, (h w₀ a).1⟩, fun only i hi past => ?_⟩
  obtain ⟨x, y⟩ := List.forall_mem_cons.1 only
  rw [c i hi, joinF, joinF, (h w₀ a).2 y i hi past]
  exact congrArg _ (sum_congr rfl fun t _ => congrArg _ (x t t.2 _ (row t) i hi past))
end

variable {p : ℕ} [Big p] {counts : List ℕ} {pt : ℕ → ZMod p} {C : Code}
theorem two_val (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p) {m : Made} {count} (h : m.fits count) : m.two.fits count ∧ ∀ x, ∀ j < 2, m.val gen x [j] = m.two.val gen x [j] := by
  cases m <;> try exact ⟨h, fun _ _ _ => rfl⟩
  rw [Made.two]; split
  all_goals
    have := of_decide_eq_true h
    refine ⟨decide_eq_true (by omega), fun x j hj => ?_⟩
    simp only [Made.val, Made.shape, clip]
    rw [if_pos (.cons (by omega) .nil), if_pos (.cons (by omega) .nil), farPoint]; simp [*]
theorem two_congr {z z' : List ℕ → ZMod p} (h : ∀ j < 2, z [j] = z' [j]) (g f rows) : (outsideF pt f z rows C ↔ outsideF pt f z' rows C) ∧ (pinnedF pt g f z rows C ↔ pinnedF pt g f z' rows C) := by
  simp +contextual only [outsideF, pinnedF, row_iff, h, and_self]
open Classical in
theorem law_row (l n : ℕ) (inside : n ≤ counts.getD l 0) (few : counts.sum ≤ 2 ^ 60) (E : (Fin n → ZMod p) → Prop) {β : ℚ≥0} (h : #{x | E x} ≤ β * p ^ n) :
    Pr counts (fun raw => E (coinsOf p raw l ·)) ≤ up (slack * β) := by
  refine (law_field (fun i : Fin n => (l, i)) (fun _ _ e => Fin.ext (Prod.ext_iff.1 e).2) (fun i => i.2.trans_le inside) few E).trans (up_mono ?_)
  have pos : (0 : ℚ≥0) < p := by exact_mod_cast (Big.prime (p := p)).pos
  rw [mul_div_assoc, Fintype.card_fin]
  exact mul_le_mul_right ((div_le_iff₀ (by positivity)).2 (by convert h)) _
/-- **The outside points are ready.** -/
theorem folds_start (inj : Set.InjOn pt (Set.Iio (2 ^ 35))) {l g m : ℕ} (inside : m ≤ counts.getD l 0) (small : g < 2 ^ 127) (few : counts.sum ≤ 2 ^ 60)
    {z : Raw → List ℕ → ZMod p} (hz : ∀ raw, ∀ j < m, z raw [j] = farPoint p g (raw l j)) (plan : List (Lap × (List ℕ → ZMod p))) (fit : lapsFit C (plan.map (·.1))) :
    Pr counts (fun raw => ¬ lapsF pt (z raw) m C [] plan) ≤ up (errReady p g m C (plan.map (·.1))) := by
  classical
  have := Fintype.ofFinite (GaloisField p 2)
  have ex := (johnson_iff.1 (laps_johnson fit)).1
  have count := ready_count (m := m) (Module.finBasisOfFinrankEq (ZMod p) (GaloisField p 2) (GaloisField.finrank p two_ne_zero)).equivFun plan (points_inj inj (exact_iff.1 ex).2.2) fit (addedF [] (·.f))
  let ζ (c : ZMod p) : ZMod p := if g = 0 then c else g * c ^ 2
  rw [errReady, mul_assoc]
  refine (Pr_mono fun raw bad ready => bad ⟨fun w ⟨_, B, small, near⟩ => ⟨nofun, fun _ c hc _ => unique inj ex B small (fun i hi hB =>
    (near i hi hB).symm.trans (by simp [addedF, evalF])) c hc⟩, by rw [funext fun j : Fin m => hz raw j j.2]; exact ready⟩).trans
    (law_row l m inside few (fun x => ¬ readyF pt (fun j => ζ (x j)) C (addedF [] (·.f)) plan) ?_)
  have pos : (0 : ℚ≥0) < p := by exact_mod_cast (Big.prime (p := p)).pos
  rw [div_pow, mul_assoc, div_mul_cancel₀ _ (by positivity), Nat.cast_mul, mul_pow, mul_left_comm, ← Nat.cast_pow]
  rw [ZMod.card] at count
  refine le_trans ?_ (mul_le_mul_right count _)
  rw [← Nat.cast_mul, Nat.cast_le]
  refine card_le_mul_card_image_of_maps_to (f := fun (x : Fin m → ZMod p) j => ζ (x j)) (fun x hx => by simpa using hx) _ fun y _ => ?_
  refine (card_le_card (t := Fintype.piFinset fun j => {c | ζ c = y j}) fun x hx => by simp [← (mem_filter.1 hx).2]).trans ?_
  rw [Fintype.card_piFinset]
  refine (prod_le_pow_card _ _ _ fun j _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin])
  by_cases g0 : g = 0
  · simp [ζ, g0, filter_eq']
  have ne : (g : ZMod p) ≠ 0 := fun e => by have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 e); have := Big.low (p := p); omega
  rw [if_neg g0]
  refine le_of_not_gt fun many => ?_
  obtain ⟨a, ha⟩ := card_pos.1 (Nat.zero_lt_of_lt many)
  refine many.not_ge ((card_le_card (t := {a, -a}) fun b hb => ?_).trans card_le_two)
  simpa [ζ, g0, ne, sq_eq_sq_iff_eq_or_eq_neg] using (mem_filter.1 hb).2.trans (mem_filter.1 ha).2.symm
/-- **A toss of row weights.** -/
theorem folds_step {l m : ℕ} {s : Lap} (inside : s.cnt ≤ counts.getD l 0) (few : counts.sum ≤ 2 ^ 60) (two : 2 ≤ m) {z f : List ℕ → ZMod p} {done todo}
    (le : (C.after (done.map (·.lap))).e ≤ C.e) (h : lapsF pt z m C done ((s, f) :: todo)) (ans value rest) :
    Pr counts (fun raw => ¬ lapsF pt z m C (⟨s, coinsOf p raw l, f, ans, value, rest⟩ :: done) todo) ≤ up (errLap p (C.after (done.map (·.lap))) s) := by
  obtain ⟨a, b, c⟩ := h
  rw [ZMod.card] at b c
  rw [errLap, mul_add, up_add]
  refine (Pr_mono fun raw bad => or_iff_not_imp_left.2 fun x y => bad ⟨unfolds_cons two le a (not_not.1 x), by rw [addedF_cons]; exact y⟩).trans ((Pr_or _ _).trans (add_le_add
    (law_row l _ inside few (¬ splitsF pt (fun j : Fin m => z [j]) (C.after (done.map (·.lap))) s.e (addedF done (·.f)) (fun j => addedF done (·.said j.2) j.1) (s.rows f) (fun t j => s.rows (bif j.2 then rest else ans) t j.1) ·) (by convert b _ _))
    (law_row l _ inside few (fun k => ¬ readyF pt (fun j : Fin m => z [j]) ((C.after (done.map (·.lap))).at s.e) (joinF k (addedF done (·.f)) (s.rows f)) todo) ?_)))
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀' (by positivity)]
  exact_mod_cast (by convert c)
end KL
