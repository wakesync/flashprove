-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixTop.lean: the rules force the claim and the verdict. After Bf16Top and Bf16Packed. -/
import KL.MixLong
import KL.Bf16Packed
set_option exponentiation.threshold 900
namespace KL.Bf16.Mix
section
open Finset Function Spec Ends Nemotron Dy
open Model (Here cell fed Spelt Marked SeenBy lay_at at_iff picked_val)
variable {X : Whole} {W L : World} {e : Env} {c s t j : ℕ} {x y : ℕ → ℕ} {r : Request} {P : Starts} {text : ℕ → List ℕ}
namespace Seated
variable (A : Seated X P W L c s) (R : Read X W L c s x y text)
include A
theorem turn (hj : j < X.ends.turns) : (X.turnRules j).Hold W ∧ (X.question ≠ 0 → (X.ends.turnGuard j 100).Hold W) :=
  ⟨A.rules.of_all (.tail _ (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hj))))), fun q => A.rules.of_all (by simp [q]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨j, hj, rfl⟩))))))))⟩
theorem guard (q : X.question ≠ 0) : X.ends.markRules.Hold W ∧ X.ends.patternRules.Hold W ∧ X.verdictRules.Hold W := ⟨A.rules.of_all (by simp [q]), A.rules.of_all (by simp [q]), A.rules.of_all (by simp [q])⟩
include R
/-- No noisy logit passes the ceiling. -/
theorem under (hj : j < X.ends.turns) (h : Here X.ends c s t e) (g : X.ends.first j + e (X.ends.its j) = s) :
    X.logits W.weights (text t) (e X.ends.word) + ((X.ends.noise j).number 0 15).val W e ≤ spell ((X.ceiling j).bit W e) 0 384 - 2 ^ 383 := by
  have T := (A.turn hj).1
  have M := (A.told.turn j hj).2.1
  have lt (e) (o : Ok e) : e X.ends.word < X.ends.lines := Nat.lt_of_le_sub_one ((Nat.zero_le _).trans_lt (R.lt t (row_lt h A.rows)).1) (o _)
  have nz {e} (o : Ok e) := ((T e o).bitsOf (.tail _ (.head _))).spell 0 15
  have used {e} (h : Here X.ends c s t e) (g : X.ends.first j + e (X.ends.its j) = s) (u : numbers W.weights 0 "head/unused" [e X.ends.word] = 0) :
      X.logits W.weights (text t) (e X.ends.word) + ((X.ends.noise j).number 0 15).val W e ≤ spell ((X.ceiling j).bit W e) 0 384 - 2 ^ 383 := by
    have n : ((X.ends.noise j).number 0 15).val L e = ((X.ends.noise j).number 0 15).val W e := by simp [A.tables]
    have z : ((Whole.unused (.on [X.ends.word])).val L e : ℚ) = 0 := by simpa [u] using (A.lines (lt e h.ok) A.ok.2.1.1).2.2
    have s : (X.turnSum j).val L e = _ := (A.picked h g).trans (A.headSum R h (l := X.lineOf "head/lines" (.on [X.ends.word])) (lt e h.ok) (by simp))
    have c : (X.bounds j).val L e = ((spell ((X.ceiling j).bit W e) 0 384 - 2 ^ 383 - ((X.ends.noise j).number 0 15).val W e : ℤ) : ℚ) / 2 ^ 10 := by
      simp only [Whole.bounds, val_sub, val_mul, Dy.val_two, val_whole, Dy.val_one, n, z]
      rw [Words.value_is h.ok (by simp [Whole.ceiling]) A.beside (Nat.succ_pos _) ⟨(Whole.longs A.ok).1, (Whole.longs A.ok).2.2.2.2⟩]
      simp only [show (X.ceiling j).n = 12 from rfl, zpow_neg, zpow_ofNat, Nat.reduceMul, Nat.reduceSub]; push_cast; ring
    replace M := M e h.ok
    rw [← le_sub_iff_add_le]; unfold Whole.Margin at M; simp only [Whole.logits, u]
    have p := M
    rw [Whole.marginSum, val_sub, c, s] at p
    exact Int.ceil_le.2 (by push_cast at p ⊢; linarith)
  rcases A.format.unused.2 _ (lt e h.ok) with u | ⟨u, -⟩; · exact used h g u
  have o := h.set (v := X.ends.word) (Nat.zero_le _)
  have p := used o (by simpa using g) (by simpa using A.format.unused.1)
  have a := abs_le.1 (A.format.head A.ok (text t) (lt _ o.ok)); have b := abs_le.1 (A.format.head A.ok (text t) (lt _ h.ok)); have := nz o.ok; have := nz h.ok
  rw [show (X.ceiling j).bit W _ = (X.ceiling j).bit W e by funext k; simp [Words.bit, Whole.ceiling]] at p
  have : -2 ^ 280 ≤ X.logits W.weights (text t) (update e X.ends.word 0 X.ends.word) := by
    rw [update_self] at *; simp only [Whole.logits, A.format.unused.1]; exact Int.le_ceil_iff.2 (by push_cast; linarith [a.1])
  have : X.logits W.weights (text t) (e X.ends.word) ≤ -2 ^ 281 := by
    simp only [Whole.logits, u]; exact Int.ceil_le.2 (by push_cast; linarith [b.2])
  simp only [Cell.val_number] at *; omega
/-- Where a row counts at its gap, the ceiling is the next token's noisy logit plus that gap. -/
theorem margin (j0 : j < X.ends.turns) (h : Here X.ends c s t e) (g : X.ends.first j + e (X.ends.its j) = s) (tight : (X.ends.sign j 0).val W e = 1 ∨ X.question ≠ 0 ∧ (X.ends.closing * (1 - X.ends.beaten 40 100)).val W e = 1) :
    X.logits W.weights (text t) (e X.ends.word) + ((X.ends.noise j).number 0 15).val W e ≤ X.logits W.weights (text t) (y t) + (X.ends.ownNoise j + X.ends.near j + X.ends.rest j).val W e := by
  have T := (A.turn j0).1; have none : (X.ends.rest j).val W e = 0 := rfl
  have z := zeros ((A.told.turn j j0).2.2 e h.ok) _ (.head _)
  have p := A.under R j0 h g; have k := (A.chosen A.told R h).2
  rw [val_mul, mul_eq_zero, or_iff_right] at z
  · simp only [val_sub, val_mul, Dy.val_two, val_whole, A.picked h g] at z
    rw [Words.value_is h.ok (by simp [Whole.ceiling]) A.beside (Nat.succ_pos _) ⟨(Whole.longs A.ok).1, (Whole.longs A.ok).2.2.2.2⟩,
      Words.value_is h.ok (by simp [Whole.logitWords]) A.beside (show 17 < (X.logitWords "ends/chosen").n from (by omega : 17 < 28)) ⟨(Whole.longs A.ok).1, (Whole.longs A.ok).2.2.2.1⟩] at z
    simp only [show (X.ceiling j).n = 12 from rfl, show (X.logitWords "ends/chosen").n = 28 from rfl, zpow_neg, zpow_ofNat, Nat.reduceMul, Nat.reduceSub, Ex.val_add, Cell.val_number, Model.bits_eq, A.tables] at z
    rw [Ex.val_add, none, ← k, Ex.val_add]
    refine p.trans_eq (Int.cast_injective (α := ℚ) ?_)
    simp only [Cell.val_number, Model.bits_eq]; push_cast at z ⊢; linarith
  have b := ((T e h.ok).bitsOf (.head _)).le (k := 36) (by omega)
  rw [val_whole, Int.cast_eq_zero, Ex.val_add]
  by_cases q : X.question = 0
  · simpa [q, A.tables] using (tight.resolve_right fun u => u.1 q).trans_ne one_ne_zero
  have m := ((((A.guard q).1.of_all (.tail _ (.head _))) _ (h.ok.update (v := X.ends.step) (Nat.le_succ _))).bitsOf (.head _)).le one_pos
  simp [h.card, h.slot, h.row] at m
  have a := (lay_at.1 (((A.guard q).2.2.of_all (.tail _ (.tail _ (.tail _ (.head _))))) e h.ok)).2 100 (by omega)
  rw [if_neg q, picked_val h A.slot g]
  simp only [Model.closing, if_neg (show X.ends.question ≠ 0 from q), Ex.val_mul, Ex.val_sub, Ex.val_one, Cell.val_plane, Model.bits_eq, A.tables, vals_cons, vals_nil, Ix.val_one, Ix.val_num, h.card, h.slot, h.row,
    show 36 + X.ends.high + 0 = 36 from rfl] at tight a b ⊢
  rcases a with a | a <;> rw [a] at tight ⊢ <;> omega
end Seated
namespace Fed
variable (A : Fed X P W L c s) (E : X.Says W L) (G : X.verdictRules.Hold W) (R : Read X W L c s x y text) (q : X.question ≠ 0) (ht : t < X.ends.rows)
include A E G R q ht
theorem answer : y t < X.ends.vocabulary ∧ Model.planes W (cell "safeguard/answer") [c, s, t] 100 = if X.logits W.weights (text t) X.ends.clear < X.ends.rank (X.logits W.weights (text t)) (y t) then 1 else 0 := by
  obtain ⟨e, h⟩ := Model.here (S := X.ends) A.card A.slot ht
  obtain ⟨a, p⟩ := A.chosen E R h
  obtain ⟨b, u⟩ := A.logit (key := "clear") R h (E.guard q).1 (A.ok.1.2.2.2.2.2.2 q).1 (by simp) rfl
  rw [show "ends/" ++ "clear" = "ends/clear" from rfl] at b u
  have so a k := sooner_val (a := a) (k := k) A.ok (G.of_all (List.mem_of_getElem? (i := 6) rfl) e h.ok) (R.token h).2.1 (R.lt t ht).2
  refine ⟨(R.lt t ht).2, (sign_is (n := 27) (A := fun k => if 17 ≤ k then spell ((X.logitWords "ends/chosen").bit W e) (32 * k) 32 - spell ((X.logitWords "ends/clear").bit W e) (32 * k) 32 - if k = 17 ∧ ¬(X.ends.ranked ∧ y t < X.ends.clear) then 1 else 0 else 0)
    (G.of_all (.tail _ (.tail _ (.head _)))) (G.of_all (.tail _ (.tail _ (.tail _ (.head _))))) h fun k hk => ⟨?_, ?_⟩).trans (if_congr ?_ rfl rfl)⟩
  · have l (key) : (X.logitWords key).limbs.val W (update e (word 28) k) = _ := Words.limbs_is (T := X.logitWords key) (by simp [Whole.logitWords]) k
    simp only [so, Ex.val_sub, Ex.val_mul, l, Ex.val_upTo, Ex.val_tie, val_var, val_num, update_self, show ∀ key, (X.logitWords key).n = 28 from fun _ => rfl,
      (show ∀ k ≤ 27, ∑ i ∈ range 11, (if k = 17 + i then (1 : ℤ) else 0) = if 17 ≤ k then 1 else 0 by decide +kernel) k hk]
    generalize X.ends.ranked = z; cases z <;> simp <;> split_ifs <;> omega
  · have := a.spell (32 * k) 32; have := b.spell (32 * k) 32; rw [abs_le]; omega
  rw [Model.rank_eq, ← p, ← u, show 27 + 1 = 17 + 11 from rfl, sum_range_add, sum_eq_zero fun k m => by rw [if_neg (by simpa using m), mul_zero], ← spell_words _ 17 11, ← spell_words _ 17 11]
  simp only [sum_range_succ, range_zero, sum_empty, le_add_iff_nonneg_right, zero_le, if_true, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, if_false, true_and, false_and, ite_not]; split_ifs <;> omega
theorem hit (M : X.ends.markRules.Hold W) : Model.planes W (cell "safeguard/hits") [c, s, t] 100 = if X.ends.Passes W.guard 0 (X.ends.hitting 0).2 (X.ends.hitting 0).1 (2 ^ 32 * X.level W.weights W.guard ·) (text t) then 1 else 0 := by
  obtain ⟨e, h⟩ := Model.here (S := X.ends) A.card A.slot ht
  have P (i) (hi : i < X.Z.layers + 1) : (X.probeExact i).Hold L := (E.guard q).2 i hi
  have p {t e} (h : Here X.ends c s t e) (i) (hi : i ≤ X.Z.layers + 1) : (X.levels i).val L e = ∑ i ∈ range i, ∑ d ∈ range X.Z.width, X.seen W.weights (text t) i d * W.guard 0 "safeguard/words" [i, d] := by
    induction i with
    | zero => exact val_zero
    | succ i ih =>
      have z := zeros ((P i hi e h.ok).of_all (.tail _ (.head _))) _ (.head _)
      rw [val_sub, val_sub, ih (by omega), sub_sub, sub_eq_zero, val_sum, Frame.d_top, Nat.sub_add_cancel A.ok.2.1.1] at z
      rw [z, sum_range_succ]
      refine congrArg _ (sum_congr rfl fun d m => ?_)
      have m := Nat.le_sub_one_of_lt (mem_range.1 m)
      rw [val_mul, R.row (h.set m) _ (by omega), update_self, (Model.word_bits A.data.1 M (show i ≤ X.Z.layers + 1 + 0 by omega) (Nat.lt_succ_of_le m)).1]; simp [A.tables]
  let B (j k : ℕ) := W (cell "safeguard/sums" X.Z.layers) [0, c, s, t - j, k / 32, k % 32]
  have b (j e) (h : Here X.ends c s (t - j) e) : (X.sums X.Z.layers).bit W e = B j ∧ Bits (B j) 640 := have z := funext fun _ => by simp [Words.bit, Whole.sums, h.card, h.slot, h.row, B]
    ⟨z, z ▸ A.bit .. ▸ Words.bits ((P _ (by omega)).of_all (.head _)) h.ok (Nat.succ_pos _) (by simp [Whole.sums])⟩
  have v (j) (m : j ∈ range (min (X.ends.hitting 0).1 (text t).length)) : ((∑ k ∈ range 20, 2 ^ (32 * k) * spell (B j) (32 * k) 32 : ℤ) : ℚ) = 2 ^ 416 * X.level W.weights W.guard ((text t).take ((text t).length - j)) + 2 ^ 639 := by
    obtain ⟨u, g⟩ := Model.here (S := X.ends) A.card A.slot (show t - j < _ by omega); have v := p g _ le_rfl; have z := spell_words (B j) 0 20; simp only [zero_add] at z
    rw [Whole.levels, Words.value_is g.ok (by simp [Whole.sums]) A.beside (Nat.succ_pos _) ⟨(Whole.longs A.ok).1, (Whole.longs A.ok).2.1⟩, ← Whole.level, (R.back h).2.2 j (by simp at m; omega), (b j u g).1] at v
    simp only [z, ← v, show (X.sums X.Z.layers).n = 20 from rfl, zpow_neg, zpow_ofNat, Nat.reduceMul, Nat.reduceSub]; push_cast; linarith
  refine (sign_is (n := 19) (G.of_all (.head _)) (G.of_all (.tail _ (.head _))) h fun k hk => (A.testing R h q M (fun j _ => b j) k hk).imp_right (·.trans (by norm_num))).trans (if_congr ?_ rfl rfl)
  rw [← Int.cast_le (R := ℚ), Model.Passes, ← mul_nonneg_iff_of_pos_left (c := 2 ^ 384) (by positivity), Int.cast_zero]; refine iff_of_eq (congrArg _ ?_)
  unfold Whole.tested Model.led Model.number; rw [Model.shelf_zero]; dsimp only; split <;> [skip; split] <;> simp only [mul_sub, mul_sum, sum_sub_distrib (s := range (19 + 1)), sum_comm (s := range (19 + 1)), Int.cast_sum (s := range (min _ _)), Int.cast_sub] <;>
    simp only [mul_add, mul_sub, sum_add_distrib (s := range (19 + 1)), sum_sub_distrib (s := range (19 + 1)), mul_ite, mul_zero, mul_one, sum_ite_eq', mem_range, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLT, if_true, Int.cast_add, Int.cast_sub] <;>
    rw [sum_congr rfl fun j m => by rw [v j m]] <;> push_cast <;> [congr 1; skip; skip] <;> exact sum_congr rfl fun _ _ => by ring
end Fed
open Classical in
theorem Whole.flag_eq (w g r b) : (if X.ends.FlagOf g (X.logits w) (X.ends.Passes g 0 (X.ends.hitting 0).2 (X.ends.hitting 0).1 (2 ^ 32 * X.level w g ·)) (fun _ => False) r b then (1 : ℤ) else 0) = if X.Flag w g r b then 1 else 0 := by
  have : (X.ends.probeAt 0).pool ≠ 3 := ((min_le_right ..).trans_lt (by omega)).ne
  congr 1; simp only [X.ends.flagOf_one ⟨rfl, rfl⟩, Whole.Flag, and_false, exists_false, Model.Fires, this, if_false, show X.ends.hitting 0 = (_, _) by simp [Model.hitting, this]; exact ⟨rfl, rfl⟩]; rfl
theorem Whole.tabs_one (ok : X.ok) {D} : ∀ t ∈ X.late.tabs, t.One D X.Format := ok.2.1.2.2.tabs D
theorem Whole.plates_wide (ok : X.ok) : ∀ t ∈ X.late.plates, t.Wide := List.forall_mem_cons.2 ⟨(plates_one _ (List.mem_of_getElem? (i := 4) rfl)).wide, ok.2.1.2.2.plates⟩
theorem Whole.forced_of (ok : X.ok) (flat : X.B.packed = false) : let Z := X.ends.toTerms
    (∀ W n prompt reply, n < X.B.cards * X.B.slots → (request prompt reply).Valid Z → Spec.Owns Z W ((request prompt reply).own Z n) → Based X.late.data W → X.Format W.weights → X.rules.Hold W → X.Met W → X.claim W.weights prompt reply) ∧
    ∀ W W' n prompt reply verdict, n < X.B.cards * X.B.slots → verdict < 2 ^ X.ends.flags → (request prompt reply).Valid Z → Spec.Owns Z W ((request prompt reply).own Z n) → Spec.Owns Z W' (unveilOwn n verdict) →
      (∀ n, n.kind ≠ .own → W' n = W n) → Based X.late.data W → Based X.late.data W' → X.Format W.weights → X.rules.Hold W → X.rules.Hold W' → X.Met W → X.IsRight W.weights W.guard prompt reply verdict := by
  have hB := ok.2.2.1
  refine ⟨fun W n prompt reply hn V O D F H ⟨L, b, E⟩ => ?_,
    fun W W' n prompt reply verdict hn hv V O O' same D D' F H H' ⟨L, b, E⟩ q => ?_⟩
  all_goals
    have A : Seated X (fun _ _ _ => false) W L (n % X.B.cards) (n / X.B.cards) := .of ok (hB.admits flat _) (by simpa [Batch.layout, flat]) F H b E (Nat.mod_lt _ hB.1) (Nat.div_lt_of_lt_mul hn)
    obtain ⟨x, y, R⟩ := A.read
    simp only [Batch.start, Batch.first, flat, Bool.false_eq_true, if_false, mul_zero, zero_add, Nat.sub_zero] at R
    have M : Marked X.ends W (n % X.B.cards) (n / X.B.cards) := let ⟨_, _, a, b, c, ⟨d, _, e⟩, f⟩ := ok.1
      ⟨⟨⟨⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, show X.B.spans ≤ _ by have := hB.2.2.2.2; omega, hB.1, nofun⟩, rfl, a, b, c, ⟨d, flat, e⟩, f⟩, A.known, A.card, A.slot⟩, fun q => (A.guard q).imp_right (·.1)⟩
    obtain ⟨j, j0, j1, j2⟩ := Model.turn_of M.ok.2.2.2.1.2.2 M.slot
    have C := M.ranks R.toSpelt V (by rwa [show X.ends.cards * (n / X.B.cards) + n % X.B.cards = n from Nat.div_add_mod ..]) j1 j2 (A.turn j0).2 (freed M j1 fun q _ h => ⟨_, _, (A.answer E (A.guard q).2.2 R q h).2⟩) (rested rfl (A.turn j0).1)
      fun t e _ h g _ => A.margin R j0 h (by omega)
  · exact ⟨V.more (le_min le_rfl (hB.whole flat ▸ le_rfl)), C.1⟩
  exact M.toSeat.unveil q hv O' same D'.1 (H'.of_all (by simp [q])) fun b hb => (M.verdict R.toSpelt q V (C.2 q) (caps := 0) ((A.guard q).2.2.of_all (by simp))
    (fun h => ⟨A.hit E (A.guard q).2.2 R q h (A.guard q).1, by simp [Model.alarmAt]⟩) (A.answer E (A.guard q).2.2 R q) hb).trans (X.flag_eq ..)
/-- **The rules force claim and verdict**, in a layout that isn't packed (packed: Whole.packs). -/
theorem Whole.forced (ok : X.ok) (flat : X.B.packed = false) : X.late.Forced X.ends.toTerms (X.B.cards * X.B.slots) (2 ^ X.ends.flags) := have h := Whole.forced_of ok flat
  ⟨fun W D H s => ⟨s, W, D, rfl, H⟩, fun _ F => F.1, Whole.tabs_one ok, Whole.plates_wide ok, fun W n x y a b c d e f g => h.1 W n x y a b c d e f (Whole.met ok g), fun W W' n x y v a b c d e f g i j k l m => h.2 W W' n x y v a b c d e f g i j k l (Whole.met ok m)⟩
end
open Finset Function Spec Ends
open Model hiding planes
theorem Whole.packs_of {X : Whole} (ok : X.ok) (p : X.B.packed) : let Z := X.ends.toTerms
    (∀ P W n prompt reply, X.B.admits P → n < X.B.cards * X.B.slots * X.B.spans → (request prompt reply).Valid Z → Spec.Owns Z W ((request prompt reply).ownAt Z X.B.spans n) → Based (X.late.data ++ X.B.layout P) W → X.Format W.weights → X.rules.Hold W → X.Met W → X.claim W.weights prompt reply) ∧
    ∀ P W W' n prompt reply verdict, X.B.admits P → n < X.B.cards * X.B.slots * X.B.spans → verdict < 2 ^ X.ends.flags → (request prompt reply).Valid Z → Spec.Owns Z W ((request prompt reply).ownAt Z X.B.spans n) → Spec.Owns Z W' (unveilOwn n verdict) →
      (∀ n, n.kind ≠ .own → W' n = W n) → Based (X.late.data ++ X.B.layout P) W → Based (X.late.data ++ X.B.layout P) W' → X.Format W.weights → X.rules.Hold W → X.rules.Hold W' → X.Met W → X.IsRight W.weights W.guard prompt reply verdict := by
  refine ⟨fun P W n prompt reply a hn v O D F H ⟨L, b, E⟩ => ?_,
    fun P W W' n prompt reply verdict a hn hv v O O' eq D D' F H H' ⟨L, b, E⟩ q => ?_⟩
  all_goals
    obtain ⟨c, hc, s, hs, f, hf, rfl⟩ := placed (S := X.ends) ok.2.2.1 hn
    have A : Seated X P W L c s := .of ok a D F H b E hc hs
    obtain ⟨k, j, k0, ⟨U, N⟩, v', O⟩ := (A.shared p).fits (by simp [apart, Bf16.Whole.ends, rowTables]) (fun j m e o => have T := (A.turn m).1 e o
      ⟨fun k l => T.bitsOf (.head _) k (l.trans (by decide : 36 < 55)), T.zero _ (List.mem_of_getElem? (i := 3) rfl), T.zero _ (List.mem_of_getElem? (i := 7) rfl), fun q => ((A.turn m).2 q e o).zero _ (.tail _ (.tail _ (.head _)))⟩) hc hs hf O
    obtain ⟨x, y, R⟩ := A.read
    generalize X.ends.moved W c s f j = V at U N O
    have M : Marked (X.ends.alone k) V c 0 := ⟨⟨U.fine, U.based, hc, one_pos⟩, fun q => ⟨(U.markRules (X := True)).1 trivial (A.guard q).1, (U.patternRules (X := True)).1 trivial (A.guard q).2.1⟩⟩
    obtain ⟨x', y', R', -⟩ := spelt U.fine.cuts U.based (U.hots.1.1 trivial (H.of_all (.head _))) (U.hots.2.1 trivial (H.of_all (.tail _ (.head _)))) hc one_pos M.rows.1
    have xy (t) (ht : t < 32 * k) : x (32 * f + t) = x' t ∧ y (32 * f + t) = y' t := let ⟨e, h, _⟩ := M.here ht
      ⟨Int.ofNat.inj ((R.token (U.here h)).1.symm.trans ((U.spelt.1 e h.ok).symm.trans (R'.token h).1)), Int.ofNat.inj ((R.token (U.here h)).2.1.symm.trans ((U.spelt.2 e h.ok).symm.trans (R'.token h).2.1))⟩
    have room : f + k ≤ X.B.spans := U.room.2
    have tx (t) (ht : t < 32 * k) : fed (fun r => x (X.B.start P c s (32 * f + t) + r)) (32 * f + t - X.B.start P c s (32 * f + t)) = fed x' t ∧ 32 * f + t < X.ends.rows := by
      rw [Batch.start, show X.B.first P c s ((32 * f + t) / 32) = f from (U.run _ (show _ < X.B.spans by omega)).2 (by omega), Nat.add_sub_cancel_left]
      exact ⟨List.map_congr_left fun r m => (xy r (by have := List.mem_range.1 m; omega)).1, show _ < 32 * X.B.spans by omega⟩
    obtain ⟨i, i0, i1, i2⟩ := turn_of M.ok.2.2.2.1.2.2 M.slot
    have C := M.ranks R' v' O (Λ := X.logits W.weights) i1 i2 (fun q => ((U.scoring i0).2 q).1 N ((A.turn U.turn.1).2 q)) (freed M i1 fun q t h => ⟨_, _, (congrFun (U.tables _ (by simp [rowTables]) _ _ _ _ _ h) _).trans (A.answer E (A.guard q).2.2 R q (tx t h).2).2⟩) (rested rfl ((U.scoring (n := 0) i0).1.1 N (A.turn U.turn.1).1))
      fun t e _ h _ _ g => by
        obtain ⟨u1, u2, u3, u4⟩ := U.scores' (i := i) (n := 100)
        have := A.margin R U.turn.1 (U.here h) (by have := U.turn.2.1; simp [lift]; omega) (by rwa [← u1 e h.ok, ← u2 e h.ok])
        rwa [(tx t (M.lt h)).1, (xy t (M.lt h)).2, ← u3 e h.ok, ← u4 e h.ok] at this
  · exact ⟨v'.more k0.2, C.1⟩
  have z := (H'.of_all (R := X.ends.unveilRule) (by simp [q]) _ ok_zero).zero _ (.head _)
  have A' : Shared X.ends P W' := ⟨ok.1, ok.2.2.1, a, rfl, p, (based_append (based_append D').1).2, (based_append D').2, rfl, ok.2.2.2 p⟩
  rw [A'.unveil ok_zero hc hf hs (fun i => eq_of_small (by simpa [unveilOwn] using O' "reveal" (by simp [Terms.keys, show X.ends.question ≠ 0 from q]) [i]) (D'.1 ..) (by split_ifs <;> simp)) _ (.head _)] at z
  refine verdict_eq (S := X.ends.alone 1) ok.1 q hv (z.add (O' "verdict" (by simp [Terms.keys, show X.ends.question ≠ 0 from q]) [])) fun b hb => (congrFun (eq (cell "safeguard/verdict") nofun) _).trans ?_
  refine (congrFun (U.tables _ (by simp [rowTables]) _ _ _ 0 _ (by omega)) _).symm.trans ((M.verdict R' q v' (C.2 q) (hit := 100) (caps := 0) (Hit := X.ends.Passes W.guard 0 (X.ends.hitting 0).2 (X.ends.hitting 0).1 (2 ^ 32 * X.level W.weights W.guard ·)) (Cap := fun _ => False)
    ((U.verdict (X := True)).1 trivial ((A.guard q).2.2.of_all (by simp))) (fun {t} h => ⟨?_, by simp [alarmAt]⟩) (fun {t} h => ?_) hb).trans (by rw [U.secrets.2]; exact X.flag_eq ..))
  all_goals rw [U.tables _ (by simp [rowTables]) _ _ _ _ _ h]
  · simpa only [(tx t h).1] using A.hit E (A.guard q).2.2 R q (tx t h).2 (A.guard q).1
  · simpa only [(tx t h).1, (xy t h).2, show (X.ends.alone k).rank = X.ends.rank from rfl] using A.answer E (A.guard q).2.2 R q (tx t h).2
theorem Whole.packs {X : Whole} (ok : X.ok) (p : X.B.packed) : X.late.Packs X.B X.ends.toTerms (2 ^ X.ends.flags) := have h := Whole.packs_of ok p
  ⟨fun W D H s => ⟨s, W, D, rfl, H⟩, fun _ F => F.1, fun _ _ => Whole.tabs_one ok, Whole.plates_wide ok, fun P W n x y a b c d e f g k => h.1 P W n x y a b c d e f g (Whole.met ok k), fun P W W' n x y v a b c d e f g i j k l m o => h.2 P W W' n x y v a b c d e f g i j k l m (Whole.met ok o)⟩
end KL.Bf16.Mix
