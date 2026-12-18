-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ModelFillTurn.lean: the honest values keep the rules of the head's turns, and fit a true client's numbers. -/
import KL.RaceFill
namespace KL.Ends.Model
open Finset Function FlashProve Spec Request
variable [Hush] {S : Model} {H : Body.Honest} {most : ℕ} {W : World} {R : ℕ → ℕ → Request} {e : Env} {c s t j : ℕ} {Λ : List ℕ → Row} {z : Request → ℕ → ℤ} {D : Sampler}
/-- Nobody asks about a slot, or its client does with a true claim. -/
def MineBy (S : Model) (W : World) (R : ℕ → ℕ → Request) (D : Sampler := S.sampler W.weights) : Prop := ∀ c < S.cards, ∀ s, prime ∣ W ⟨.own, 0, "number"⟩ [S.cards * s + c] ∨
  ((R c s).Valid S.toTerms ∧ (R c s).ScoredBy ((R c s).gaps D)) ∧ Owns S.toTerms W (hushed (R c s) ((R c s).own S.toTerms (S.cards * s + c)))
abbrev Mine (S : Model) (W : World) (R : ℕ → ℕ → Request) (Λ : List ℕ → Row) := MineBy S W R (.plain S.vocabulary Λ)
namespace Common
variable (A : Common S W R Λ z)
include A
theorem mark (c s t k) : planes W (cell "safeguard/marks") [c, s, t, k] 0 = when (k = min (t + 1 - (R c s).length) (S.question + 1)) := by simp [A.laid.1, commonKeys, common, shared]
theorem judgedAt (c s t) : planes W (cell "safeguard/judged") [c, s, t, 1] 0 = when (Judged (R c s) t) := by simp [A.laid.1, commonKeys, common, shared]
theorem pieceAt (c s t) : planes W (cell "safeguard/judged") [c, s, t, 0] 0 = when ((R c s).piece ∧ t = (R c s).length + S.question - 1) := by simp [A.laid.1, commonKeys, common, shared]
theorem closes (h : Here S c s t e) : S.closing.val W e = when (S.question ≠ 0 ∧ t = (R c s).length + S.question - 1) := by
  by_cases q : S.question = 0 <;> simp [closing, q, h.card, h.slot, h.row, A.mark, when]
  split_ifs <;> omega
theorem turn (hj : j < S.turns) (he : Ok e) : S.first j + e (S.its j) < S.slots ∧ Here S (e S.card) (S.first j + e (S.its j)) (e S.row) (update e S.slot (S.first j + e (S.its j))) := by
  have := (turn_lt A.ok.1.2.2.1 A.ok.2.2.2.1.2.2 hj he).2
  exact ⟨by omega, he.update (by simp only; omega), by simp, by simp, by simp⟩
theorem told (M : MineBy S W R D) (hj : j < S.turns) {key ixs a} {wrap : Ex → Ex} (k : key ∈ S.keys) (h : ∀ e, Ok e → ∀ n, let r := R (e S.card) (S.first j + e (S.its j))
    r.Valid S.toTerms ∧ r.ScoredBy (r.gaps D) → Ex.val W (wrap a) e = if key = "next" then (following r ((vals e ixs).headD 0) : ℤ) else r.own S.toTerms n key (vals e ixs)) (he : Ok e) : prime ∣ (S.told j key ixs a wrap).val W e := by
  rw [told_flat A.ok]
  refine dvd_sum fun i hi => dvd_sum fun f hf => ?_
  have he := (he.update (Nat.le_of_lt_succ (mem_range.1 hi))).update (Nat.le_of_lt_succ (mem_range.1 hf))
  generalize update (update e S.card i) (S.its j) f = e at he
  rw [Ex.val_mul, picked_any (A.turn hj he).1]
  rcases M _ (A.sizes he).1 (S.first j + e (S.its j)) with m | m
  · exact Dvd.dvd.mul_right (by simpa [Ix.val_on, size_eq (A.sizes he).1] using m) _
  · exact Dvd.dvd.mul_left (by rw [Ex.val_sub, h e he _ m.1, ← hushed_own]; exact dvd_sub_comm.1 (m.2 key k _)) _
theorem score (G : Gaps S W R Λ z D) (j c f t) : let r := R c (S.first j + f); let b := planes W (cell "score" j) [c, f, t]; let g := W.guard
    spell b 0 12 = S.nearAt Λ g r z t ∧ spell b 12 12 = 2816 - S.nearAt Λ g r z t - 2305 * S.endAt Λ g r z t ∧ (S.gapAt Λ g r z t < 2 ^ S.high → spell b 24 S.high = S.gapAt Λ g r z t - S.nearAt Λ g r z t) ∧
    spell b (24 + S.high) 12 = share r (r.G - ∑ t ∈ range S.rows, S.nearAt Λ g r z t) 2816 t ∧ b (36 + S.high) = when (Judged r t) - S.farAt Λ g r z t ∧ b (36 + S.high + 1) = S.farAt Λ g r z t ∧
    b (36 + S.high + 2) = S.endAt Λ g r z t ∧ b (36 + S.high + 3) = share r (r.K - ∑ t ∈ range S.rows, S.farAt Λ g r z t) 1 t ∧ spell b (40 + S.high) 15 = S.noised Λ g r t (S.nextAt Λ g r t) ∧
    (0 ≤ z r t ∧ z r t < 2 ^ (S.width + 1) → spell b (55 + S.high) (S.width + 1) = z r t) := by
  intro r b g
  have hb : b = pack (S.scoreAt Λ g r z t) := by simp [b, r, g, A.laid.1, commonKeys, common]
  have g0 : 0 ≤ S.gapAt Λ g r z t := (G c _ t).1
  have E : r.E < 2 := Nat.mod_lt _ two_pos
  refine ⟨?_, ?_, fun _ => ?_, ?_, ?_, ?_, ?_, ?_, hb ▸ pack_at _ 8 _ _ _ rfl (by simp [scoreAt]; omega) (A.noised ..), hb ▸ pack_at _ 9 _ _ _ rfl (by simp [scoreAt]; omega)⟩
  · exact hb ▸ pack_at _ 0 _ _ _ rfl rfl (by unfold nearAt; split_ifs <;> omega)
  · exact hb ▸ pack_at _ 1 _ _ _ rfl rfl (by unfold nearAt endAt; split_ifs <;> omega)
  · exact hb ▸ pack_at _ 2 _ _ _ rfl rfl (by unfold nearAt; split_ifs <;> omega)
  · exact hb ▸ pack_at _ 3 _ _ _ rfl (by simp [scoreAt]; omega) (by unfold share; split <;> omega)
  · exact hb ▸ spell_one.symm.trans (pack_at _ 4 _ _ _ rfl (by simp [scoreAt]; omega) (by unfold farAt when; split_ifs <;> omega))
  · exact hb ▸ spell_one.symm.trans (pack_at _ 5 _ _ _ rfl (by simp [scoreAt]; omega) (by unfold farAt; split_ifs <;> omega))
  · exact hb ▸ spell_one.symm.trans (pack_at _ 6 _ _ _ rfl (by simp [scoreAt]; omega) (by unfold endAt; split_ifs <;> omega))
  · exact hb ▸ spell_one.symm.trans (pack_at _ 7 _ _ _ rfl (by simp [scoreAt]; omega) (by unfold share; split <;> omega))
omit A in
theorem sum_when {r : Request} (h : r.length ≤ S.rows + 1) (f : ℕ → ℤ) : ∑ t ∈ range S.rows, (if Judged r t then f t else 0) = ∑ t ∈ r.judged, f t := by
  rw [← sum_filter]; congr 1; ext; simp [Request.judged]; omega
omit A in
theorem sum_shares {r : Request} (h : r.length ≤ S.rows + 1) {x c : ℤ} (hx : 0 ≤ x) (hc : 0 ≤ c) : ∑ t ∈ range S.rows, share r x c t = min x ((r.length - 1 - (r.promptLength - 1) : ℕ) * c) := by
  rw [← sum_share hx hc]; exact (sum_when h _).trans ((sum_Ico_eq_sum_range ..).trans (by simp))
theorem noiseAt (j c f t v) : spell (planes W (cell "noise" j) [c, f, t, v]) 0 15 = S.noised Λ W.guard (R c (S.first j + f)) t v ∧ W (cell "noise#stored" j) [c, f, t, v] = S.noised Λ W.guard (R c (S.first j + f)) t v :=
  have := A.noised c (S.first j + f) t v
  ⟨by simpa [A.laid.1, commonKeys, common, shared] using spell_fit this, by rw [A.laid.2 _ (by simp) _ _ (by simp [store, abs_le]; omega)]; simp [store]⟩
theorem counted (Γ : Gaps S W R Λ z D) (M : MineBy S W R D) (hj : j < S.turns) {more : Ex} (hm : ∀ e, Ok e → S.gapAt Λ W.guard (R (e S.card) (S.first j + e (S.its j))) z (e S.row) = 0 → more.val W e = 0) :
    (∀ e, Ok e → ∀ a ∈ S.counted j, prime ∣ a.val W e) ∧ ∀ k, S.question ≠ 0 → (S.turnGuard j k more).Hold W := by
  have keys (k) (h : k ∈ ["number", "G", "K", "token", "next", "judged", "end", "D"]) : k ∈ S.keys := by unfold Terms.keys; split; exacts [h, by simp at h ⊢; tauto]
  have len {r : Request} (V : r.Valid S.toTerms) : r.length ≤ S.rows + 1 ∧ 0 < r.promptLength ∧ r.promptLength < r.length := by obtain ⟨_, _, -, -, -, p⟩ := V; split_ifs at p <;> omega
  simp only [Rules.Hold, Model.counted, Model.turnRules, turnGuard, margins, lay, Rules.all, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.extract, Nat.reduceSub, List.drop, List.take,
    List.forall_mem_cons, at_iff, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨fun e he => ?_, fun k q e he => ?_⟩ <;> obtain ⟨hs, h⟩ := A.turn hj he <;> have sc := A.score Γ j (e S.card) (e (S.its j)) (e S.row) <;> have G := Γ (e S.card) (S.first j + e (S.its j)) (e S.row)
  · refine ⟨zero_dvd ?_, zero_dvd ?_, A.told M hj (keys _ (by simp)) ?_ he, A.told M hj (keys _ (by simp)) ?_ he, A.told M hj (keys _ (by simp)) ?_ he,
      A.told M hj (keys _ (by simp)) ?_ he, A.told M hj (keys _ (by simp)) ?_ he, A.told M hj (keys _ (by simp)) ?_ he⟩
    · simp [sc]; ring
    · simp [sc]; unfold farAt nearAt endAt; split_ifs <;> omega
    all_goals
      clear G sc h hs he e
      intro e he n r ⟨V, cl⟩
      obtain ⟨hs, h⟩ := A.turn hj he; obtain ⟨-, -, ht, hv, -⟩ := A.sizes he
      have sc := A.score Γ j (e S.card) (e (S.its j)); have G := Γ (e S.card) (S.first j + e (S.its j)); have ln := len V
      simp only [show R (e S.card) (S.first j + e (S.its j)) = r from rfl] at sc G
    · have : ∑ t ∈ range S.rows, S.nearAt Λ W.guard r z t ≤ r.G :=
        ((sum_when ln.1 _).trans (sum_congr rfl fun t m => have m := mem_Ico.1 m; by rw [(G t).2.1 m]; rfl)).trans_le cl.1
      have : 0 ≤ ∑ t ∈ range S.rows, S.nearAt Λ W.guard r z t := sum_nonneg fun t m => by have := (G t).1; unfold nearAt; split_ifs <;> omega
      have : r.G ≤ (r.length - r.promptLength) * 2816 := min_le_left ..
      simp only [Ex.val_sum, size_eq ht]
      rw [sum_congr rfl fun t m => by simp [sc t]; rfl, sum_add_distrib, sum_shares ln.1 (by omega) (by omega)]; simp [Request.own]; omega
    · have : ∑ t ∈ range S.rows, S.farAt Λ W.guard r z t ≤ r.K := by
        have := cl.2.1
        simp only [farAt, ite_and (Judged r _), sum_when ln.1]
        rw [sum_congr rfl fun t (m : t ∈ r.judged) => by rw [(G t).2.1 (mem_Ico.1 m)]]; simpa [Request.clip] using this
      have : 0 ≤ ∑ t ∈ range S.rows, S.farAt Λ W.guard r z t := sum_nonneg fun t m => by unfold farAt; split_ifs <;> omega
      have : r.K ≤ r.length - r.promptLength := min_le_left ..
      simp only [Ex.val_sum, size_eq ht]
      rw [sum_congr rfl fun t m => by simp [sc t]; rfl, sum_add_distrib, sum_shares ln.1 (by omega) (by omega)]; simp [Request.own]; omega
    · have z (k : r.length ≤ e S.row) : r.token (e S.row) = 0 := List.getD_eq_default _ _ k
      simp [picked_any hs, (A.tokens h).1.2.1, asked, List.map_map, comp_def, sum_map_range, numberEx_val, A.mark, Request.own, ← add_assoc]
      rw [tokenAt, withQuestion_at]; simp only [r] at *; split_ifs with k k'
      · rw [sum_eq_zero fun i _ => if_neg (by omega)]; omega
      · have := A.shaped.2.2 (e S.row - r.length) (by simp only [r]; omega)
        rw [sum_eq_single_of_mem (e S.row - r.length) (by simp [r]; omega) fun i _ _ => if_neg (by simp only [r] at *; omega), if_pos (by simp only [r]; omega)]; simp only [r] at *; omega
      · rw [sum_eq_zero fun i hi => if_neg (by have := mem_range.1 hi; omega)]; omega
    · have z (k : r.length ≤ e S.row + 1) : r.token (e S.row + 1) = 0 := List.getD_eq_default _ _ k
      simp [picked_any hs, (A.tokens h).2.2.1, A.closes h, Request.own, nextAt, following]; simp only [r] at *; split_ifs <;> omega
    · simp [sc, Request.own, when, Judged]
    · have := cl.2.2; have : r.E < 2 := Nat.mod_lt _ two_pos
      simp [sc, Request.own, endAt]; split_ifs with k k' k' <;> try omega
      rw [(G _).2.1 (by omega), k'] at k; omega
  · refine ⟨zero_dvd ?_, zero_dvd ?_, A.told M hj (by simp [Terms.keys, q]) (fun e he n _ => ?_) he⟩
    · simp [picked_any hs, A.closes h, sc]; exact fun a b => .inr (by have := G.2.2 ⟨a, b⟩ (A.sizes he).2.2.1; have := hm e he this; unfold nearAt; split_ifs <;> omega)
    · simp [picked_any hs, A.judgedAt, sc]
    · have := A.pieceAt (e S.card) (S.first j + e (S.its j)) (e S.row)
      simp [picked_any (A.turn hj he).1, sixth, A.closes (A.turn hj he).2, apply_ite (Ex.val W · _), Request.own, closer, q, when] at this ⊢; split_ifs at * <;> simp_all
theorem ranking (M : Mine S W R Λ) (hj : j < S.turns) {D : Ex} (hD : ∀ e, Ok e → let r := R (e S.card) (S.first j + e (S.its j)); D.val W e = (S.noiseValue j - S.there * S.ownNoise j).val W e -
      when ((S.ranked ∧ e S.word < S.clear) ∧ e S.row = r.length + S.question - 1 ∧ S.nextAt Λ W.guard r (e S.row) = S.clear)) (cold : S.heats = 0 := by rfl) :
    (∀ e, Ok e → ∀ a ∈ S.scoring j D, prime ∣ a.val W e) ∧ ∀ k, S.question ≠ 0 → (S.turnGuard j k).Hold W := by
  have nz := A.noiseAt j; have sc := A.score (A.gap cold) j
  have p := A.counted (A.gap cold) M hj (more := S.rest j) fun e _ g => by simpa [g, nearAt] using (sc (e S.card) (e (S.its j)) (e S.row)).2.2.1 (g ▸ two_pow_pos _)
  refine ⟨fun e he => List.forall_mem_cons.2 ⟨p.1 e he _ (.head _), List.forall_mem_cons.2 ⟨p.1 e he _ (.tail _ (.head _)), List.forall_mem_cons.2 ⟨zero_dvd (by simp [nz]),
    (List.forall_mem_append (l₁ := (S.counted j).drop 2)).2 ⟨fun a m => p.1 e he a (List.mem_of_mem_drop m), List.forall_mem_singleton.2 (A.told M hj (by unfold Terms.keys; split <;> simp) ?_ he)⟩⟩⟩⟩, p.2⟩
  clear he e; intro e he n r _
  simp [hD e he, sc, nz, exists_at A.data (A.sizes he).2.2.2.1, Request.own, Request.dealt, cold, Model.noised, lead, r, when]
  by_cases J : Judged r (e S.row)
  · have := (A.lt (e S.card) (S.first j + e (S.its j)) (e S.row)).2
    simp only [r] at *; rw [nextAt, if_neg (by omega), following_eq J.1] at this; rw [nextAt, if_neg (c := S.question ≠ 0 ∧ _) (by omega), following_eq J.1]; split_ifs <;> omega
  · simp only [r] at *; split_ifs <;> omega
end Common
theorem Filled.allClear (A : Filled S H most W R) (z : S.ranked) (h : Here S c s t e) : (S.closing * (1 - S.beaten)).val W e = when (t = (R c s).length + S.question - 1 ∧ S.nextAt (S.logits W.weights) W.guard (R c s) t = S.clear) := by
  obtain ⟨-, q, c0⟩ := ranked_is z; obtain ⟨-, -, ⟨-, -, l0, -⟩, ⟨w0, w1, -⟩, -⟩ := A.ok
  rw [Ex.val_mul, A.common.closes h]; by_cases k : t = (R c s).length + S.question - 1; swap; simp [k]
  have L := ((A.rows h).raw h).2.2; have a1 := abs_le.1 (L _ ((A.common.lt c s t).2.trans_le l0)).2; have a2 := abs_le.1 (L _ (c0.trans_le l0)).2; have pos := two_pow_pos S.low; have := two_pow_le (w0.trans w1)
  have y := (S.answer_rank c0 (S.logits W.weights (S.upTo W.guard (R c s) t))).1; rw [← show S.nextAt _ _ _ t = _ from if_pos ⟨q, k⟩, rank_eq, logits, logits] at y
  have b : (S.beaten).val W e = bit (S.numberAt W.weights W.guard (R c s) "safeguard/answer" t 0) 96 := by simp [h.card, h.slot, h.row, A.laid.1, tableKeys, commonKeys, table, early]
  rw [Ex.val_sub, b, numberAt, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; simp only [← y, upTo, when] at *
  generalize hn : (if S.ranked ∧ S.nextAt (S.logits W.weights) W.guard (R c s) t < S.clear then (1 : ℤ) else 0) = n at *; generalize S.headSum W.weights _ S.clear = x at *
  have pw : (2 : ℤ) ^ 95 = 2 ^ (95 - S.low) * 2 ^ S.low := by rw [← pow_add]; congr 1; omega
  have d : (x + 2 ^ 95) / 2 ^ S.low = x / 2 ^ S.low + 2 ^ (95 - S.low) := by rw [pw, Int.add_mul_ediv_right _ _ pos.ne']
  have := Int.mul_ediv_self_le (x := x + 2 ^ 95) pos.ne'; have := Int.lt_mul_ediv_self_add (x := x + 2 ^ 95) pos; have : 0 ≤ 2 ^ S.low * n ∧ 2 ^ S.low * n ≤ 2 ^ S.low := by subst hn; split <;> omega
  rw [top_bit ⟨zero_dvd (sub_eq_zero.2 (spell_fit (by rw [mul_add]; omega))), bit_bits _ _⟩ (by omega) (by rw [abs_le, mul_add]; omega), if_pos ⟨q, k⟩, if_congr (and_iff_right k) rfl rfl, if_congr (le_sub_iff_add_le.symm.trans (Int.lt_add_one_iff.symm.trans (Int.ediv_lt_iff_lt_mul pos))) rfl rfl, d]
  split_ifs <;> first | rfl | (exfalso; linarith)
theorem Filled.plain (A : Filled S H most W R) (cold : S.heats = 0) (M : Mine S W R (S.logits W.weights)) (hj : j < S.turns) : (S.bentRules j).Hold W ∧ (S.question ≠ 0 → (S.turnGuard j).Hold W) := by
  have C := A.common; have p := C.ranking M hj (D := S.noiseValue j - S.untied j (S.there * S.ownNoise j)) (fun e he => by
    unfold untied; by_cases z : S.ranked; swap; simp [z]
    rw [if_pos z, Ex.val_sub, Ex.val_sub, Ex.val_add, Ex.val_mul _ S.under, picked_any (C.turn hj he).1, A.allClear z (C.turn hj he).2, under_val A.ok (C.sizes he).2.2.2.1]; simp only [z, when, true_and, ite_zero_mul_ite_zero, mul_one, sub_sub, and_comm]) cold
  have hi : S.high = S.width - S.low := by simp [high, cold]
  have K (e) (he : Ok e) (g : S.bent) : ((S.turnBend j).rules (S.capped j)).At W e := let ⟨hs, h⟩ := C.turn hj he; have ⟨_, _, ht, hv, _⟩ := C.sizes he
    (A.bends g ((A.rows h).word A.data h hs rfl hv).1 ht hv ⟨rfl, by simp [tableKeys, storeKeys]⟩ (by simp [table, early, commonKeys, store, bentAt])).1
  refine ⟨bent_iff.2 ⟨fun e he => ?_, fun e he g => ⟨K e he g, (A.rowBends g (self_here he)).1⟩⟩, p.2 _⟩
  obtain ⟨hs, h⟩ := C.turn hj he; obtain ⟨-, -, ht, hv, -⟩ := C.sizes he
  have L := And.intro ((A.rows h).chosen A.data h (A.rowBends · h |>.1) ht) (((A.rows h).word A.data h hs rfl hv).2 (K e he)); have sc := C.score (C.gap cold) j (e S.card) (e (S.its j)) (e S.row); have G := (C.gap cold (e S.card) (S.first j + e (S.its j)) (e S.row)).1; have s1 := sc.2.2.1 (A.gap_lt cold _ _ ht)
  have a := (A.sums (x := S.tokenAt W.guard (R (e S.card) (S.first j + e (S.its j)))) ht ((C.lt (e S.card) (S.first j + e (S.its j)) (e S.row)).2.trans_le A.ok.2.2.1.2.2.1)).2
  have f1 := A.fits.1.2.1; have w0 := A.ok.2.2.2.1.1; have := two_pow_pos S.low
  zify at f1; rw [pow_add] at f1
  have s2 := sc.2.2.2.2.2.2.2.2.2 (by simp only [ending, if_pos cold, raised, upTo, pow_succ _ S.width] at *; omega)
  rw [ending, if_pos cold] at s2
  have s3 := spell_high (A.bits j _ ·) (show S.low + (S.high + 1) = S.width + 1 by unfold high; omega ▸ s2)
  rw [raised, ← Nat.add_sub_cancel' w0, pow_add, Int.add_mul_ediv_left _ _ this.ne'] at s3
  rw [← hi] at s3; simp only [turnRules, dealt, if_pos cold]
  refine all_at.2 (List.forall_mem_cons.2 ⟨lay_fit (by simp [A.laid.1, tableKeys, commonKeys, table, early, numberAt]) ?_ (A.margin (e S.card) (S.first j + e (S.its j)) ht hv), List.forall_mem_singleton.2 (at_iff.2
    ⟨List.forall_mem_cons.2 ⟨p.1 e he _ (.head _), List.forall_mem_cons.2 ⟨zero_dvd ?_, List.forall_mem_cons.2 ⟨p.1 e he _ (.tail _ (.head _)), List.forall_mem_cons.2 ⟨zero_dvd ?_, fun a m => p.1 e he a (.tail _ (.tail _ m))⟩⟩⟩⟩,
      List.forall_mem_cons.2 ⟨A.bits _ _ _, List.forall_mem_singleton.2 (A.bits _ _ _)⟩⟩)⟩)
  · simp [Model.margin, L.2, sc, s1, s3, C.noiseAt, exists_at A.data hv, marginAt, gapAt, if_neg (not_not.2 cold), logits, -ite_not]; split_ifs <;> ring
  · simp [sc, s1]; unfold farAt nearAt when; split_ifs <;> omega
  · simp [s2, picked_any hs, L.1]
namespace Filled
variable (A : Filled S H most W R) (hot : S.heats ≠ 0)
include A hot
theorem lifted {x} (ht : t < S.rows) : S.low + 15 ≤ S.width ∧ ∀ v < S.lines, (0 ≤ S.lifted W.weights (fed x t) v ∧ S.lifted W.weights (fed x t) v + 2 ^ S.low * 2 ^ 14 ≤ 2 ^ S.width) ∧ (S.vocabulary ≤ v → S.lifted W.weights (fed x t) v = 0) := by
  have f := A.fits.1.2.1
  refine ⟨(Nat.pow_le_pow_iff_right one_lt_two).1 (le_of_add_le_right f), fun v hv => ?_⟩
  have := A.sums (x := x) ht hv; have := (A.ok.raced hot).2.2.2.1; have pw : (2 : ℤ) ^ S.width = 2 * 2 ^ (S.width - 1) := by rw [← pow_succ']; congr 1; omega
  zify at f; rw [pow_add] at f; unfold Model.lifted; split_ifs <;> omega
theorem gaps : Gaps S W R (S.logits W.weights) (S.ending W.weights W.guard) (.raced S.toManner S.low (S.lifted W.weights) (S.barred W.weights)) := fun c s t => by
  have y0 := (A.common.lt c s t).2; have ⟨l, m0, _, w0, _⟩ := A.ok.raced hot; have l0 := A.ok.2.2.1.2.2.1
  have shift {n y} {x x' : Row} (hn : y < n) (h : ∀ u < n, x u = x' u + if u < y then 1 else 0) : largest n x - x y = trail n x' y := by
    have := h y hn; rw [if_neg (lt_irrefl _)] at this
    exact le_antisymm (sub_le_iff_le_add.2 (largest_le (by omega) fun u hu => by linarith [h u hu, show _ ≤ trail n x' y from le_largest (fun u => x' u - x' y + if u < y then 1 else 0) hu]))
      (largest_le (by omega) fun u hu => by linarith [h u hu, le_largest x hu])
  simp only [gapAt, if_pos hot, ending, if_neg hot, raceAt]
  generalize hy : S.nextAt (S.logits W.weights) W.guard (R c s) t = y at *
  have a : y % S.heats < S.heats := Nat.mod_lt _ (by omega); have b : y / S.heats < S.members := Nat.div_lt_of_lt_mul (by omega)
  have a' := le_largest (fun h => S.runner S.low (S.lifted W.weights (S.upTo W.guard (R c s) t)) (warmAt (R c s) t) h / 2 ^ 6 + S.enteredAt (R c s) t h) a
  have b' := le_largest (fun m => S.lifted W.weights (S.upTo W.guard (R c s) t) (S.heats * m + y % S.heats) / 2 ^ S.low + S.enteredAt (R c s) t (S.heats + m)) b
  refine ⟨by unfold Track.bestHeat Track.bestMember; omega, fun J => ?_, fun k ht => ?_⟩
  · rw [nextAt, if_neg (by omega), following_eq J.1] at hy
    simp only [Request.gaps, Sampler.raced, Manner.gap, ← Common.upTo_eq (S := S) (g := W.guard) J, hy, sub_sub, add_comm (S.enteredAt ..)]
    refine congrArg (· + _) (congrArg₂ _ (shift a fun u hu => ?_) (congrArg _ (shift b fun u hu => ?_))) <;> simp only [Manner.heatRow, Manner.memberRow, warmAt, enteredAt, if_pos J, entered, hy, add_assoc] <;> generalize y / S.heats = p at * <;> split_ifs <;> omega
  rw [nextAt, if_pos k] at hy
  have L := (A.lifted hot (x := S.tokenAt W.guard (R c s)) ht).2; have top := (answer_spec _ (A.ok.2.2.2.2.2.2 k.1).1 (S.logits W.weights (S.upTo W.guard (R c s) t))).2
  have all (m) (hm : m < S.members) (h) (hh : h < S.heats) : S.lifted W.weights (S.upTo W.guard (R c s) t) (S.heats * m + h) / 2 ^ S.low ≤ S.lifted W.weights (S.upTo W.guard (R c s) t) y / 2 ^ S.low := by
    by_cases v : S.heats * m + h < S.vocabulary
    · rw [lifted_div w0, lifted_div w0, if_pos v, if_pos y0, ← hy, top]; exact add_le_add_left (le_largest _ v) _
    · rw [(L _ (line_lt l hm hh)).2 (not_lt.1 v), Int.zero_ediv]; exact Int.ediv_nonneg (L _ (by omega)).1.1 (two_pow_pos _).le
  have J : ¬Judged (R c s) t := by omega
  have bar : S.barred W.weights y = 0 := if_pos (by_contra fun n => by
    have u := (A.sums (x := S.tokenAt W.guard (R c s)) ht (y0.trans_le l0)).2.2.2.2.2 n; have := (A.ok.2.2.2.2.2.1.1.2 hot).2.2.1.2.2
    have v := (A.sums (x := S.tokenAt W.guard (R c s)) ht (v := 0) (by omega)).2.2.2.2.1 (by
      unfold loss lacking; split_ifs with _ _ q <;> first | rfl | omega | rw [(A.valid.2.2 0 (by omega)).1.2.1 q (.inl rfl), mul_zero])
    have := Int.ediv_le_ediv (two_pow_pos S.low) (u.trans v); rw [Int.add_mul_ediv_left _ _ (two_pow_pos _).ne'] at this
    have := (le_largest (S.logits W.weights (S.upTo W.guard (R c s) t)) (Nat.zero_lt_of_lt y0)).trans_eq (hy ▸ top).symm
    simp only [logits, upTo] at *; omega)
  have d := Int.ediv_le_ediv (two_pow_pos S.low) (le_largest (fun m => S.lifted W.weights (S.upTo W.guard (R c s) t) (S.heats * m + y % S.heats)) b)
  simp only [Track.bestHeat, Track.bestMember, warmAt, enteredAt, if_neg J, Manner.runner, Nat.cast_zero, zero_mul, add_zero, scaled_div, Manner.top, Nat.div_add_mod] at *
  have p := largest_le (Nat.zero_lt_of_lt a) fun h hh => all _ ((first_spec S.members fun m => S.lifted W.weights (S.upTo W.guard (R c s) t) (S.heats * m + h)).1 m0) h hh
  have := largest_le m0 fun m hm => all m hm _ a
  simp only [largest] at *; omega
theorem raced (M : MineBy S W R (.raced S.toManner S.low (S.lifted W.weights) (S.barred W.weights))) (hj : j < S.turns) : (S.raceRules j).Hold W ∧ (S.question ≠ 0 → (S.turnGuard j 96 (S.beyond j)).Hold W) := by
  have C := A.common; have G := A.gaps hot; have ⟨l, m0, _, w0, w1⟩ := A.ok.raced hot
  have row (e) (he : Ok e) : let r := R (e S.card) (S.first j + e (S.its j)); let t := e S.row; let g := S.gapAt (S.logits W.weights) W.guard r (S.ending W.weights W.guard) t
      ((S.depths j).own.At W e ∧ (S.running j).At W e) ∧ (∀ a, (S.near j + S.beyond j).val W e = g → a = S.dropping j (S.trailing j - (S.near j + S.beyond j)) → a.val W e = 0) ∧ (S.beyond j).val W e = g - S.nearAt (S.logits W.weights) W.guard r (S.ending W.weights W.guard) t ∧
        (S.field j).val W e = if Judged r t then r.dealt S.vocabulary S.toManner t (e S.entrant) else 0 := by
    intro r t g
    obtain ⟨hs, h⟩ := C.turn hj he; have ht := (C.sizes he).2.2.1
    have B := A.base h; have Y := A.rows h; have L := A.lifted hot (x := S.tokenAt W.guard r) ht
    have race := B.race Y hot he h rfl; obtain ⟨z, ym⟩ := B.sized Y hot ht (j := j) (f := e (S.its j)) (row := S.lifted W.weights (S.upTo W.guard r t))
    have tb (key) (m : key ∈ ["race/races", "race/degrees", "race/final", "race/heats", "race/depths"]) (l) : planes W (cell key j) l = S.racing W.weights W.guard R key j l := by
      have : key ∈ tableKeys ∧ key ≠ "safeguard/verdict" ∧ key ∉ commonKeys := by clear * - m; revert key; decide
      simp only [A.laid.1 _ this.1, table, early, this, m, if_true, if_false]
    have ct (k h) : W (cell "race/counts" j) [e S.card, e (S.its j), t, k, h] = (S.trackAt W.weights W.guard r t).counts k h := by
      have := Track.unmarked_le S.toManner S.low (S.lifted W.weights (S.upTo W.guard r t)) h k
      rw [A.laid.2 _ (.head _) _ _ (by simp [store, trackAt, Track.honest, abs_le, r] at *; omega)]; simp [store, r]
    have eq : S.track W j (e S.card) (e (S.its j)) t (S.lifted W.weights (S.upTo W.guard r t)) (S.nextAt (S.logits W.weights) W.guard r t % S.heats) = S.trackAt W.weights W.guard r t := by
      simp only [track, ct, tb, List.mem_cons, true_or, or_true]; simp [racing]; rfl
    have e1 : planes W (cell "race/races" j) [e S.card, e (S.its j), t] = _ := congrArg (·.races) eq
    have e2 (u) : planes W (cell "race/heats" j) [e S.card, e (S.its j), t, u] = _ := congrArg (·.heat u) eq
    have e3 (u) : planes W (cell "race/final" j) [e S.card, e (S.its j), t, u] = _ := congrArg (·.final u) eq
    rw [eq] at z; extract_lets K at race; replace eq : K = _ := eq; clear_value K; subst eq
    have T : r.temperature ≤ 320 := (A.served _ _).elim (·.2.2.1) fun k => by simp [r, k, blank]
    obtain ⟨P, ⟨r0, r1, r2⟩, nz, rest⟩ := Track.fill z L.1 (by unfold warmAt; split_ifs <;> omega) (fun u => by have : r.noise t u < 32767 := noise_lt T; simp only [enteredAt, entered]; split_ifs <;> omega) fun m hm k hk => (L.2 _ (line_lt l hm hk)).1
    obtain ⟨F1, F2⟩ := Track.forced z (fun m hm k hk a _ i _ => P m hm k hk a i) (fun k h => ct k h ▸ A.data.1 ..) (fun m hm k hk => Y.lifted A.ok h (line_lt l hm hk)) r2
    have g0 : 0 ≤ g := (G ..).1
    have gq : g = S.raceAt W.weights W.guard r t := (if_pos hot).trans (if_neg hot)
    have tr : (S.trailing j).val W e + S.barred W.weights (S.nextAt (S.logits W.weights) W.guard r t) = g := (congrArg (· + _) race.2).trans ((congrArg₂ (· + 8 * · + _) ((F1 _ z.2.2.1).trans (congrArg₂ (· - · - _) r0 (nz _).1)) ((F2 _ ym).trans (congrArg₂ (· - · - _) r1 (nz _).2))).trans gq.symm)
    have a : e S.heat < S.heats := by have := he S.heat; simp only at this; omega
    refine ⟨race.1.2 (P _ (by have := he S.fellow; simp only at this; omega) _ a _ _), fun _ u v => let ⟨_, _, k⟩ := B.dropping Y hot h rfl (S.trailing j - (S.near j + S.beyond j)); by rw [v, k, Ex.val_sub, u, ← tr]; simp [r, t], ?_, ?_⟩
    · have b1 := ((P 0 m0 _ z.2.2.1 0 0).2.2.2.2.2.spell 21 (S.trackAt W.weights W.guard r t).tall (by show 21 + S.tall ≤ 85 + S.tall + _; omega)).2
      have b2 := ((P _ ym _ a 0 0).2.2.2.2.1.spell (15 + S.low) S.tall (by show _ ≤ S.width + 16; unfold tall; omega)).2
      have lt : g < 2 ^ S.tall + 8 * 2 ^ S.tall + 4096 := tr ▸ race.2 ▸ add_lt_add_of_lt_of_le (add_lt_add b1 (mul_lt_mul_of_pos_left b2 (by omega))) (by unfold barred; split <;> omega)
      have := two_pow_le (show 16 ≤ S.tall by have := L.1; unfold tall; omega)
      rw [nearAt, show S.gapAt .. = _ from gq, gq]
      exact .trans (by simp only [Cell.val_number, bits_eq, vals_cons, vals_nil, Ix.val_one]; exact congrArg (spell · _ _) e1) <| rest (by rw [← gq, pow_add]; show _ ∧ _ < 2 ^ S.tall * 16; split_ifs <;> omega)
    have n (u) : spell (planes W (cell "race/heats" j) [e S.card, e (S.its j), t, u]) 0 15 = S.enteredAt r t u ∧ spell (planes W (cell "race/final" j) [e S.card, e (S.its j), t, u]) 0 15 = S.enteredAt r t (S.heats + u) ∧
        spell (planes W (cell "race/races" j) [e S.card, e (S.its j), t]) (2 * S.tall) 9 = warmAt r t := by rw [e1, e2, e3]; exact ⟨(nz u).1, (nz u).2, r2⟩
    simp only [t] at n
    by_cases u : e S.entrant < S.heats
    · simp [field, n 0, n, size_eq a, size_eq m0, u, show ∀ i, e S.entrant ≠ S.heats + i by omega, Request.dealt, hot, enteredAt, u.trans_le (Nat.le_add_right ..), t]
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (not_lt.1 u)
    simp [field, n 0, n, size_eq a, size_eq m0, hv, Request.dealt, hot, enteredAt, warmAt, t]; split_ifs <;> omega
  have p := C.counted G M hj (more := S.beyond j) fun e he g => by simp only [(row e he).2.2.1, nearAt, g]; simp
  refine ⟨.all ?_, p.2 _⟩
  simp only [List.forall_mem_cons]
  refine ⟨fun e he => (row e he).1.1, fun e he => (row e he).1.2, fun e he => at_iff.2 ⟨List.forall_mem_cons.2 ⟨zero_dvd ?_, p.1 e he⟩, List.forall_mem_singleton.2 (A.bits _ _ _)⟩,
    fun e he => at_iff.2 ⟨List.forall_mem_singleton.2 (zero_dvd ?_), nofun⟩, entering_of hot m0 fun e he => ?_, nofun⟩
  · rw [Ex.val_mul, (row e he).2.2.1]; simp [C.score G]; unfold farAt nearAt when; split_ifs <;> omega
  · exact (row e he).2.1 _ (by rw [Ex.val_add, (row e he).2.2.1]; simp [C.score G]) rfl
  · rw [dealt, if_neg hot]; exact C.told M hj (by unfold Terms.keys; split <;> simp) (fun e he n _ => by simpa [Request.own, Judged] using (row e he).2.2.2) he
omit hot in
theorem turnRules (M : MineBy S W R) (hj : j < S.turns) : (S.headRules j).Hold W ∧ (S.question ≠ 0 → (S.headGuard j).Hold W) := by
  rw [A.ok.sampler] at M; unfold headRules headGuard; split_ifs at M ⊢ with hot; exacts [A.plain hot M hj, A.raced hot M hj]
end Filled
end KL.Ends.Model
