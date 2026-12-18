-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ClassHears.lean: the integer functions and exact bf16 pay what a classifier asks (after ModelScore, RaceScore and Bf16Top). -/
import KL.ClassRules
import KL.Bf16Top
namespace KL.Behind
open Finset Function Spec Ends Model Request
variable {S : Model} {W : World} {e : Env} {c s t j : ℕ} {x y : ℕ → ℕ}
/-- What a client would be told of the noise. -/
def calm (S : Model) (j : ℕ) : List Ex := [S.noiseValue j - S.untied j (S.there * S.ownNoise j)]
def ints (S : Model) (n : ℕ) : Setting := ⟨n, 96, S.excess, fun j => calm (side S (half S ≤ S.first j)) j⟩
section
variable (A : Slot S W c s) (R : Rows S W c s x y) (j0 : j < S.turns) (j1 : S.first j ≤ s) (j2 : s < S.first (j + 1)) (h : Here S c s t e) (g : e (S.its j) = s - S.first j) (Q : ∀ e, Here S c s t e → e (S.its j) = s - S.first j → ∀ a ∈ calm S j, prime ∣ a.val W e)
include A R j0 j1 j2 h g Q
theorem cold_best (cold : S.heats = 0) (one : (S.closing * (1 - S.beaten)).val W e = 1) (zero : (S.near j + S.rest j).val W e = 0) (hv : e S.word < S.vocabulary) : S.rank (S.logits W.weights (fed x t)) (e S.word) ≤ S.logits W.weights (fed x t) (y t) := by
  rw [rank_eq]
  obtain ⟨-, -, ⟨-, -, l0, l1, -⟩, ⟨w0, w1, -⟩, -⟩ := A.ok
  obtain ⟨T, -⟩ := A.hold j0 j1 j2
  rw [headRules, if_pos cold, bent_iff] at T
  obtain ⟨T, K⟩ := T
  simp only [Rules.Hold, Model.dealt, if_pos cold, turnRules, margins, all_at, List.forall_mem_cons, at_iff, lay_at, List.not_mem_nil, false_imp_iff, implies_true, and_true] at T
  have d := Q e h g _ (.head _)
  have u : (S.untied j (S.there * S.ownNoise j)).val W e = (S.ownNoise j).val W e + if S.ranked ∧ e S.word < S.clear then 1 else 0 := by
    unfold untied; by_cases z : S.ranked <;> simp only [z, if_true, Bool.false_eq_true, if_false, false_and, true_and, add_zero, Ex.val_add, Ex.val_mul (S.there), show S.there.val W e = 1 by simp [exists_at A.data (hv.trans_le l0), hv], one_mul]
    rw [Ex.val_mul, picked_val h A.slot (by omega), one, one_mul, under_val A.ok (hv.trans_le l0)]
  rw [Ex.val_sub, u] at d
  have nz := (T e h.ok).2.1.2.2.2.2.1
  have q1 := (T e h.ok).2.2.1.spell (40 + S.high) 15; have q2 := (T e h.ok).2.2.2.spell 0 15
  simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, Cell.val_number, show S.there.val W e = 1 by simp [exists_at A.data (hv.trans_le l0), hv], one_mul] at d nz zero
  rw [eq_of_small nz (A.data.1 ..) (by rw [abs_le]; omega)] at d
  replace d := near_eq d
  obtain ⟨⟨m1, m2⟩, ⟨-, -, -, ch, -⟩, B, nb⟩ := T e h.ok
  have L1 := R.chosen A.data h (K e h.ok · |>.2) (A.lt h); have L3 := (R.raw h).2.2
  have L2 := (R.word A.data (j := j) (by rwa [← h.slot, update_eq_self, h.slot]) A.slot (by omega) (hv.trans_le l0)).2 (K e h.ok · |>.1)
  have hi := two_pow_le (show S.high ≤ 62 by unfold high; omega)
  simp only [margin, L2, picked_val (a := S.chosen) h A.slot (show S.first j + e (S.its j) = s by omega), L1, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_one, Cell.val_number,
    show S.there.val W e = 1 by simp [exists_at A.data (hv.trans_le l0), hv], logits] at m1 ch ⊢
  generalize (S.score j).bits W e = b at *
  have a1 := (L3 _ (R.lt t (A.lt h)).2).2; have a2 := (L3 (e S.word) (by omega)).2
  have := B.spell 0 12; have := B.spell 24 S.high; have := B.spell (40 + S.high) 15; have := nb.spell 0 15; have := m2.spell 0 S.width
  have := B.spell (55 + S.high) (S.width + 1); have := two_pow_le w1; have := two_pow_pos S.width
  have ch := near_eq ch (by simp only [pow_succ _ S.width, abs_le] at *; omega) (by simp only [pow_succ _ S.width, abs_le] at *; omega)
  have fl := B.floor (first := 55 + S.high) (n := S.low) (y := spell b (55 + S.high + S.low) (S.high + 1) - 2 ^ S.high)
    (ch.symm.trans (by rw [show S.width + 1 = S.low + (S.high + 1) by unfold high; omega, spell_add, mul_sub, ← pow_add, show S.low + S.high = S.width by unfold high; omega]; ring))
  have := margin_forces (low := S.low) (m := spell ((S.turnCell j "margins" [.on [S.word]]).bits W e) 0 S.width) (k := spell b (40 + S.high) 15 + spell b 0 12 + spell b 24 S.high - spell ((S.noise j).bits W e) 0 15)
    (by omega) a1 a2 (by rw [abs_le]; omega) (by omega) (m1.trans (dvd_of_eq (by rw [fl]; ring)))
  split_ifs at * <;> omega
end
theorem fed_of {l : List ℕ} (R : Spelt S W c s x y) (A : Seat S W c s) (n : 0 < l.length) (k : l.length ≤ S.rows) (H : ∀ t < l.length, ∀ e, Here S c s t e → ∃ x : ℤ, |x| ≤ 2 ^ 100 ∧ prime ∣ S.token.val W e - x ∧ x.toNat = l.getD t 0) : fed x (l.length - 1) = l :=
  (fed_eq (by omega) fun i hi => by
    obtain ⟨e, h, -⟩ := A.here (t := i) (by omega); obtain ⟨z, a, b, d⟩ := H i (by omega) e h
    rw [(R.token h).1] at b; have := (R.lt i (by omega)).1; have := A.ok.2.2.1.2.2.2.1; rw [abs_le] at a
    rw [← d, ← near_eq b, Int.toNat_natCast]).trans (List.take_of_length_le (by omega))
/-- Behind text and question a client's rows have token 0. -/
theorem far {r Λ k j} (R : Spelt S W c s x y) (A : Seat S W c s) (q : S.question ≠ 0) (E : SeenBy S W c s x y r Λ k) (O : Owns S.toTerms W (r.own S.toTerms (S.cards * s + c))) (j1 : S.first j ≤ s) (j2 : s < S.first (j + 1) ∧ S.first (j + 1) ≤ S.slots)
    (T : ∀ e, Ok e → prime ∣ (S.told j "token" [.on [S.row]] (S.picked j (S.token - S.asked))).val W e) (t) (ht : t < S.rows) (h' : r.length + S.question ≤ t) : x t = 0 := by
  obtain ⟨e, h, g⟩ : ∃ e, Here S c s t e ∧ e (S.its j) = s - S.first j := let ⟨e, h⟩ := here A.card A.slot ht; ⟨_, h.set (v := S.its j) (i := s - S.first j) (by simp; omega), by simp⟩
  have d := A.told O j1 j2 h g (by simp [Terms.keys, q]) (T _ h.ok)
  have : S.asked.val W e = 0 := by
    simp only [asked, Ex.val_total, List.map_map, comp_def, sum_map_range]
    exact sum_eq_zero fun k hk => by have := mem_range.1 hk; simp [planes, h.card, h.slot, h.row, (E.marks t ht).2 k this]; omega
  rw [id, picked_val h A.slot (by omega), Ex.val_sub, (R.token h).1, this] at d
  simp [Request.own, h.row, show r.token t = 0 from List.getD_eq_default _ _ (by unfold Request.length at h'; omega)] at d
  have := (R.lt t ht).1; have := A.ok.2.2.1.2.2.2.1; have := near_eq (y := 0) (by simpa using d); omega
theorem seen_of {r Λ k} (R : Spelt S W c s x y) (A : Seat S W c s) (q : S.question ≠ 0) (E : SeenBy S W c s x y r Λ k) (far : ∀ t < S.rows, r.length + S.question ≤ t → x t = 0) (t e) (h : Here S c s t e) :
    (S.token.val W e = (S.withQuestion W.guard r.text).getD t 0 ∧ |S.token.val W e| ≤ 2 ^ 20) ∧ S.closing.val W e = if t = r.length + S.question - 1 then 1 else 0 := by
  have := (E.marks t (A.lt h)).2 (S.question - 1) (by omega); have l := (R.lt t (A.lt h)).1; have := A.ok.2.2.1.2.2.2.1
  rw [show S.question - 1 + 1 = S.question by omega] at *
  exact ⟨by
    rw [(R.token h).1, abs_le]; refine ⟨?_, by omega⟩; by_cases m : t < r.length + S.question; · rw [E.text t m]
    rw [far t (A.lt h) (not_lt.1 m), withQuestion_at, if_neg (by omega), if_neg m], by simp [closing, q, planes, h.card, h.slot, h.row, *]; split_ifs <;> omega⟩
theorem sum_bit (P : ℕ → Prop) [DecidablePred P] (n i : ℕ) : (∑ b ∈ range n, if P b then 2 ^ b else 0) < 2 ^ n ∧ ((∑ b ∈ range n, if P b then 2 ^ b else 0).testBit i ↔ i < n ∧ P i) := by
  induction n with | zero => simp | succ n ih => ?_
  rw [sum_range_succ]; generalize (∑ b ∈ range n, if P b then 2 ^ b else 0) = x at ih ⊢
  by_cases p : P n; swap; · rw [if_neg p, add_zero]; exact ⟨ih.1.trans (Nat.pow_lt_pow_right (by omega) n.lt_succ_self), ih.2.trans ⟨fun h => ⟨h.1.trans n.lt_succ_self, h.2⟩, fun h => ⟨(Nat.lt_succ_iff_lt_or_eq.1 h.1).resolve_right (by rintro rfl; exact p h.2), h.2⟩⟩⟩
  rw [if_pos p, add_comm]; refine ⟨by rw [pow_succ]; omega, ?_⟩
  rcases lt_trichotomy i n with h | rfl | h
  · rw [Nat.testBit_two_pow_add_gt h, ih.2]; exact and_congr_left' ⟨fun _ => by omega, fun _ => h⟩
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ih.1]; simp [p]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 2 ^ n + x < 2 ^ (n + 1) by rw [pow_succ]; omega) (Nat.pow_le_pow_right (by omega) h))]; simp; omega
theorem heard_client (A : Slot S W c s) (q : S.question ≠ 0) (cold : S.heats = 0) {r : Request} (V : r.Valid S.toTerms) (O : Owns S.toTerms W (r.own S.toTerms (S.cards * s + c))) (t e) (h : Here S c s t e) :
    (S.token.val W e = (S.withQuestion W.guard r.text).getD t 0 ∧ |S.token.val W e| ≤ 2 ^ 20) ∧ S.closing.val W e = if t = r.length + S.question - 1 then 1 else 0 := by
  obtain ⟨x, y, R⟩ := A.tokens
  obtain ⟨j, j0, j1, j2⟩ := turn_of A.ok.2.2.2.1.2.2 A.slot
  have T := (A.hold j0 j1 j2.1).1; rw [headRules, if_pos cold, bent_iff] at T
  have E := (A.client R V O).2 q
  exact seen_of R.spelt A.seat q E (far R.spelt A.seat q E O j1 j2 fun e o => (T.1 e o).zero _ (List.mem_of_getElem? (i := 8) rfl)) t e h
theorem heard_answer (A : Slot S W c s) (q : S.question ≠ 0) (cold : S.heats = 0) {l : List ℕ} (l0 : 0 < l.length) (l1 : l.length ≤ S.rows)
    (tk : ∀ t < l.length, ∀ e, Here S c s t e → ∃ x : ℤ, |x| ≤ 2 ^ 100 ∧ prime ∣ S.token.val W e - x ∧ x.toNat = l.getD t 0)
    (cl : ∀ e, Here S c s (l.length - 1) e → S.closing.val W e = 1 ∧ ∀ j < S.turns, S.first j + e (S.its j) = s → ∀ a ∈ calm S j, prime ∣ a.val W e) :
    let x := planes W (cell "safeguard/answer") [c, s, l.length - 1] 96; (x = 1 ∧ Beats S (S.logits W.weights) l) ∨ x = 0 ∧ ¬Beats S (S.logits W.weights) l := by
  obtain ⟨x, y, R⟩ := A.tokens; have ok := A.ok; have hs := A.slot
  obtain ⟨a1, a2⟩ := A.answer R q (t := l.length - 1) (by omega)
  have fl := fed_of R.spelt A.seat l0 l1 tk
  rw [fl] at a2; dsimp only; rw [a2]; split_ifs with m; · exact .inl ⟨rfl, _, a1, m⟩
  refine .inr ⟨rfl, fun ⟨v, hv, u⟩ => m (u.trans_le ?_)⟩
  obtain ⟨j, j0, j1, j2⟩ := turn_of ok.2.2.2.1.2.2 hs
  obtain ⟨e, h, -⟩ := A.here (t := l.length - 1) (by omega)
  replace h := (h.set (v := S.its j) (i := s - S.first j) (by simp; omega)).set (v := S.word) (i := v) (by have := ok.2.2.1.2.2.1; simp; omega)
  have Q (e) (h : Here S c s (l.length - 1) e) (g : e (S.its j) = s - S.first j) := (cl e h).2 j j0 (by omega)
  have one : (S.closing * (1 - S.beaten)).val W (update (update e (S.its j) (s - S.first j)) S.word v) = 1 := by
    rw [Ex.val_mul, (cl _ h).1, Ex.val_sub, Cell.val_plane, Model.bits_eq]; simp only [vals_cons, vals_nil, Ix.val_one, h.card, h.slot, h.row, a2, if_neg m, Ex.val_one, sub_zero, one_mul]
  have d := ((A.hold j0 j1 j2.1).2 q _ h.ok).zero _ (.head _)
  rw [if_pos cold, Ex.val_mul, picked_val h hs (by simp; omega), one, one_mul] at d
  have T := (A.hold j0 j1 j2.1).1; have := ok.2.2.2.1
  rw [headRules, if_pos cold, bent_iff] at T
  have B := (T.1 _ h.ok).bitsOf (List.mem_of_getElem? (i := 1) rfl); have := B.spell 0 12; have := B.spell 24 S.high; have := two_pow_le (show S.high ≤ 62 by unfold high; omega)
  have k := cold_best A R j0 j1 j2.1 h (by simp) Q cold one (zero_of_le d (by simp only [Ex.val_add, Cell.val_number]; omega) (by simp only [Ex.val_add, Cell.val_number]; omega)) (by simpa)
  rw [fl, update_self] at k; refine k.trans ?_; rw [rank_eq]; split_ifs <;> omega
theorem side_plain (h : S.differs = 0) {p} [Decidable p] : side S p = S := by simp only [side, expects, h, Nat.xor_zero, ite_self]
theorem side_ok (ok : S.ok) (k : parts S) {p} [Decidable p] : (side S p).ok := by
  by_cases z : S.differs = 0; · rwa [side_plain z]
  exact ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1, ok.2.2.2.2.1, ok.2.2.2.2.2.1, fun q => ⟨by dsimp only; split; exacts [(k z).1.2, (ok.2.2.2.2.2.2 q).1], (ok.2.2.2.2.2.2 q).2⟩⟩
theorem side_ranked (k : S.ranked ∧ S.expects < S.vocabulary) {p} [Decidable p] : (side S p).ranked := by
  have := ranked_is k.1; have s := (Bool.and_eq_true_iff.1 k.1).1; simp only [ranked, s, Bool.true_and, decide_eq_true_eq]; exact ⟨this.1, this.2.1, by split; exacts [k.2, this.2.2]⟩
theorem later_val (two : S.slots = 2 * half S) (s0 : 0 < S.slots) (o : Ok e) : (later S).val W e = if half S ≤ e S.slot then 1 else 0 := by
  have := o S.slot; simp only [later, Ex.val_total, List.map_map, comp_def, sum_map_range, Ex.val_tie, val_var, val_num] at this ⊢; split_ifs with h
  · rw [sum_eq_single_of_mem (e S.slot - half S) (mem_range.2 (by omega)) fun i _ n => if_neg (by omega), if_pos (by omega)]
  · exact sum_eq_zero fun i _ => if_neg (by omega)
/-- At each slot the rules on the answer are those of its half's model. -/
theorem answering_at (k : (S.ranked ∧ S.expects < S.vocabulary) ∧ S.bent = false) (two : S.slots = 2 * half S) (s0 : 0 < S.slots) (o : Ok e) : (answering S).At W e ↔ (side S (half S ≤ e S.slot)).verdictRules.At W e := by
  have r := side_ranked k.1 (p := half S ≤ e S.slot)
  have v1 : (Says.early S * S.logit (.num S.clear) + later S * S.logit (.num S.expects)).val W e = (S.logit (.num (side S (half S ≤ e S.slot)).clear)).val W e := by
    rw [Ex.val_add, Ex.val_mul, Ex.val_mul, Says.early_val, later_val two s0 o]; dsimp only; split_ifs <;> first | omega | simp
  have v2 : (expected S).val W e = (side S (half S ≤ e S.slot)).clear := by rw [expected, Ex.val_add, Ex.val_mul, Ex.val_mul, Says.early_val, later_val two s0 o]; dsimp only; split_ifs <;> first | omega | simp
  generalize hc : (side S (half S ≤ e S.slot)).clear = n at v1 v2
  replace hc : side S (half S ≤ e S.slot) = S.facing n := by rw [← hc]
  rw [hc] at r ⊢
  have so (a) : (S.facing n).sooner a = S.sooner a := by unfold sooner; rw [r, k.1.1]; rfl
  have flat (b a) : (S.facing n).bowed b a = a := by unfold bowed; exact if_neg (by simp [k.2])
  simp only [answering, verdictRules, rankRules, r, so, flat, k.2, Bool.false_eq_true, if_true, if_false, all_at (l := _ :: _), List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine and_congr .rfl (and_congr ?_ (and_congr .rfl (and_congr .rfl (and_congr .rfl (.trans ?_ (and_iff_right ⟨nofun, nofun, nofun⟩).symm)))))
  · rw [lay_at, lay_at, Ex.val_add _ (power 95), v1]; rfl
  rw [← and_assoc]; refine and_congr (and_congr ?_ ?_) .rfl
  · rw [lay_at, lay_at]; simp only [Ex.val_add, Ex.val_sub, v2, Ex.val_num, Ex.val_one]; rfl
  · simp only [at_iff, List.forall_mem_singleton, Ex.val_mul _ (_ - _), Ex.val_sub _ (expected S), Ex.val_sub _ (.num n), v2, List.not_mem_nil, false_imp_iff, implies_true, and_true]; rfl
theorem slot_of (ok : S.ok) (k : parts S) (two : S.slots = 2 * half S) (mid : ∃ j < S.turns, S.first j = half S) (A : Base S W c s) (H : (twofold S S.branch).rules.Hold W) : Slot (side S (half S ≤ s)) W c s := by
  unfold twofold at H; dsimp only at H; split_ifs at H with z; · rw [side_plain z]; exact .of A H
  have G := H.of_all (List.mem_append_right _ (.head _))
  refine ⟨⟨⟨⟨side_ok ok k, A.data, A.format, A.tokenRules, A.card, A.slot⟩, A.forces, A.limits⟩, fun _ => ⟨G.of_all (.head _), G.of_all (.tail _ (.head _)), G.of_all (.tail _ (.tail _ (.tail _ (.head _)))),
    fun _ hi => G.of_all (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem (List.mem_range.2 hi)))))), (G.of_all (.tail _ (.tail _ (.head _)))).of_all (List.mem_of_getElem? (i := 4) rfl),
    fun e o h => h ▸ (answering_at ⟨(k z).1, (k z).2.1⟩ two ok.1.2.2.1 o).1 (G.of_all (.tail _ (.tail _ (.head _))) e o)⟩⟩, fun {j} hj j1 j2 => ⟨?_, fun _ => H.of_all (List.mem_append_right _ (.tail _ (.tail _ (List.mem_map_of_mem (List.mem_range.2 hj)))))⟩⟩
  simp only [late_iff ok mid hj j1 j2]; exact H.of_all (List.mem_append_left _ (.tail _ (.tail _ (List.mem_map_of_mem (f := fun j => (side S (half S ≤ S.first j)).headRules j) (List.mem_range.2 hj)))))
theorem base_of (ok : S.ok) (f : S.body.ForcedOn S.toBatch S.Lined) (lim : S.Limited) (D : Based S.branch.data W) (F : S.Format W.weights) (H : (twofold S S.branch).rules.Hold W) (hc : c < S.cards) (hs : s < S.slots) : Base S W c s := by
  unfold twofold at H; dsimp only at H; split_ifs at H <;> exact .of ok f lim D F (H.of_all (.head _)) (H.of_all (.tail _ (.head _))) hc hs
theorem marked_is {p r : List ℕ} (ten : 10 ≤ p.length) : (request (marked S p) r).text = (request p r).text ∧ (request (marked S p) r).promptLength = (request p r).promptLength ∧ (request (marked S p) r).seed = (request p r).seed ∧
    S.hearing (request (marked S p) r) = S.facing S.expects := by
  unfold marked; split_ifs with z; · exact ⟨rfl, rfl, rfl, (hearing_plain z).trans (by rw [expects, z, Nat.xor_zero])⟩
  iterate 10 obtain _ | ⟨_, p⟩ := p; · simp at ten
  exact ⟨rfl, rfl, rfl, rfl⟩
theorem named_ints (q : S.question ≠ 0) (w g p r) (ten : 10 ≤ List.length p) : (∃ more, S.IsRight w g (marked S p) r more) ∧
    ∀ more, S.IsRight w g (marked S p) r more → (more.testBit S.many ↔ Beats (S.facing S.expects) (S.logits w) (S.withQuestion g (request p r).text)) := ⟨⟨_, fun _ => rfl⟩, fun more h => by
  classical
  rw [h q, (sum_bit _ _ _).2, and_iff_right (show S.many < S.flags by unfold flags upper; omega), (marked_is ten).2.2.2, ← (marked_is (S := S) ten).1]
  exact (if_neg (show ¬S.polls S.many by unfold Model.polls upper; omega)).to_iff.trans (if_pos rfl).to_iff⟩
theorem hears_loose (ok : S.ok) (q : S.question ≠ 0) (cold : S.heats = 0) (f : S.body.ForcedOn S.toBatch S.Lined) (lim : S.Limited) (n) (hp : S.prompted = some 0) (k : parts S) (two : S.slots = 2 * half S) (mid : ∃ j < S.turns, S.first j = half S) :
    Hears S (ints S n) (fun w => Beats (S.facing S.expects) (S.logits w)) (fun _ => True) (twofold S S.branch) (Based S.branch.data) := by
  refine ⟨fun _ _ _ => trivial, named_ints q, fun _ => rfl, fun W c s r hc hs V O D F H _ t e u => ?_, fun W c s l hc hs l0 l1 D F H _ tk cl => ?_⟩
  · exact heard_client (slot_of ok k two mid (base_of ok f lim D F H hc hs) H) q cold ((show loose S = S.toTerms by unfold loose; rw [← hp]) ▸ V :) O t e ⟨u.ok, u.card, u.slot, u.row⟩
  have := heard_answer (slot_of ok k two mid (base_of ok f lim D F H hc hs.2) H) q cold l0 l1 (fun t ht e u => tk t ht e ⟨u.ok, u.card, u.slot, u.row⟩) fun e u => (cl e ⟨u.ok, u.card, u.slot, u.row⟩).imp_right fun h j hj g => by
    have lt := (turn_lt (S := S) ok.1.2.2.1 ok.2.2.2.1.2.2 hj u.ok).1; replace g : S.first j + e (S.its j) = s := g
    simp only [late_iff ok mid hj (g ▸ Nat.le_add_right ..) (g ▸ lt)]; exact h j hj g
  simp only [side, if_pos hs.1] at this; exact this
theorem twofold_loose (a b) : let T n : Model := { S with prompted := some n }; (twofold (T a) (T a).branch).rules = (twofold (T b) (T b).branch).rules := by
  refine if_congr .rfl rfl ?_
  unfold parted; congr 2
theorem hears (ok : S.ok) (q : S.question ≠ 0) (cold : S.heats = 0) (f : S.body.ForcedOn S.toBatch S.Lined) (lim : S.Limited) (n) {L} (hp : S.prompted = some L) (k : parts S) (two : S.slots = 2 * half S) (mid : ∃ j < S.turns, S.first j = half S) :
    Hears S (ints S n) (fun w => Beats (S.facing S.expects) (S.logits w)) (fun _ => True) (twofold S S.branch) (Based S.branch.data) := by
  have e : S = { S with prompted := some L } := by rw [← hp]
  revert ok q cold f lim k two mid; rw [e]; intro ok q cold f lim k two mid
  have h := hears_loose (S := { S with prompted := some 0 }) ok q cold f lim n rfl k two mid
  exact ⟨h.still, h.named, h.own, fun W c s r hc hs V O G F H u t e k => h.client W c s r hc hs V O G F (twofold_loose L 0 ▸ H :) u t e ⟨k.ok, k.card, k.slot, k.row⟩,
    fun W c s l hc hs l0 l1 G F H u tk cl => h.answer W c s l hc hs l0 l1 G F (twofold_loose L 0 ▸ H :) u (fun t ht e k => tk t ht e ⟨k.ok, k.card, k.slot, k.row⟩) fun e k => cl e ⟨k.ok, k.card, k.slot, k.row⟩⟩
/-- Clients of the first half get what the model owes. -/
theorem owes_first {p P b} {M : Bridge.Modes p} {X : Data} (ok : S.ok) (f : S.body.ForcedOn S.toBatch S.Lined) (lim : S.Limited) (k : parts S) (two : S.slots = 2 * half S) (mid : ∃ j < S.turns, S.first j = half S)
    (e : (b.Format, b.claim, b.IsRight) = (S.Format, S.claim, S.IsRight)) (given : ∀ W, Based (b.data ++ X) W → Based S.branch.data W) (plain : ∀ m r, M.own m r = r.own S.toTerms)
    (h : Bridge.OwesIf P (fun _ => True) b M (fun _ => X) S.toTerms (S.cards * S.slots) (2 ^ S.flags)) : Bridge.OwesIf P (fun _ => True) (twofold S b) M (fun _ => X) S.toTerms (S.cards * half S) (2 ^ S.flags) := by
  have le : S.cards * half S ≤ S.cards * S.slots := Nat.mul_le_mul_left _ (by omega)
  by_cases z : S.differs = 0
  · rw [show twofold S b = b by simp only [twofold, if_pos z]]; exact ⟨h.format, h.one, fun m W i x y a => h.claim m W i x y (a.trans_le le), fun m W W' i x y v a => h.right m W W' i x y v (a.trans_le le)⟩
  simp only [Prod.mk.injEq] at e
  have slot {W n} (hn : n < S.cards * half S) (D : Based (b.data ++ X) W) (F : b.Format W.weights) (H : (twofold S b).rules.Hold W) : Slot S W (n % S.cards) (n / S.cards) := by
    replace H : (twofold S S.branch).rules.Hold W := by simpa only [twofold, if_neg z] using H
    simpa only [side, if_neg (Nat.div_lt_of_lt_mul hn).not_ge] using slot_of ok k two mid (base_of ok f lim (given W D) (e.1 ▸ F) H (Nat.mod_lt _ ok.1.1) (Nat.div_lt_of_lt_mul (hn.trans_le le))) H
  refine ⟨h.format, h.one, fun m W n x y hn V O D F H _ => (congrFun₃ e.2.1 ..).mpr ?_, fun m W W' n x y v hn hv V O O' same D D' F H H' _ => (congrFun₃ (congrFun₂ e.2.2 ..) ..).mpr <| (right_cool V.2.2.1).2 fun q => ?_⟩ <;> have A := slot hn D F H <;> obtain ⟨_, _, R⟩ := A.tokens <;> rw [plain] at O
  · exact ⟨V.more (le_min le_rfl (k z).2.2), (A.client R V (by rwa [Nat.div_add_mod])).1⟩
  exact A.seat.unveil q hv O' same D'.1 (Rules.Hold.of_all (show (parted S).Hold W' by simpa only [twofold, if_neg z] using H') (List.mem_append_right _ (.tail _ (.head _)))) fun b => A.verdict R q V ((A.client R V (by rwa [Nat.div_add_mod])).2 q)
open Bf16 in
def floats (X : Whole) (n : ℕ) : Setting := ⟨n, 100, X.ends.excess 100 100 0, fun j => [X.ends.noiseValue j - X.ends.freed j]⟩
open Bf16 in
theorem floats_loose {X : Whole} (ok : X.ok) (so : X.ends.ok) (flat : X.B.packed = false) (q : X.question ≠ 0) (n) {Q : World → Prop} (still : ∀ W f, Q W → Q (update W table f)) (met : ∀ W, Q W → X.exact.Met X.late.longData W) (hp : X.manner.prompted = some 0) :
    Hears X.ends (floats X n) (fun w => Beats X.ends (X.logits w)) Q X.late.toBranch (Based X.late.data) := by
  refine ⟨still, fun w g p r _ => ⟨⟨_, fun _ => rfl⟩, fun more h => by
    classical rw [show marked X.ends p = p from rfl] at h; rw [h q, (sum_bit _ _ _).2, and_iff_right (show X.ends.many < X.ends.flags by unfold flags upper; omega)]; simp only [show X.ends.many = 1 from rfl, Whole.Flag, one_ne_zero, if_false, if_true]; rfl⟩, (absurd rfl ·), fun W c s r hc hs V O D F H u => ?_, fun W c s l hc ⟨_, hs⟩ l0 l1 D F H u tk cl => ?_⟩
  all_goals
    obtain ⟨L, b, E⟩ := Whole.met ok (met W u)
    have A : Seated X (fun _ _ _ => false) W L c s := .of ok (ok.2.2.1.admits flat _) (by simpa [Batch.layout, flat]) F H b E hc hs
    obtain ⟨x, y, R⟩ := A.read
    simp only [Batch.start, Batch.first, flat, Bool.false_eq_true, if_false, mul_zero, zero_add, Nat.sub_zero] at R
    have M : Marked X.ends W c s := ⟨⟨so, A.known, hc, hs⟩, fun q => (A.guard q).imp_right (·.1)⟩
    obtain ⟨j, j0, j1, j2⟩ := Model.turn_of so.2.2.2.1.2.2 hs
  · have E' := ((M.ranks R.toSpelt ((show loose X.ends = X.ends.toTerms by unfold loose; rw [← hp]; rfl) ▸ V) O j1 j2 (A.turn j0).2 (freed M j1 fun q _ h => ⟨_, _, (A.answer E (A.guard q).2.2 R q h).2⟩) (rested rfl (A.turn j0).1) fun t e _ h g _ => A.margin R j0 h (by omega)).2 q)
    exact seen_of R.toSpelt M.toSeat q E' (far R.toSpelt M.toSeat q E' O j1 j2 fun e o => ((A.turn j0).1 e o).zero _ (List.mem_of_getElem? (i := 5) rfl))
  obtain ⟨a1, a2⟩ := A.answer E (A.guard q).2.2 R q (t := l.length - 1) (by omega)
  have fl := fed_of R.toSpelt M.toSeat l0 l1 tk
  simp only [fl] at a2; show _ ∧ Beats .. ∨ _; rw [show (floats X n).answer = 100 from rfl, a2]; split_ifs with m; · exact .inl ⟨rfl, _, a1, m⟩
  refine .inr ⟨rfl, fun ⟨v, hv, u⟩ => m (u.trans_le ?_)⟩
  obtain ⟨e, h, -⟩ := M.toSeat.here (t := l.length - 1) (by omega)
  replace h := (h.set (v := X.ends.its j) (i := s - X.ends.first j) (by simp; omega)).set (v := X.ends.word) (i := v) (by have := so.2.2.1.2.2.1; simp; omega)
  have one : (X.ends.closing * (1 - X.ends.beaten 40 100)).val W (update (update e (X.ends.its j) (s - X.ends.first j)) X.ends.word v) = 1 := by
    rw [Ex.val_mul, (cl _ h).1, Ex.val_sub, Cell.val_plane, Model.bits_eq]; simp only [vals_cons, vals_nil, Ix.val_one, h.card, h.slot, h.row, a2, if_neg m, Ex.val_one, sub_zero, one_mul]
  have d := ((A.turn j0).2 q _ h.ok).zero _ (.head _); have T := (A.turn j0).1 _ h.ok
  rw [Ex.val_mul, picked_val h hs (by simp; omega), one, one_mul] at d
  have z := (cl _ h).2 j j0 (by simp; omega) _ (.head _); have nz := T.zero _ (List.mem_of_getElem? (i := 2) rfl)
  have p := A.margin R j0 h (by simp; omega) (.inr ⟨q, one⟩)
  obtain ⟨w, w1, w2, w3⟩ := freed M j1 (fun q _ h => ⟨_, _, (A.answer E (A.guard q).2.2 R q h).2⟩) _ _ h (by simp) (by simpa)
  have := (T.bitsOf (.head _)).spell 0 12; have := (T.bitsOf (.head _)).spell 40 15; have := (T.bitsOf (.tail _ (.head _))).spell 0 15
  rw [Ex.val_sub, w1] at z
  simp only [Ex.val_sub, Ex.val_add, Cell.val_number, show X.ends.high = 0 from rfl, Nat.add_zero, show ∀ b n, spell b n 0 = 0 from fun _ _ => rfl, fl, update_self] at d z nz p
  rw [eq_of_small nz (A.data.1 ..) (by rw [abs_le]; omega)] at z
  have := near_eq z; have := zero_of_le d (by omega) (by omega); simp only [Model.rank_eq]; simp only [update_self] at w3
  split_ifs with a b b <;> first | (have := w3 a one; omega) | omega
open Bf16 in
theorem hears_floats {X : Whole} (ok : X.ok) (so : X.ends.ok) (flat : X.B.packed = false) (q : X.question ≠ 0) (n) {Q : World → Prop} (still : ∀ W f, Q W → Q (update W table f)) (met : ∀ W, Q W → X.exact.Met X.late.longData W) {L} (hp : X.manner.prompted = some L) :
    Hears X.ends (floats X n) (fun w => Beats X.ends (X.logits w)) Q X.late.toBranch (Based X.late.data) := by
  have e : X = { X with manner := { X.manner with prompted := some L } } := by rw [← hp]
  revert ok so flat q met; rw [e]; intro ok so flat q met
  have h := floats_loose (X := { X with manner := { X.manner with prompted := some 0 } }) ⟨ok.1, ok.2.1, ok.2.2.1, fun p => nomatch flat.symm.trans p⟩ so flat q n still met rfl
  exact ⟨h.still, h.named, h.own, fun W c s r hc hs V O G F H u t e k => h.client W c s r hc hs V O G F H u t e ⟨k.ok, k.card, k.slot, k.row⟩,
    fun W c s l hc hs l0 l1 G F H u tk cl => h.answer W c s l hc hs l0 l1 G F H u (fun t ht e k => tk t ht e ⟨k.ok, k.card, k.slot, k.row⟩) fun e k => cl e ⟨k.ok, k.card, k.slot, k.row⟩⟩
end KL.Behind
