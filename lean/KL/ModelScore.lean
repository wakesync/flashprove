-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ModelScore.lean: the rules force the score that a client is told. -/
import KL.ModelRows
namespace KL.Ends.Model
open Finset Function Spec Request
variable {S : Model} {W : World} {e : Env} {c s t j : ℕ} {x y : ℕ → ℕ} {r : Request}

theorem margin_forces {low : ℕ} {a b k m : ℤ} (hl : low ≤ 62) (ha : |a| ≤ 2 ^ 62) (hb : |b| ≤ 2 ^ 62) (hk : |k| ≤ 2 ^ 63) (hm : 0 ≤ m ∧ m ≤ 2 ^ 62)
    (h : prime ∣ m - (2 ^ low * (a / 2 ^ low + k + 1) - 1 - b)) : b / 2 ^ low ≤ a / 2 ^ low + k := by
  have pos := two_pow_pos low; have h1 := two_pow_le hl
  have m1 := Int.emod_nonneg a pos.ne'; have m2 := Int.emod_lt_of_pos a pos; have d := Int.mul_ediv_add_emod a (2 ^ low)
  have := abs_le.1 (abs_mul_le ((abs_of_pos pos).trans_le h1) hk)
  rw [abs_le] at ha hb
  have := near_eq h (by simp only [mul_add]; omega) (by simp only [mul_add]; omega)
  exact Int.lt_add_one_iff.1 (Int.ediv_lt_of_lt_mul pos (by rw [mul_comm]; omega))
theorem sum_judged {n R : ℕ} {J : Finset ℕ} {f g : ℕ → ℤ} (hJ : ∀ t ∈ J, t < R ∧ f t ≤ g t) (hg : ∀ t < R, 0 ≤ g t ∧ g t ≤ 2 ^ 13) (hR : R ≤ 2 ^ 20) (hn : n ≤ 2 ^ 40)
    (h : prime ∣ ∑ t ∈ range R, g t - n) : ∑ t ∈ J, f t ≤ n := by
  have := abs_le.1 (abs_sum_le (A := 2 ^ 13) fun t ht => abs_le.2 (show -2 ^ 13 ≤ g t ∧ g t ≤ 2 ^ 13 by have := hg t ht; omega))
  rw [← near_eq h]
  exact (sum_le_sum fun t m => (hJ t m).2).trans (sum_le_sum_of_subset_of_nonneg (fun t m => mem_range.2 (hJ t m).1) fun t m _ => (hg t (mem_range.1 m)).1)
theorem withQuestion_at {g t} : (S.withQuestion g r.text).getD t 0 = if t < r.length then r.token t else if t < r.length + S.question then (S.number g (2 + (t - r.length))).toNat else 0 := by
  unfold withQuestion Request.length Request.token
  split_ifs with h h'
  · exact List.getD_append _ _ _ _ h
  · rw [List.getD_append_right _ _ _ _ (by omega)]; simp [show t - r.text.length < S.question by omega]
  · exact List.getD_eq_default _ _ (by simp; omega)
/-- What the client's check gives the safeguard. -/
structure SeenBy (S : Model) (W : World) (c s : ℕ) (x y : ℕ → ℕ) (r : Request) (logits : List ℕ → FlashProve.Row) (k : ℕ) : Prop where
  marks : ∀ t < S.rows, (marks W c s t 0 = if t < r.length then 1 else 0) ∧ ∀ i < S.question, marks W c s t (i + 1) = if t = r.length + i then 1 else 0
  text : ∀ t < r.length + S.question, x t = (S.withQuestion W.guard r.text).getD t 0
  judged : ∀ t < S.rows, W (cell "safeguard/judged") [0, c, s, t, 1] = if r.promptLength - 1 ≤ t ∧ t < r.length - 1 then 1 else 0
  piece : S.marked → ∀ t < S.rows, W (cell "safeguard/judged") [0, c, s, t, 0] = if r.piece ∧ t = r.length + S.question - 1 then 1 else 0
  next : ∀ t ∈ r.judged, y t = r.token (t + 1)
  clear : let t := r.length + S.question - 1
    W (cell "safeguard/answer") [k, c, s, t] = 0 → S.rank (logits (fed x t)) (y t) ≤ logits (fed x t) S.clear → ∀ v < S.vocabulary, S.rank (logits (fed x t)) v ≤ logits (fed x t) (y t)
abbrev Seen (S : Model) (W : World) (c s : ℕ) (x y : ℕ → ℕ) (r : Request) := SeenBy S W c s x y r (S.logits W.weights) 96

theorem Seat.told (A : Seat S W c s) (O : Owns S.toTerms W (r.own S.toTerms (S.cards * s + c))) (j1 : S.first j ≤ s) (j2 : s < S.first (j + 1) ∧ S.first (j + 1) ≤ S.slots) {t e key ixs a wrap}
    (h : Here S c s t e) (g : e (S.its j) = s - S.first j) (k : key ∈ S.keys) (d : prime ∣ (S.told j key ixs a wrap).val W e) : prime ∣ (wrap a).val W e - r.own S.toTerms (S.cards * s + c) key (vals e ixs) := by
  rw [told_val A.ok h A.card (by omega) j2 fun i => eq_of_small (by simpa [Request.own] using O "number" (by unfold Terms.keys; split <;> simp) [i]) (A.data.1 ..) (by split_ifs <;> simp)] at d
  simpa using d.add (O key k (vals e ixs))
theorem judged_bits (H : S.patternRules.Hold W) (o : Ok e) : Bits ((S.rowCell "safeguard/judged" 40 [.on [two]]).bits W e) 1 := by
  unfold patternRules at H; split at H; exacts [(H e o).bitsOf (.head _), (H.of_all (.tail _ (.tail _ (.head _))) e o).bitsOf (.tail _ (.head _))]
/-- For any gaps that near and more cover. -/
theorem Marked.counted (A : Marked S W c s) (R : Spelt S W c s x y) (V : r.Valid S.toTerms) (O : Owns S.toTerms W (r.own S.toTerms (S.cards * s + c))) {Λ Γ k} {more : Ex}
    (j1 : S.first j ≤ s) (j2 : s < S.first (j + 1) ∧ S.first (j + 1) ≤ S.slots) (U : S.question ≠ 0 → (S.turnGuard j k more).Hold W)
    (T : Rules.Hold ⟨S.sign j 0 * more :: S.counted j, [(S.score j, 55 + S.high)], []⟩ W) (small : ∀ e, Ok e → 0 ≤ more.val W e ∧ more.val W e ≤ 2 ^ 70)
    (gap : ∀ t e, t + (if S.question = 0 then 1 else 0) < r.length + S.question → Here S c s t e → e (S.its j) = s - S.first j → (S.sign j 0).val W e = 1 ∨ S.question ≠ 0 ∧ (S.closing * (1 - S.beaten 40 k)).val W e = 1 →
      (t ∈ r.judged → fed x t = r.text.take (t + 1) → y t = r.token (t + 1) → Γ t ≤ (S.near j + more).val W e) ∧ (t ∉ r.judged → (S.near j + more).val W e = 0 → S.question ≠ 0 ∧ (S.closing * (1 - S.beaten 40 k)).val W e = 1 → ∀ v < S.vocabulary, S.rank (Λ (fed x t)) v ≤ Λ (fed x t) (y t))) :
    r.ScoredBy Γ ∧ (S.question ≠ 0 → SeenBy S W c s x y r Λ k) := by
  obtain ⟨-, -, ⟨-, -, l0, l1, -⟩, ⟨w0, w1, -⟩, -⟩ := A.ok
  obtain ⟨p0, p1, p2, p3, -, p4, -⟩ := V
  have rows := A.rows
  have v0 : 0 < S.vocabulary := by have := p3 _ (List.getElem_mem (show 0 < r.text.length from p0.trans p1)); omega
  have tk := token_lt v0 p3
  have keys (k) (h : k ∈ ["number", "G", "K", "token", "next", "judged", "end", "D"]) : k ∈ S.keys := by unfold Terms.keys; split; exacts [h, by simp at h ⊢; tauto]
  have env (t) (ht : t < S.rows) (v) (hv : v < S.lines) : ∃ e, Here S c s t e ∧ e (S.its j) = s - S.first j ∧ e S.word = v := by
    obtain ⟨e, h, -⟩ := A.here ht
    exact ⟨_, (h.set (v := S.its j) (i := s - S.first j) (by simp; omega)).set (v := S.word) (i := v) (by simp; omega), by simp, by simp⟩
  have told := @Seat.told _ _ _ _ _ _ A.toSeat O j1 j2
  have pick {t e} (h : Here S c s t e) (g : e (S.its j) = s - S.first j) (a) := picked_val (W := W) (j := j) (a := a) h A.slot (by omega)
  simp only [Rules.Hold, show S.counted j = [_, _, _, _, _, _, _, _] from rfl, turnGuard, List.forall_mem_cons, at_iff, List.not_mem_nil, false_imp_iff, implies_true, and_true] at T U
  have six (q : S.question ≠ 0) (t) (ht : t < S.rows) : (t = r.length + S.question - 1 → Model.marks W c s t S.question = 1) ∧
      (S.marked → W (cell "safeguard/judged") [0, c, s, t, 0] = if r.piece ∧ t = r.length + S.question - 1 then 1 else 0) := by
    obtain ⟨e, h, g, -⟩ := env t ht 0 (by omega)
    have d := told h g (by simp [Terms.keys, q]) (U q e h.ok).2.2
    have b1 := (((A.marking q).1.of_all (.tail _ (.head _)) _ (h.set (v := S.step) (i := S.question) (by simp)).ok).bitsOf (.head _)).le one_pos
    have b2 := (judged_bits (A.marking q).2 (h.set (v := two) (i := 0) (by simp)).ok).le one_pos
    rw [id, pick h g] at d
    simp [sixth, closing, q, planes, h.card, h.slot, h.row, Request.own, closer, apply_ite (Ex.val W · e)] at d b1 b2
    have d := near_eq d (by split_ifs <;> omega) (by split_ifs <;> omega)
    simp only [Model.marks, Request.piece]; constructor <;> intro k <;> simp only [k, true_and, if_true] at * <;> split_ifs at * <;> omega
  have mk (q : S.question ≠ 0) := A.marks q (n := r.length) (by simpa [q] using p4) ((six q _ (by rw [if_neg q] at p4; omega)).1 rfl)
  have close {t e} (h : Here S c s t e) : S.closing.val W e = if S.question ≠ 0 ∧ t = r.length + S.question - 1 then 1 else 0 := by
    by_cases q : S.question = 0
    · simp [closing, q]
    · have := (mk q t (A.lt h)).2 (S.question - 1) (by omega)
      rw [show S.question - 1 + 1 = S.question by omega] at this
      simp [closing, q, planes, h.card, h.slot, h.row, this]; split_ifs <;> omega
  have text (t) (ht : t < S.rows) (h' : t < r.length + S.question) : x t = (S.withQuestion W.guard r.text).getD t 0 := by
    obtain ⟨e, h, g, -⟩ := env t ht 0 (by omega)
    have d := told h g (keys _ (by simp)) (T e h.ok).1.2.2.2.2.2.1
    have : S.asked.val W e = ∑ k ∈ range S.question, S.number W.guard (2 + k) * if t = r.length + k then 1 else 0 := by
      simp only [asked, Ex.val_total, List.map_map, comp_def, sum_map_range]
      exact sum_congr rfl fun k hk => by have := mem_range.1 hk; simp [numberEx_val, planes, h.card, h.slot, h.row, (mk (by omega) t ht).2 k this]
    rw [id, pick h g, Ex.val_sub, (R.token h).1, this] at d
    simp [Request.own, h.row] at d
    have := (R.lt t ht).1; have := tk t
    rw [withQuestion_at, if_pos h']; split_ifs with k
    · rw [sum_eq_zero fun i _ => if_neg (by omega)] at d; have := near_eq d; omega
    · rw [sum_eq_single_of_mem (t - r.length) (by simp; omega) fun i _ _ => if_neg (by omega), if_pos (by omega), show r.token t = 0 from List.getD_eq_default _ _ (not_lt.1 k)] at d
      have := abs_le.1 (A.number (by omega) (k := 2 + (t - r.length)) (by omega)); have := near_eq d; omega
  let b t := planes W (cell "score" j) [c, s - S.first j, t]
  have B (t) (ht : t < S.rows) : Bits (b t) (55 + S.high) := by
    obtain ⟨e, h, g, -⟩ := env t ht 0 (by omega); simpa [h.card, h.row, g] using (T e h.ok).2
  have word (t) (ht : t < S.rows) : (b t (36 + S.high) + b t (36 + S.high + 1) = if r.promptLength - 1 ≤ t ∧ t < r.length - 1 then 1 else 0) ∧ (t ∈ r.judged →
      let G := Γ t; min G Request.clip ≤ spell (b t) 0 12 ∧ (if Request.clip < G then 1 else 0) ≤ b t (36 + S.high + 1) ∧ (t = r.length - 2 → r.E = 1 → G < 512) ∧ y t = r.token (t + 1)) := by
    obtain ⟨e, h, g, -⟩ := env t ht 0 (by omega)
    obtain ⟨⟨z2, z1, z3, -, -, -, nx, ju, en⟩, -⟩ := T e h.ok
    have nx := told h g (keys _ (by simp)) nx; have ju := told h g (keys _ (by simp)) ju; have en := told h g (keys _ (by simp)) en
    simp [pick h g, h.card, h.row, g, Request.own, close h, (R.token h).2.1] at z1 z2 z3 nx ju en
    have := (B t ht).spell 0 12; have := (B t ht).spell 12 12; have := small e h.ok
    have := (B t ht).le (k := 36 + S.high) (by omega); have := (B t ht).le (k := 36 + S.high + 1) (by omega); have := (B t ht).le (k := 36 + S.high + 2) (by omega)
    simp only [b] at *
    have z1 := never z1 (A := 2 ^ 14) (B := 2 ^ 14) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    have z2 := never z2 (A := 1) (B := 2 ^ 70) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    have z3 := never z3 (A := 1) (B := 2 ^ 62) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    have ju := near_eq ju (by split_ifs <;> omega) (by split_ifs <;> omega)
    have : r.E < 2 := Nat.mod_lt _ two_pos
    have en := near_eq en (by split_ifs <;> omega) (by split_ifs <;> omega)
    refine ⟨by simpa using ju, fun m => ?_⟩
    have m := mem_Ico.1 m
    rw [if_neg (by omega)] at nx
    have := (R.lt t ht).2; have := tk (t + 1)
    have nx : y t = r.token (t + 1) := by have := near_eq nx; omega
    have f : fed x t = r.text.take (t + 1) := fed_eq (show t < r.length by omega) fun i hi => by rw [text i (by omega) (by omega), withQuestion_at, if_pos (by omega)]; rfl
    have (u : b t (36 + S.high) = 1) : Γ t ≤ spell (b t) 0 12 + more.val W e := by
      simpa [h.card, h.row, g, b] using (gap t e (by split_ifs <;> omega) h g (.inl (by simpa [h.card, h.row, g, b] using u))).1 (mem_Ico.2 m) f nx
    rw [if_pos (by omega)] at ju
    simp only [Request.clip, b] at *
    refine ⟨by omega, by split_ifs <;> omega, fun k => by rw [if_pos k] at en; omega, nx⟩
  have len : r.length ≤ S.rows + 1 := by split_ifs at p4 <;> omega
  have J (t) (m : t ∈ r.judged) : t < S.rows := by have := mem_Ico.1 m; omega
  obtain ⟨e, h, g, -⟩ := env 0 rows.1 0 (by omega)
  obtain ⟨⟨-, -, -, hG, hK, -⟩, -⟩ := T e h.ok
  have hG := told h g (keys _ (by simp)) hG; have hK := told h g (keys _ (by simp)) hK
  simp [h.card, g, Request.own, size_eq rows.1] at hG hK
  refine ⟨⟨sum_judged (fun t m => ⟨J t m, ?_⟩) (fun t ht => ?_) rows.2 (by simp only [G, Request.clip, replyLength]; omega) hG, ?_, ?_⟩, fun q => ⟨mk q, fun t h => text t (by rw [if_neg q] at p4; omega) h, fun t ht => ?_, fun m t ht => (six q t ht).2 m, fun t m => ((word t (J t m)).2 m).2.2.2, fun z _ v hv => ?_⟩⟩
  · have := ((word t (J t m)).2 m).1; have := (B t (J t m)).spell (24 + S.high) 12; simp only [b] at *; omega
  · have := (B t ht).spell (24 + S.high) 12; have := (B t ht).spell 0 12; simp only [b] at *; omega
  · simpa using sum_judged (J := r.judged) (f := fun t => if (Request.clip : ℤ) < Γ t then 1 else 0)
      (fun t m => ⟨J t m, by have := ((word t (J t m)).2 m).2.1; have := (B t (J t m)).le (k := 36 + S.high + 3) (by omega); simp only [b] at *; omega⟩)
      (fun t ht => by have := (B t ht).le (k := 36 + S.high + 1) (by omega); have := (B t ht).le (k := 36 + S.high + 3) (by omega); simp only [b] at *; omega)
      rows.2 (by simp only [K, replyLength]; omega) hK
  · exact ((word _ (by omega)).2 (mem_Ico.2 (by omega))).2.2.1 rfl
  · obtain ⟨e, h, g, -⟩ := env t ht 0 (by omega)
    have := (U q e h.ok).2.1
    rw [← (word t ht).1]
    exact eq_of_small (by simpa [pick h g, planes, b, h.card, h.slot, h.row, g] using this) (A.data.1 ..) (by rw [(word t ht).1]; split_ifs <;> simp)
  · rw [if_neg q] at p4
    obtain ⟨e, h, g, -⟩ := env (r.length + S.question - 1) (by omega) 0 (by omega)
    have d := (U q e h.ok).1
    have ht := A.lt h
    have one : (S.closing * (1 - S.beaten 40 k)).val W e = 1 := by rw [Ex.val_mul, close h, if_pos ⟨q, rfl⟩]; simp [planes, h.card, h.slot, h.row, z]
    rw [Ex.val_mul, pick h g, one, one_mul] at d
    have := (T e h.ok).2.spell 0 12; have := small e h.ok
    exact (gap _ e (by rw [if_neg q]; omega) h g (.inr ⟨q, one⟩)).2 (fun m => by have := mem_Ico.1 m; omega) (zero_of_le d (by rw [Ex.val_add, Cell.val_number]; omega) (by rw [Ex.val_add, Cell.val_number]; omega)) ⟨q, one⟩ v hv
/-- For any logits whose margins hold where a row counts at its gap. -/
theorem Marked.ranks (A : Marked S W c s) (R : Spelt S W c s x y) (V : r.Valid S.toTerms) (O : Owns S.toTerms W (r.own S.toTerms (S.cards * s + c))) {Λ k} {there : Ex}
    (j1 : S.first j ≤ s) (j2 : s < S.first (j + 1) ∧ S.first (j + 1) ≤ S.slots) (U : S.question ≠ 0 → (S.turnGuard j k).Hold W) 
    (one : ∀ t e, Here S c s t e → e (S.its j) = s - S.first j → e S.word < S.vocabulary → ∃ u, there.val W e = (S.ownNoise j).val W e + u ∧ (0 ≤ u ∧ u ≤ 1) ∧ (S.ranked ∧ e S.word < S.clear → (S.closing * (1 - S.beaten 40 k)).val W e = 1 → u = 1))
    (T : Rules.Hold ⟨S.sign j 0 * S.rest j :: S.scoring j (S.noiseValue j - there), [(S.score j, 55 + S.high), (S.noise j, 15)], []⟩ W)
    (margin : ∀ t e, t + (if S.question = 0 then 1 else 0) < r.length + S.question → Here S c s t e → e (S.its j) = s - S.first j → e S.word < S.vocabulary → (S.sign j 0).val W e = 1 ∨ S.question ≠ 0 ∧ (S.closing * (1 - S.beaten 40 k)).val W e = 1 →
      Λ (fed x t) (e S.word) + ((S.noise j).number 0 15).val W e ≤ Λ (fed x t) (y t) + (S.ownNoise j + S.near j + S.rest j).val W e) (cold : S.heats = 0 := by rfl) :
    r.Scored S.vocabulary Λ ∧ (S.question ≠ 0 → SeenBy S W c s x y r Λ k) := by
  simp only [Rules.Hold, show S.scoring j _ = [_, _, _, _, _, _, _, _, _, _] from rfl, List.forall_mem_cons, at_iff, List.not_mem_nil, false_imp_iff, implies_true, and_true] at T
  have hi := two_pow_le (show S.high ≤ 62 by have := A.ok.2.2.2.1.2.1; unfold high; omega); have l0 := A.ok.2.2.1.2.2.1
  refine A.counted R V O j1 j2 U (fun e o => ?_) (fun e o => by have := (T e o).2.1.spell 24 S.high; rw [Cell.val_number]; omega) fun t e live h g tight => ?_
  · simp only [show S.counted j = [_, _, _, _, _, _, _, _] from rfl, List.forall_mem_cons, at_iff, List.not_mem_nil, false_imp_iff, implies_true, and_true]; have := T e o; tauto
  have gap (v) (hv : v < S.vocabulary) : Λ (fed x t) v + (if t ∈ r.judged then r.lead t v else 0) + (if (S.ranked ∧ v < S.clear) ∧ (S.closing * (1 - S.beaten 40 k)).val W e = 1 then 1 else 0) ≤ Λ (fed x t) (y t) + (S.near j + S.rest j).val W e := by
    have h' := h.set (v := S.word) (i := v) (by simp; omega)
    obtain ⟨⟨-, -, -, nz, -, -, -, -, -, -, d⟩, B, nb⟩ := T _ h'.ok
    have m := margin t _ live h' (by simpa using g) (by simpa) (by by_cases q : S.question = 0 <;> simpa [closing, q] using tight)
    have d := A.told O j1 j2 h' (by simpa using g) (by unfold Terms.keys; split <;> simp) d
    obtain ⟨u, u1, u2, u3⟩ := one t _ h' (by simpa using g) (by simpa)
    refine le_trans (add_le_add_right (c := u) (by split_ifs with z; exacts [(u3 (by simpa using z.1) (by simpa [closing, (ranked_is z.1.1).2.1] using z.2)).ge, u2.1]) _) ?_
    simp [u1, h.row, hv, Request.own, Request.dealt, cold, Request.judged] at m nz d nb B ⊢
    have := B.spell (40 + S.high) 15; have := nb.spell 0 15
    rw [eq_of_small nz (A.data.1 ..) (by rw [abs_le]; omega)] at d
    have n1 : r.noise t v ≤ 2 ^ 17 := noiseAt_le V.2.2.1; have n2 : r.noise t (r.token (t + 1)) ≤ 2 ^ 17 := noiseAt_le V.2.2.1
    have d := near_eq d (by simp only [lead] at *; split_ifs <;> omega) (by simp only [lead] at *; split_ifs <;> omega)
    omega
  exact ⟨fun m f n => largest_le (by have := V.2.2.2.1 _ (List.getElem_mem (show 0 < r.text.length from V.1.trans V.2.1)); omega) fun v hv => by have := gap v hv; rw [if_pos m, f, n] at this; split_ifs at this <;> linarith,
    fun m z y v hv => by simpa only [rank_eq, if_neg m, z, add_zero, y.2, and_true] using gap v hv⟩
theorem head_of (H : S.rules.Hold W) (hj : j < S.turns) : (S.headRules j).Hold W ∧ (S.question ≠ 0 → (S.headGuard j).Hold W) :=
  ⟨H.of_all (by simp; exact .inr (.inr (.inl ⟨j, hj, rfl⟩))), fun q => H.of_all (by simp [q]; exact .inr (.inr (.inr (.inr (.inr ⟨j, hj, rfl⟩)))))⟩
theorem Slot.of (A : Base S W c s) (H : S.rules.Hold W) : Slot S W c s := ⟨⟨A, fun q => .of (H.of_all (by simp [q]))⟩, fun hj _ _ => head_of H hj⟩
theorem bent_iff : (S.bentRules j).Hold W ↔ (S.turnRules j).Hold W ∧ ∀ e, Ok e → S.bent → ((S.turnBend j).rules (S.capped j)).At W e ∧ (S.rowBend S.ownBend S.ownLine).At W e := by
  unfold bentRules; split_ifs with g <;> simp [Rules.Hold, all_at, g, forall_and]
theorem Slot.plain (A : Slot S W c s) (cold : S.heats = 0) (R : Rows S W c s x y) (V : r.Valid S.toTerms) (O : Owns S.toTerms W (r.own S.toTerms (S.cards * s + c))) :
    r.Scored S.vocabulary (S.logits W.weights) ∧ (S.question ≠ 0 → Seen S W c s x y r) := by
  obtain ⟨j, j0, j1, j2⟩ := turn_of A.ok.2.2.2.1.2.2 A.slot
  obtain ⟨-, -, ⟨-, -, l0, l1, -⟩, ⟨w0, w1, -⟩, -⟩ := A.ok
  obtain ⟨T, U⟩ := A.hold j0 j1 j2.1
  rw [headGuard, if_pos cold] at U; rw [headRules, if_pos cold, bent_iff] at T
  obtain ⟨T, K⟩ := T
  simp only [Rules.Hold, dealt, if_pos cold, turnRules, margins, all_at, List.forall_mem_cons, at_iff, lay_at, List.not_mem_nil, false_imp_iff, implies_true, and_true] at T
  refine A.marked.ranks R.spelt V O j1 j2 U (there := S.untied j (S.there * S.ownNoise j)) (fun t e h g hv => ?_) (fun e o => ?_) (fun t e _ h g hv _ => ?_) cold
  · unfold untied; split_ifs with z; swap; exact ⟨0, by simp [exists_at A.data (hv.trans_le l0), hv], by omega, by simp [z]⟩
    have q := (ranked_is z).2.1; have G := A.guard q
    have b1 := (G.marks.of_all (.tail _ (.head _)) _ (h.set (v := S.step) (i := S.question) (by simp)).ok).bitsOf (.head _) 0 one_pos
    have b2 := (lay_at.1 (all_at.1 (G.answer e h.ok h.slot) _ (.tail _ (.tail _ (.head _))))).2 96 (by omega)
    refine ⟨_, by rw [Ex.val_add, Ex.val_mul, Ex.val_mul, picked_val h A.slot (by omega), under_val A.ok (hv.trans_le l0)]; simp [exists_at A.data (hv.trans_le l0), hv]; rfl, ?_, fun a b => ?_⟩
    · simp [closing, q] at b1 b2 ⊢; rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2 <;> simp [b1, b2] <;> split <;> simp
    · simpa [a.2] using b
  · obtain ⟨-, ⟨a, b, c, -, d⟩, p, q⟩ := T e o
    simp only [at_iff, show S.scoring j _ = [_, _, _, _, _, _, _, _, _, _] from rfl, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨b, a, c, d⟩, fun k m => p k (by omega), q⟩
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
  omega
end KL.Ends.Model
