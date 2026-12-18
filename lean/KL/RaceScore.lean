-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RaceScore.lean: the rules of two races force the score that a client is told. -/
import KL.ModelScore
import KL.RaceRow
namespace KL.Ends.Model
open Finset Function Spec Request
variable {S : Model} {W : World} {e : Env} {c s t j : ℕ} {x y : ℕ → ℕ} {r : Request}
theorem val_ite {P a b} [Decidable P] : Ex.val W (if P then a else b) e = if P then a.val W e else b.val W e := apply_ite (Ex.val W · e) ..
@[simp] theorem ones_val {T : Cell} {f n} : (ones T f n).val W e = tally (T.bits W e) f n := (Cell.val_form ..).trans weigh_ones
@[simp] theorem climb_val {T : Cell} {m k l} : (climb T m k l).val W e = climbed (T.bits W e) m k l := by induction l generalizing m k <;> simp [climb, climbed, *]
theorem stairs_iff {T : Cell} {a n m k l} : (∀ z ∈ stairRules T a n m k l, prime ∣ z.val W e) ↔ Stairs (T.bits W e) a n m k l := by induction l generalizing m k <;> simp [stairRules, Stairs, -bits_eq, *]
theorem depths_at : (S.depths j).own.At W e ↔ Track.Deep S.width S.low ((S.deep j).bits W e) ((S.below j).val W e) := by
  simp only [depths, at_iff, List.forall_mem_append, stairs_iff, Track.Deep]; simp
theorem ok.raced (ok : S.ok) (hot : S.heats ≠ 0) : S.heats * S.members = S.lines ∧ 0 < S.members ∧ S.members ≤ 256 ∧ S.low < S.width ∧ S.width ≤ 62 := by
  obtain ⟨a, b, d⟩ := ok.2.2.2.2.2.1.1.2 hot; obtain ⟨-, p, q, -, k, -⟩ := ok.cuts.2
  exact ⟨by rw [a, b, ← k]; ring, b ▸ Nat.mul_pos p q, d.1.1, d.2, ok.2.2.2.1.2.1⟩
theorem ok.sampler (ok : S.ok) (w) : S.sampler w = if S.heats = 0 then .plain S.vocabulary (S.logits w) else .raced S.toManner S.low (S.lifted w) (S.barred w) :=
  if_congr (or_iff_left_of_imp fun h => by_contra fun k => by have := (ok.raced k).1; have := ok.2.2.1.2.2.1; omega) rfl rfl
theorem line_lt (h : S.heats * S.members = S.lines) {m k} (hm : m < S.members) (hk : k < S.heats) : S.heats * m + k < S.lines := by
  have := Nat.mul_le_mul_left S.heats (show m + 1 ≤ _ from hm); rw [Nat.mul_succ] at this; omega
theorem toldAt_val {p a} (h : Aff.val e p ≤ S.heats + S.members) : (S.toldAt j p a).val W e = (S.toldOf j a).val W (update e S.entrant (p.val e)) ∨ S.entrant ∈ p.vars := or_iff_not_imp_right.2 fun n =>
  sum_one (v := S.entrant) (g := fun i => (S.toldOf j a).val W (update e S.entrant i)) h fun i _ => by rw [Ex.val_mul, Ex.val_tie, val_var, update_self, p.congr fun v m => update_of_ne (by rintro rfl; exact n m) ..]
theorem entering_iff (m0 : 0 < S.members) (o : Ok e) : (∀ a ∈ S.entering j, prime ∣ a.val W e) ↔ prime ∣ (S.toldOf j ((S.heated j).number 0 15)).val W (update e S.entrant (e S.heat)) ∧
    prime ∣ (S.toldOf j ((S.final j).number 0 15)).val W (update e S.entrant (S.heats + e S.fellow)) ∧ prime ∣ (S.toldOf j (S.warmth j)).val W (update e S.entrant (S.heats + S.members)) := by
  have := o S.heat; have := o S.fellow
  simp only [entering, List.forall_mem_cons]
  rw [(toldAt_val (by simp at *; omega)).resolve_right (by simp [Aff.vars, var]), (toldAt_val (by simp at *; omega)).resolve_right (by simp [Aff.vars, shift]), (toldAt_val (by simp)).resolve_right (by simp [Aff.vars, num])]; simp
/-- The three rules are parts of one. -/
theorem entering_field (hot : S.heats ≠ 0) (m0 : 0 < S.members) (o : Ok e) : (∀ a ∈ S.entering j, prime ∣ a.val W e) ↔ ∀ u ∈ [e S.heat, S.heats + e S.fellow, S.heats + S.members], prime ∣ (S.toldOf j (S.field j)).val W (update e S.entrant u) := by
  have same {a e} (h : ∀ i k, Ex.val W a (update (update e S.card i) (S.its j) k) = (S.field j).val W (update (update e S.card i) (S.its j) k)) : (S.toldOf j a).val W e = (S.toldOf j (S.field j)).val W e := by
    simp only [told, Ex.val_sum, val_ite, id, Ex.val_sub, Ex.val_mul, h]
  have a : e S.heat < S.heats := by have := o S.heat; simp only at this; omega
  have b : e S.fellow < S.members := by have := o S.fellow; simp only at this; omega
  have n (i) : e S.heat ≠ S.heats + i := by omega
  rw [entering_iff m0 o, same, same (a := (S.final j).number 0 15), same (a := S.warmth j)] <;> simp [field, size_eq a, size_eq b, a, b, b.ne, n]
theorem entering_of (hot : S.heats ≠ 0) (m0 : 0 < S.members) (h : ∀ e, Ok e → prime ∣ (S.dealt j).val W e) : Rules.Hold { zero := S.entering j } W := fun e o =>
  ⟨(entering_field hot m0 o).2 fun u m => by have := o S.heat; have := o S.fellow; simpa only [dealt, if_neg hot] using h _ (o.update (v := S.entrant) (by simp at *; omega)), nofun, nofun⟩
def track (S : Model) (W : World) (j c f t : ℕ) (row : FlashProve.Row) (own : ℕ) : Track :=
  ⟨S.toManner, S.low, S.width, row, own, planes W (cell "race/races" j) [c, f, t], fun i => planes W (cell "race/degrees" j) [c, f, t, i], fun m => planes W (cell "race/final" j) [c, f, t, m],
    fun h => planes W (cell "race/heats" j) [c, f, t, h], fun k h => W (cell "race/counts" j) [c, f, t, k, h], fun m h => planes W (cell "race/depths" j) [c, f, t, m, h]⟩
section
variable (A : Fed S W c s) (R : Rows S W c s x y) (hot : S.heats ≠ 0)
include A R hot
theorem Fed.sized (ht : t < S.rows) {f row} : (S.track W j c f t row (y t % S.heats)).sized ∧ y t / S.heats < S.members := let ⟨a, b, d, k⟩ := A.ok.raced hot
  ⟨⟨b, d, Nat.mod_lt _ (by omega), k⟩, Nat.div_lt_of_lt_mul (a ▸ (R.lt t ht).2)⟩
variable (o : Ok e) (h : Here S c s t (update e S.slot s)) (g : S.first j + e (S.its j) = s)
include h g
theorem Fed.owns {a} {F : ℕ → ℤ} : ((∀ i ≤ (entry S.cut).top, ∀ k ≤ 31, (a [entry S.cut, lane]).val W (update (update (update e S.slot s) (entry S.cut) i) lane k) = F (32 * i + k)) → (S.ownHeat j a).val W e = F (y t % S.heats)) ∧
    ((∀ i k, (a [part S.cut, block S.cut]).val W (update (update (update e S.slot s) (part S.cut) i) (block S.cut) k) = F (S.cut.2.1 * i + k)) → (S.ownMember j a).val W e = F (y t / S.heats)) := by
  have H := A.tokenRules.of_all (R := S.hotRules S.cut "next0" "next1" "next2" "next3") (by simp)
  obtain ⟨u, v, m, -⟩ := A.ok.2.2.2.2.2.1.1.2 hot; have ⟨_, c0, b0, e0, _, l1⟩ := A.ok.cuts.2; have ⟨l, m0, _⟩ := A.ok.raced hot
  have := Nat.le_mul_of_pos_right S.cut.1 b0; have := Nat.le_mul_of_pos_left S.cut.2.1 c0; have := Nat.le_mul_of_pos_right S.heats m0
  obtain ⟨d0, h0⟩ := digit_hot (H.of_all (R := S.digitRules "next0" (part S.cut)) (by simp)) h (by simp; omega)
  obtain ⟨d1, h1⟩ := digit_hot (H.of_all (R := S.digitRules "next1" (block S.cut)) (by simp)) h (by simp; omega)
  obtain ⟨d2, h2⟩ := digit_hot (H.of_all (R := S.digitRules "next2" (entry S.cut)) (by simp)) h (by simp; omega)
  obtain ⟨d3, h3⟩ := digit_hot (H.of_all (R := S.digitRules "next3" lane) (by simp)) h (by simp)
  have n : y t = S.heats * (S.cut.2.1 * d0 + d1) + (32 * d2 + d3) := (Nat.cast_injective ((R.token h).2.1.symm.trans (hot_of A.ok.cuts.2 A.data h0 h1 h2 h3 rfl _ h).1)).trans (by rw [u]; ring)
  have lt : 32 * d2 + d3 < S.heats := by have := h2.1; have := h3.1; simp only at *; omega
  rw [ownHeat, ownMember, picked_any (g ▸ A.slot), picked_any (g ▸ A.slot), g, n, Nat.mul_add_mod, Nat.mod_eq_of_lt lt, Nat.mul_add_div (by omega), Nat.div_eq_of_lt lt]
  refine ⟨fun q => sum_one (g := fun i => F (32 * i + d3)) h2.1 fun i hi => sum_one (g := fun k => _ * F (32 * i + k)) h3.1 fun k hk => ?_,
    fun q => sum_one (g := fun i => F (S.cut.2.1 * i + d1)) h0.1 fun i hi => sum_one (g := fun k => _ * F (S.cut.2.1 * i + k)) h1.1 fun k hk => ?_⟩ <;> have p := (h.set hi).set hk
  · simp only [List.foldr, Ex.val_mul, h2.2 _ p, h3.2 _ p, q i hi k hk]; simp [-ite_mul, -mul_ite]; ring
  · simp only [List.foldr, Ex.val_mul, h0.2 _ p, h1.2 _ p, q]; simp [-ite_mul, -mul_ite]; ring
include o
omit o in
theorem Fed.dropping (a) : ∃ k ≤ 49, (S.dropping j a).val W e = 2 ^ k * (a.val W e + S.barred W.weights (y t)) := by
  have f := (A.format.2 _ (R.lt t (A.lt h)).2).1.1; have w := (A.ok.2.2.2.2.2.1.1.2 hot).2.2.1.2.1; have := A.ok.2.2.2.1.2.1
  unfold Model.dropping barred; by_cases u : S.used < S.vocabulary ∨ S.framed; swap; · exact ⟨0, by omega, by rw [if_neg u, if_pos (by unfold loss; split_ifs <;> tauto)]; simp⟩
  refine ⟨S.width - 13, by omega, ?_⟩
  rw [if_pos u, Ex.val_add, picked_any (g ▸ A.slot), g, (R.raw h).1.2, mul_add]; refine congrArg _ ?_
  split_ifs with z; · simp [z]
  rw [show (2 : ℤ) ^ (S.width - 13) * (4096 : ℕ) = 2 ^ (S.width - 1) by rw [show S.width - 1 = S.width - 13 + 12 by omega, pow_add]; rfl]
  unfold loss lacking at *; split_ifs at * with _ _ q <;> first | rfl | contradiction | rw [show W.weights 0 "head/unused" [y t] = 1 by have := f q; have := right_ne_zero_of_mul z; omega, mul_one]
/-- The rules at an index are those of the row's track. -/
theorem Fed.race : let T := S.track W j c (e (S.its j)) t (S.lifted W.weights (fed x t)) (y t % S.heats)
    ((S.depths j).own.At W e ∧ (S.running j).At W e ↔ T.Point (e S.fellow) (e S.heat) (e stair) (e degree)) ∧ (S.trailing j).val W e = spell (T.heat (y t % S.heats)) 21 T.tall + 8 * spell (T.final (y t / S.heats)) (15 + T.low) T.tall := by
  have ⟨l, m0, _⟩ := A.ok.raced hot; have ⟨_, _, b0, e0, _⟩ := A.ok.cuts.2; have u := (A.ok.2.2.2.2.2.1.1.2 hot).1
  have hc : e S.card = c := by simpa using h.card
  have ht : e S.row = t := by simpa using h.row
  have a : e S.heat < S.heats := by have := o S.heat; simp only at this; omega
  have b : e S.fellow < S.members := by have := o S.fellow; simp only at this; omega
  have up {e' v n} (p : Here S c s t e') (k : ∀ i, (Ix.on v).val (update e' S.input i) = n) (k' : (Ix.on v).val e' = n) (hn : n < S.lines) : (S.logit (.on v)).val W e' = S.headSum W.weights (fed x t) n := by
    rw [R.flat A.data p (k' ▸ k) (k' ▸ hn), k', headSum, bend_eq, cap, if_neg fun g => hot (A.ok.2.2.2.2.2.1.1.1.2 g).1]; simp
  have b1 : (S.below j).val W e = spell (planes W (cell "race/heats" j) [c, e (S.its j), t, e S.heat]) (21 + S.tall) S.width - S.lifted W.weights (fed x t) (S.heats * e S.fellow + e S.heat) := by
    rw [below, Ex.val_sub, Ex.val_add, picked_any (g ▸ A.slot), g, up h (by simp [Ix.val_on, size_eq a]) (by simp [Ix.val_on, size_eq a]) (line_lt l b a)]
    simp [hc, ht, lifted, Ix.val_on, size_eq a, exists_at A.data (line_lt l b a)]
  have b2 := (A.owns R hot h g (a := fun v => S.logit (.on (S.fellow :: v)) + S.raise (S.fellow :: v)) (F := fun n => S.lifted W.weights (fed x t) (S.heats * e S.fellow + n))).1 fun i hi k hk => by
    have lt := line_lt l b (show 32 * i + k < S.heats by simp only at hi; omega)
    rw [Ex.val_add, up ((h.set hi).set (v := lane) hk) (by simp [Ix.val_on, size_eq e0, ← u]) (by simp [Ix.val_on, size_eq e0, ← u]) lt]
    simp [lifted, Ix.val_on, size_eq e0, ← u, exists_at A.data lt]
  have d1 (i) (m : i ∈ range 161) : W (datum "race/range") [i] = i := A.data.data (datum "race/range", [160], fun l => l.headD 0) (by simp only [Model.data, List.mem_append, List.mem_cons, true_or, or_true]) [i] (by simp at m ⊢; omega)
  have d2 (k) (n : k ∈ range 8) (i) (m : i ∈ range 161) : W (datum "race/falls") [i, k] = fall i k + if k = 7 then 2 ^ 24 else 0 :=
    A.data.data (datum "race/falls", [160, 7], fun l => fall (l.headD 0) (l.getD 1 0) + if l.getD 1 0 = 7 then 2 ^ 24 else 0) (by simp only [Model.data, List.mem_append, List.mem_cons, true_or, or_true]) [i, k] (by simp at m n ⊢; omega)
  refine ⟨and_congr (by rw [depths_at, b1]; simp [track, hc, ht]) ?_, ?_⟩
  · have k8 : e stair < 8 := Nat.lt_succ_of_le (o stair)
    simp only [running, at_iff, List.forall_mem_append, stairs_iff, List.forall_mem_cons, Ex.val_sub, Ex.val_add, b2]
    simp +contextual only [track, Track.tall, Track.half, Ex.val_mul, Ex.val_sum, Ex.val_leaf, Ex.val_num, Ex.val_total, List.map_map, comp_def, sum_map_range, Ex.val_tie, val_var, val_num, Cell.val_plane, Cell.val_number, Cell.val_form, climb_val, bits_eq,
      vals_cons, vals_nil, Ix.val_one, hc, ht, update_self, ne_eq, Var.mk.injEq, Nat.reduceEqDiff, and_false, not_false_eq_true, update_of_ne, Nat.reduceAdd, d1, d2, size_eq b, Ex.val_sub, Ex.val_add, Ex.val_one, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, k8, if_true,
      List.not_mem_nil, false_imp_iff, implies_true, and_true]
  rw [trailing, Ex.val_add, Ex.val_mul, (A.owns R hot h g (F := fun n => spell (planes W (cell "race/heats" j) [c, e (S.its j), t, n]) 21 S.tall)).1 (by simp [hc, ht, Ix.val_on]),
    (A.owns R hot h g (F := fun n => spell (planes W (cell "race/final" j) [c, e (S.its j), t, n]) (15 + S.low) S.tall)).2 (by simp [hc, ht, Ix.val_on, size_eq b0])]; rfl
end
theorem Rows.lifted (R : Rows S W c s x y) (ok : S.ok) (h : Here S c s t e) {v} (hv : v < S.lines) : |S.lifted W.weights (fed x t) v| ≤ 2 ^ 63 := by
  have := abs_le.1 ((R.raw h).2.2 v hv).2; have := two_pow_le (show S.width - 1 ≤ 61 by have := ok.2.2.2.1.2.1; omega); have := two_pow_pos (S.width - 1)
  rw [Model.lifted, abs_le]; split_ifs <;> omega
theorem lifted_div (h : S.low < S.width) (w l v) : S.lifted w l v / 2 ^ S.low = S.logits w l v + if v < S.vocabulary then 2 ^ (S.width - 1 - S.low) else 0 := by
  rw [lifted, logits]; split_ifs; swap; · simp
  rw [← Int.add_mul_ediv_left _ _ (two_pow_pos S.low).ne', ← pow_add, Nat.add_sub_cancel' (by omega)]
theorem Slot.client (A : Slot S W c s) (R : Rows S W c s x y) (V : r.Valid S.toTerms) (O : Owns S.toTerms W (r.own S.toTerms (S.cards * s + c))) :
    r.ScoredBy (r.gaps (S.sampler W.weights)) ∧ (S.question ≠ 0 → Seen S W c s x y r) := by
  rw [A.ok.sampler]; split_ifs with hot; · exact A.plain hot R V O
  obtain ⟨j, j0, j1, j2⟩ := turn_of A.ok.2.2.2.1.2.2 A.slot
  obtain ⟨T, U⟩ := A.hold j0 j1 j2.1
  rw [headGuard, if_neg hot] at U; rw [headRules, if_neg hot] at T
  have ⟨l, m0, _, w0, w1⟩ := A.ok.raced hot; have tl := two_pow_le (show S.tall + 4 ≤ 67 by unfold tall; omega)
  have B (e) (o : Ok e) := (T.of_all (.tail _ (.head _)) e o).bitsOf (.head _)
  refine A.marked.counted R.spelt V O j1 j2 U (T.of_all (.tail _ (.tail _ (.head _)))) (fun e o => by have := (B e o).spell (2 * S.tall + 9) (S.tall + 4); rw [Cell.val_number]; omega) fun t e _ h g _ => ?_
  obtain ⟨z, ym⟩ := A.sized R hot (A.lt h) (j := j) (f := s - S.first j) (row := S.lifted W.weights (fed x t))
  have race {e} (h : Here S c s t e) (g : e (S.its j) = s - S.first j) := g ▸ A.race R hot h.ok (j := j) (by rwa [← h.slot, update_eq_self, h.slot]) (by omega)
  have env (m) (hm : m < S.members) (k) (hk : k < S.heats) := (h.set (v := S.fellow) (Nat.le_sub_one_of_lt hm)).set (v := S.heat) (Nat.le_sub_one_of_lt hk)
  have P (m) (hm : m < S.members) (k) (hk : k < S.heats) (a) (ha : a < 8) (i) (hi : i < 161) : (S.track W j c (s - S.first j) t (S.lifted W.weights (fed x t)) (y t % S.heats)).Point m k a i := by
    have p := ((env m hm k hk).set (v := stair) (Nat.le_of_lt_succ ha)).set (v := degree) (Nat.le_of_lt_succ hi)
    simpa using (race p (by simpa using g)).1.1 ⟨T.of_all (.head _) _ p.ok, T.of_all (.tail _ (.head _)) _ p.ok⟩
  have gap := (T.of_all (.tail _ (.tail _ (.tail _ (.head _)))) e h.ok).zero _ (.head _)
  obtain ⟨κ, hκ, drop⟩ := A.dropping R hot (j := j) (e := e) (by rwa [← h.slot, update_eq_self, h.slot]) (by omega) (S.trailing j - (S.near j + S.beyond j))
  rw [drop, Ex.val_sub, (race h g).2, sub_add_eq_add_sub] at gap
  have bar : S.barred W.weights (y t) ≤ 4096 := by unfold barred; split <;> omega
  generalize hA : S.track W j c (s - S.first j) t (S.lifted W.weights (fed x t)) (y t % S.heats) = K at *
  let J := r.promptLength - 1 ≤ t ∧ t < r.length - 1
  have N (m) (hm : m < S.members) (k) (hk : k < S.heats) : spell (K.heat k) 0 15 = (if J then r.entered S.heats t k else 0) ∧ spell (K.final m) 0 15 = (if J then r.entered S.heats t (S.heats + m) else 0) ∧
      spell K.races (2 * K.tall) 9 = (if J then r.temperature else 0 : ℕ) := by
    have p := env m hm k hk
    have told {u a} (hu : u ≤ S.entrant.top) := A.seat.told (a := a) (wrap := id) (key := "D") (ixs := [.on [S.row], .on [S.entrant]]) O j1 j2 (p.set hu) (by simpa using g) (by unfold Terms.keys; split <;> simp)
    obtain ⟨d1, d2, d3⟩ := (entering_iff m0 p.ok).1 (T.of_all (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) _ p.ok).zero
    have d1 := told (by simp; omega) d1; have d2 := told (by simp; omega) d2; have d3 := told le_rfl d3
    obtain ⟨-, -, q0, -, q1, q2⟩ := P m hm k hk 0 (by omega) 0 (by omega)
    have := q0.spell (2 * K.tall) 9; have := q1.spell 0 15; have := q2.spell 0 15; have := V.2.2.1
    have n (u) : 0 ≤ r.entered S.heats t u ∧ r.entered S.heats t u ≤ 2 ^ 18 := by have : r.noise t u ≤ 2 ^ 17 := noiseAt_le V.2.2.1; simp only [entered]; split_ifs <;> omega
    have := n k; have := n (S.heats + m)
    subst hA
    exact ⟨near_eq (by simpa [J, track, h.card, h.row, g, Request.own, Request.dealt, hot, hk.trans_le (Nat.le_add_right ..)] using d1) (by split_ifs <;> omega) (by split_ifs <;> omega),
      near_eq (by simpa [J, track, h.card, h.row, g, Request.own, Request.dealt, hot, hm] using d2) (by split_ifs <;> omega) (by split_ifs <;> omega),
      near_eq (by simpa [J, track, h.card, h.row, g, Request.own, Request.dealt, hot] using d3) (by split_ifs <;> omega) (by split_ifs <;> omega)⟩
  have yh : y t % S.heats < S.heats := Nat.mod_lt _ (by omega)
  obtain ⟨F1, F2⟩ := Track.forced z (hA ▸ P) (hA ▸ fun _ _ => A.data.1 ..) (hA ▸ fun m hm k hk => R.lifted A.ok h (line_lt l hm hk)) (N 0 m0 _ yh).2.2
  have kt : K.tall = S.tall ∧ K.low = S.low ∧ K.width = S.width ∧ K.toManner = S.toManner ∧ K.row = S.lifted W.weights (fed x t) ∧ K.own = y t % S.heats := hA ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have Q1 (k) (hk : k < S.heats) := (P 0 m0 k hk 0 (by omega) 0 (by omega)).2.2.2.2.2.spell 21 K.tall
  have Q2 (m) (hm : m < S.members) := (P m hm _ yh 0 (by omega) 0 (by omega)).2.2.2.2.1.spell (15 + K.low) K.tall (by simp only [kt, tall]; omega)
  simp only [kt] at F1 F2 Q1 Q2 gap
  have := Q1 _ yh; have := Q2 _ ym; have := (B e h.ok).spell (2 * S.tall + 9) (S.tall + 4); have := ((T.of_all (.tail _ (.tail _ (.head _))) e h.ok).bitsOf (.head _)).spell 0 12
  rw [← sub_eq_zero.1 ((never gap ((abs_of_pos (two_pow_pos _)).trans_le (two_pow_le hκ)) (B := 2 ^ 70) (by simp only [Ex.val_add, Cell.val_number, pow_add _ S.tall, abs_le] at *; omega)).resolve_left (two_pow_pos _).ne')]
  have f1 := F1 _ yh; have f2 := F2 _ ym; have n0 := N _ ym _ yh
  refine ⟨fun m f n => ?_, fun m z _ v hv => ?_⟩
  · replace m : J := mem_Ico.1 m
    simp only [gaps, Sampler.raced, Manner.gap, ← f, ← n, if_pos m, entered] at *
    generalize y t / S.heats = a, y t % S.heats = b at *
    refine add_le_add_left (add_le_add (largest_le (by omega) fun u hu => ?_) (mul_le_mul_of_nonneg_left (largest_le m0 fun u hu => ?_) (by omega))) _
    · have := F1 u hu; have := Q1 u hu; have := (N 0 m0 u hu).1; simp only [Manner.heatRow]; split_ifs at * <;> omega
    · have := F2 u hu; have := Q2 u hu; have := (N u hu _ yh).2.1; simp only [Manner.memberRow]; split_ifs at * <;> omega
  replace m : ¬J := fun k => m (mem_Ico.2 k); rw [rank_eq, if_neg (hot <| ranked_is ·.1 |>.1), add_zero]
  have vh : v % S.heats < S.heats := Nat.mod_lt _ (by omega)
  have i := (first_spec S.members fun m => S.lifted W.weights (fed x t) (S.heats * m + y t % S.heats)).1 m0
  have a := Int.ediv_le_ediv (two_pow_pos S.low) (le_largest (fun m => S.lifted W.weights (fed x t) (S.heats * m + v % S.heats)) (Nat.div_lt_of_lt_mul (l ▸ hv.trans_le A.ok.2.2.1.2.2.1)))
  have := F1 _ vh; have := Q1 _ vh; have := F2 _ i; have := Q2 _ i; have := N _ i _ vh; have := two_pow_pos (S.width - 1 - S.low)
  have b := lifted_div w0 W.weights (fed x t) v; have b' := lifted_div w0 W.weights (fed x t) (y t)
  simp only [if_neg m, Manner.runner, Nat.cast_zero, zero_mul, add_zero, scaled_div, Manner.top, FlashProve.largest, Nat.div_add_mod, if_pos hv] at *
  split_ifs at b' <;> omega
end KL.Ends.Model
