-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixExpertsVals.lean: the values of the experts' sums and rules at a token whose picks are known. -/
import KL.MixExperts
import KL.MixSites
set_option exponentiation.threshold 1100
namespace KL.Bf16
open Finset Function Spec Nemotron Dy
open Ints (Here)
variable {W L : World} {e : Env} {B : Batch} {Z : Frame} {a s t i : ℕ} {S : Starts} {w : Layer} {x : Dy} {X : ℕ → ℚ}
theorem Words.field_is {t : Words} {D} (h : t.rules.Hold L) (he : Ok e) (n : 0 < t.n) (free : ∀ k j, vals (update (update e (word t.n) k) lane j) t.ixs = vals e t.ixs) (b : Beside D W L) (m : powers 31 :: t.data ⊆ D) :
    ∀ f ∈ t.fields, f.2.1 + f.2.2 ≤ t.n → L ⟨.long, t.layer, t.key ++ "/" ++ f.1⟩ (vals e t.ixs) = Spec.spell (t.bit L e) (32 * f.2.1) (32 * f.2.2) := fun f hf le => by
  have z := (h e he).exact.zero _ (List.mem_map_of_mem hf)
  obtain ⟨r, le⟩ := Nat.exists_eq_add_of_le le
  rw [val_sub, Words.spell, Words.sum n free, sum_congr rfl (g := fun k => if 32 * f.2.1 ≤ k ∧ k < 32 * f.2.1 + 32 * f.2.2 then ((2 ^ (k - 32 * f.2.1) * t.bit L e k : ℤ) : ℚ) else 0) fun k hk => by
      have := mem_range.1 hk
      rw [val_mul, val_power b ((he.update (by simp; omega)).update (by simp; omega)) (m (.head _)), Dy.val_leaf, b.data _ (m (.tail _ (List.mem_map_of_mem hf))) _ (by simp [wordData]; omega)]
      simp [wordData]; split_ifs <;> first | omega | rfl | (rw [← pow_add, mul_comm]; congr 2; omega),
    show t.n * 32 = 32 * f.2.1 + 32 * f.2.2 + 32 * r by omega, sum_range_add, sum_range_add, sum_eq_zero fun k m => if_neg (by have := mem_range.1 m; omega),
    sum_eq_zero (s := Finset.range (32 * r)) fun k m => if_neg (by omega), sum_congr rfl fun k m => if_pos (by have := mem_range.1 m; omega)] at z
  simp only [field, val_long, Nat.add_sub_cancel_left, pow_zero, div_one, zero_add, add_zero, sub_eq_zero, ← Int.cast_sum, Int.cast_inj] at z
  exact z
namespace Mix.Experts
variable {E : Experts} {c : ℕ → ℕ}
/-- The worlds, and the stream of one token. -/
structure Token [Reach] (E : Experts) (Z : Frame) (B : Batch) (S : Starts) (W L : World) (i : ℕ) (w : Layer) (x : Dy) (a s t : ℕ) (X : ℕ → ℚ) : Prop extends (E.part Z).Ground Z B "norm2" "numbers2" S W L i w x where
  (fine : E.ok) (row : ∀ e, Here B a s t e → x.val L e = X (e Z.d))
  bits : ∀ e, Ok e → (lives i).val L e = w "live" [e turn]
def Hot (E : Experts) (L : World) (i a s t : ℕ) (c : ℕ → ℕ) : Prop := ∀ p < E.chosen, c p < E.pool ∧ ∀ m < E.pool, L ⟨.cell, i, "picks"⟩ [0, a, s, t, p, m] = if m = c p then 1 else 0
abbrev field (L : World) (i : ℕ) (key : String) (l : List ℕ) (name : String) : ℤ := L ⟨.long, i, key ++ "/" ++ name⟩ l
theorem seats : E.pool ≤ E.seat.top + 1 := by simp; omega
theorem Fit.count (h : E.Fit w) (ok : E.ok) : (0 < E.count w ∧ E.count w ≤ E.chosen) ∧ ∀ p < E.chosen, w "live" [p] = (if p < E.count w then 1 else 0) ∧ w "scale" [p] = if p < E.count w then w "scale" [0] else 0 := by
  obtain ⟨⟨k, k0, h⟩, -⟩ := h; have := ok.1
  rw [show E.count w = min k E.chosen by rw [Experts.count, ← card_range (min ..)]; exact congrArg _ (Finset.ext fun p => by
    rw [mem_filter, mem_range, mem_range, lt_min_iff, and_comm]; exact and_congr_left fun m => by simp [h p (by omega)])]
  exact ⟨by omega, fun p m => by rw [(h p (by omega)).2, (h p (by omega)).1]; simp [m]⟩
theorem across {k} (l : k ≤ E.chosen) (h : ∀ p, p + 1 < k → c p < c (p + 1)) {f : ℕ → ℚ} (F : ℕ → ℚ) (v : ∀ p < E.chosen, f p = if p < k then F (c p) else 0) : ∑ p ∈ range E.chosen, f p = ∑ j ∈ (range k).image c, F j := by
  rw [sum_image (rising h), sum_congr rfl fun p m => v p (mem_range.1 m), ← sum_filter]; exact sum_congr (Finset.ext fun p => by simp; omega) fun _ _ => rfl
/-- The scores and ranks of all seats. -/
def scored (E : Experts) (Z : Frame) (w : Layer) (X : ℕ → ℚ) (j : ℕ) : ℚ := logistic (if j < E.pool then line Z.width (second Z w X) (w "sorter") [j] else 0)
def ranked (E : Experts) (Z : Frame) (w : Layer) (X : ℕ → ℚ) (y : ℚ) (j : ℕ) : ℚ := E.scored Z w X j + if j < E.pool then ∑ k ∈ range 4, w "bonus" [j, k] - y else -1
theorem ranked_is (y j) : (j < E.pool → E.scored Z w X j = score Z w X j ∧ E.ranked Z w X y j = key Z w X j - y) ∧ (E.pool ≤ j → -1 ≤ E.ranked Z w X y j ∧ E.ranked Z w X y j < 0) :=
  ⟨fun l => by simp [ranked, scored, score, key, l, add_sub_assoc], fun l => by simp [ranked, scored, l.not_gt, (logistic_is 0).2.1, logistic_zero]⟩
theorem ranked_upTo (y m) : upTo (E.seat.top + 1) (E.ranked Z w X y) 0 m = upTo E.pool (key Z w X) y m := Finset.ext fun j => by
  have := @seats E; have r := ranked_is (E := E) (Z := Z) (w := w) (X := X) y j
  simp only [upTo, mem_filter, mem_range]; by_cases c : j < E.pool
  exacts [by rw [(r.1 c).2, sub_pos, sub_eq_zero, and_iff_right c, and_iff_right (by omega)], by have := (r.2 (by omega)).2; simp [c, this.ne, this.le]]
namespace Token
variable [Reach] (C : Token E Z B S W L i w x a s t X) (H : Here B a s t e)
include C
theorem both : Beside (longData Z B ++ E.longs Z B) W L := ⟨C.same, List.forall_mem_append.2 ⟨C.long.data, C.longs.data⟩⟩
omit C in
theorem has : let D := longData Z B ++ E.longs Z B; (powers E.seat.top ∈ D ∧ powers E.member.top ∈ D) ∧ powers 31 :: (rankWords B i).data ⊆ D ∧ powers 31 :: (E.pickWords B i).data ⊆ D := by
  have p (n) (m : n ∈ [E.seat.top, E.member.top]) : powers n ∈ longData Z B ++ E.longs Z B := if c : n ∈ [31, Z.seat.top, Z.expert.top] then List.mem_append_left _ (by
      simp only [longData, List.append_assoc]; exact List.mem_append_left _ (List.mem_map_of_mem (f := powers) c))
    else List.mem_append_right _ (List.mem_append_left _ (.tail _ (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_eraseDups.2 m, decide_eq_true c⟩))))
  exact ⟨⟨p _ (.head _), p _ (.tail _ (.head _))⟩, List.cons_subset.2 ⟨.head _, fun _ m => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ m))⟩,
    List.cons_subset.2 ⟨.head _, fun _ m => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ m))⟩⟩
theorem told (he : Ok e) : E.first.val L e = (if e E.pick = e turn then 1 else 0) ∧ (datum "experts/before" [E.pick, E.before]).val L e = (if e E.pick = e E.before + 1 then 1 else 0) ∧
    (datum "experts/number" [E.member]).val L e = e E.member ∧ (datum "experts/spare" [E.seat]).val L e = if E.pool ≤ e E.seat then 1 else 0 := by
  have d q (m : q ∈ E.data) (k : q.1.kind ≠ .long) l y := (congrFun (C.same _ k) l).trans (C.own.data q m l y)
  have p := d _ (.head _) nofun [e E.pick, e turn] (.cons (he _) (.cons (he _) .nil)); have q := d _ (.tail _ (.head _)) nofun [e E.pick, e E.before] (.cons (he _) (.cons (he _) .nil))
  have r := d _ (.tail _ (.tail _ (.head _))) nofun [e E.member] (.cons (he _) .nil); have u := d _ (.tail _ (.tail _ (.tail _ (.head _)))) nofun [e E.seat] (.cons (he _) .nil)
  simp [first, datum, p, q, r, u]
include H
theorem lt : e E.pick < E.chosen ∧ e E.before < E.chosen ∧ e E.member < E.pool := by have := C.fine.1; have := H.ok E.pick; have := H.ok E.before; have := H.ok E.member; simp at *; omega
theorem times_is (key lines) {gain} (g : (gain, each [Z.d]) ∈ Bf16.shapes Z i ++ E.shapes Z := by simp [Bf16.shapes, shapes, each]) (m : (key, lines ++ each [Z.d]) ∈ E.shapes Z := by listed) (free : ∀ k, vals (update e Z.d k) lines = vals e lines := by simp [fellows]) :
    (times Z i (given Z B i x gain) key lines).val L e = line Z.width (gained Z w X gain) (w key) (vals e lines) :=
  total_here H Z.d (Nat.sub_add_cancel C.sizes.1) fun k _ H => by
    rw [val_mul, given, normed_forced C.long C.sizes.1 C.normed C.row (C.weights ("numbers2", _) (by simp [Bf16.shapes, each])) ((List.mem_append.1 g).elim (C.weights _) (C.mine _)) _ H, C.mine _ m _ H.ok]; simp [free, gained]
theorem at_pick {y : Dy} {f : ℕ → ℚ} (h : ∀ k < 32, y.val L (update e turn k) = f k) : (Dy.sum turn (E.first * y)).val L e = f (e E.pick) :=
  (total_here H turn rfl (f := fun k => if e E.pick = k then f k else 0) fun k m G => by rw [val_mul, (C.told G.ok).1, h k m]; simp).trans (by have := C.lt H; have := C.fine.1; simp; omega)
theorem live_is : (E.live i).val L e = w "live" [e E.pick] ∧ (E.scale i).val L e = w "scale" [e E.pick] :=
  ⟨C.at_pick H (f := (w "live" [·])) fun k m => by rw [C.bits _ (H.ok.update (by simp; omega)), update_self], C.at_pick H (f := (w "scale" [·])) fun k m => by rw [C.mine ("scale", _) (by listed) _ (H.ok.update (by simp; omega))]; simp⟩
theorem at_seat {y : Dy} {f : ℕ → ℚ} (h : ∀ k, Here B a s t (update e E.member k) → y.val L (update e E.member k) = f k) : (Dy.sum E.member (E.seated * y)).val L e = if e E.seat < E.pool then f (e E.seat) else 0 :=
  (total_here H _ (Nat.sub_add_cancel (C.lt H).2.2.bot_lt) (f := fun k => if k = e E.seat then f k else 0) fun k _ G => by rw [val_mul, h k G]; simp [seated]).trans (by simp)
theorem score_is : (E.scoreSum Z B i x).val L e = if e E.seat < E.pool then line Z.width (second Z w X) (w "sorter") [e E.seat] else 0 :=
  C.at_seat H (f := fun k => line Z.width (second Z w X) (w "sorter") [k]) fun k G => by rw [C.times_is G "sorter" _]; simp; rfl
theorem rank_is : (E.rankSum B i).val L e = (E.scores B i).value.val L e + if e E.seat < E.pool then ∑ j ∈ range 4, w "bonus" [e E.seat, j] - (field L i "rank" [a, s, t] "edge" / 2 ^ 175 - 2 ^ 131) else -1 := by
  rw [rankSum, val_sub, val_add, C.at_seat H (f := fun k => ∑ j ∈ range 4, w "bonus" [k, j] - (field L i "rank" [a, s, t] "edge" / 2 ^ 175 - 2 ^ 131)) fun k G => by
    rw [val_sub, total_here G piece rfl (f := (w "bonus" [k, ·])) fun j _ G => by rw [C.mine ("bonus", _) (by listed) _ G.ok]; simp]; reals [rankWords, G.tok]; rfl]
  have := H.ok E.seat; have := C.fine.1
  by_cases z : E.pool % 128 = 0
  · rw [if_pos z, val_zero, sub_zero, if_pos (by simp at *; omega), if_pos (by simp at *; omega)]
  rw [if_neg z, val_whole, (C.told H.ok).2.2.2]; split_ifs <;> first | omega | simp [sub_eq_add_neg]
theorem share_is : (E.shareSum B i).val L e = if e lap = 0 ∧ e turn < E.chosen then w "scale" [e turn] * field L i "rank" [a, s, t] "factor" * field L i "pick" [a, s, t, e turn] "score" / 2 ^ 199 else 0 := by
  rw [shareSum, val_mul, total_here H _ (Nat.sub_add_cancel C.fine.1.1) (f := fun p => if p = e turn then if e lap = 0 then w "scale" [p] * field L i "rank" [a, s, t] "factor" * field L i "pick" [a, s, t, p] "score" else 0 else 0) fun p _ G => by
    reals [turned, (C.told G.ok).1, (C.live_is G).2, rankWords, pickWords, G.tok]; simp [Ends.Model.is]; split_ifs <;> rfl]
  simp [div_eq_mul_inv, ite_and]; split_ifs <;> rfl
theorem ones_is : ((rankWords B i).pick "rank/ones").val L e = (∑ j ∈ range 1024, (rankWords B i).bit L e (1024 + j) : ℤ) := by
  rw [Words.pick, Words.sum (by simp [rankWords]) (by simp [rankWords]), sum_congr rfl (g := fun k => (((rankWords B i).bit L e k * if 1024 ≤ k ∧ k < 2048 then 1 else 0 : ℤ) : ℚ)) fun k hk => by
      have : k < 5120 := mem_range.1 hk
      simp [Nat.div_add_mod, show L ⟨.long, 0, "rank/ones"⟩ [k] = _ from C.longs.data _ (.head _) [k] (by simp [ones]; omega), ones, -mul_ite],
    ← Int.cast_sum, show (rankWords B i).n * 32 = 1024 + 1024 + 3072 from rfl, sum_range_add, sum_range_add, sum_eq_zero fun k m => by rw [if_neg (by have := mem_range.1 m; omega), mul_zero],
    sum_eq_zero (s := range 3072) fun k _ => by rw [if_neg (by omega), mul_zero], sum_congr rfl fun k m => by rw [if_pos (by have := mem_range.1 m; omega), mul_one], zero_add, add_zero]
theorem spelled {y : Dy} {b : ℕ → ℤ} (h : ∀ k, Here B a s t (update e E.seat k) → y.val L (update e E.seat k) = b k) : (Dy.sum E.seat (y * power E.seat)).val L e = spell b 0 (E.seat.top + 1) :=
  (total_here H _ rfl fun k _ G => by rw [val_mul, val_power C.both G.ok (has (i := 0)).1.1, h k G, update_self]).trans (by simp [spell, mul_comm])
variable (P : Hot E L i a s t c)
include P
theorem at_member {v : Var} (hv : v = E.pick ∨ v = E.before) {y : Dy} {f : ℕ → ℚ} (h : ∀ k, Here B a s t (update e E.member k) → y.val L (update e E.member k) = ((E.picks B i v).plane 0).val L (update e E.member k) * f k) :
    (Dy.sum E.member y).val L e = f (c (e v)) := by
  have l : e v < E.chosen := by rcases hv with rfl | rfl; exacts [(C.lt H).1, (C.lt H).2.1]
  rw [total_here H _ (Nat.sub_add_cancel (C.lt H).2.2.bot_lt) (f := fun k => if k = c (e v) then f k else 0) fun k m G => by
    rw [h k G, show Ex.val _ _ _ = L ⟨.cell, i, "picks"⟩ [0, a, s, t, e v, k] by rcases hv with rfl | rfl <;> simp [picks, Cell.bits, H.card, H.slot, H.row], (P _ l).2 k m]; simp]
  simp [(P _ l).1]
theorem place_is {v : Var} (hv : v = E.pick ∨ v = E.before) : (E.place B i v).val L e = c (e v) :=
  C.at_member H P hv (f := (·)) fun k G => by rw [val_mul, val_whole, (C.told G.ok).2.2.1, update_self, mul_comm, val_whole]; rfl
theorem rise_is (h : ∀ e, Here B a s t e → (E.rows B i).value.val L e = Experts.row Z w X (e E.entry)) : (E.riseSum B i).val L e = E.rise Z w X (c (e E.pick)) (e E.neuron) :=
  C.at_member H P (.inl rfl) (f := (E.rise Z w X · (e E.neuron))) fun k G => by
    rw [rise, mul_sum]; exact total_here G _ (Nat.sub_add_cancel C.fine.2.1.1) fun n _ U => by reals [h _ U, C.mine ("picked_up", each [E.member, E.entry, E.neuron]) (by listed) _ U.ok, hot]; simp [picks, Cell.bits]; ring
theorem total_is {q : ℕ → ℕ → ℚ} (h : ∀ e, Here B a s t e → (E.squares B i).value.val L e = q (e E.pick) (e E.neuron)) :
    (E.totalSum B i).val L e = ∑ p ∈ range E.chosen, field L i "pick" [a, s, t, p] "share" / 2 ^ 133 * ∑ n ∈ range E.picked, q p n * w "picked_down" [c p, n, e E.entry] :=
  total_here H _ (Nat.sub_add_cancel C.fine.1.1) fun p _ H => (C.at_member H P (.inl rfl) (f := fun k => field L i "pick" [a, s, t, p] "share" / 2 ^ 133 * ∑ n ∈ range E.picked, q p n * w "picked_down" [k, n, e E.entry]) fun k G => by
    rw [mul_sum, mul_sum]
    exact total_here G _ (Nat.sub_add_cancel C.fine.2.2.1.1) fun n _ U => by reals [h _ U, C.mine ("picked_down", each [E.member, E.neuron, E.entry]) (by listed) _ U.ok, pickWords, U.tok, hot]; simp [picks, Cell.bits, field]; ring).trans (by rw [update_self])
/-- **The rules on ranks and words**, as numbers. -/
theorem ranking_is {σ g : ℕ → ℚ} {ρ : ℕ → ℕ → ℚ} (h : ∀ e, Here B a s t e → (E.scores B i).value.val L e = σ (e E.seat) ∧ (((E.ranks B i).form rankEntry.zero).val L e = (if g (e E.seat) = 0 then 1 else 0) ∧
      ((E.ranks B i).form (.plane 0)).val L e = if g (e E.seat) < 0 then 1 else 0) ∧ (shares B i).value.val L e = ρ (e lap) (e turn)) :
    let T := field L i "rank" [a, s, t]; let O p := field L i "pick" [a, s, t, p]; let p := e E.pick; let u p := w "live" [p]
    (E.ranking B i).map (·.val L e) = [0, 0, c p - (if p = 0 then 0 else c (p - 1) + u p) - O p "rise", c p - (E.pool - 1) * (1 - u p) - O p "seat", (∑ j ∈ range 1024, (rankWords B i).bit L e (1024 + j) : ℤ) - 1,
      T "lower" + T "spare" + 1 - T "last", spell (fun j => if g j = 0 then 1 else 0) 0 (E.seat.top + 1) - T "lower" - T "last" * (1 + 2 * T "higher"),
      ∑ p ∈ range E.chosen, (2 ^ c p - 2 ^ (E.pool - 1) * (1 - u p)) - spell (fun j => 1 - (if g j < 0 then 1 else 0) - if g j = 0 then 1 else 0) 0 (E.seat.top + 1) - T "lower" - T "last",
      O p "score" / 2 ^ 175 - σ (c p), T "total" - ∑ p ∈ range E.chosen, u p * O p "score" - 2 ^ 109, T "factor" * T "total" + T "under" - 2 ^ 199, T "under" + T "over" + 1 - T "total",
      O p "share" / 2 ^ 133 - ρ 0 p] := by
  have n := C.fine.1; have l := C.lt H
  have y1 := C.at_member H P (.inl rfl) (y := E.hot B i) (f := 1) fun _ _ => by simp [hot]
  have y2 := total_here (L := L) H E.before (Nat.sub_add_cancel n.1) (x := datum "experts/before" [E.pick, E.before] * (E.place B i E.before + E.live i)) (f := fun k => if k = e E.pick - 1 then if e E.pick = 0 then 0 else c k + w "live" [e E.pick] else 0)
    fun k _ G => by rw [val_mul, val_whole, (C.told G.ok).2.1, val_add, C.place_is G P (.inr rfl), (C.live_is G).1]; simp; split_ifs <;> first | rfl | omega
  have y3 := C.spelled H (y := (E.ranks B i).form rankEntry.zero) (b := fun j => if g j = 0 then 1 else 0) fun k G => by rw [val_whole, (h _ G).2.1.1, update_self]
  have y4 := C.spelled H (y := 1 - (E.ranks B i).form (.plane 0) - (E.ranks B i).form rankEntry.zero) (b := fun j => 1 - (if g j < 0 then 1 else 0) - if g j = 0 then 1 else 0) fun k G => by
    reals [(h _ G).2.1]; push_cast; rfl
  have y5 := total_here (L := L) H E.pick (Nat.sub_add_cancel n.1) (x := sum E.member (E.hot B i * power E.member) - two (E.pool - 1) * (1 - E.live i)) (f := fun p => 2 ^ c p - 2 ^ (E.pool - 1) * (1 - w "live" [p])) fun p _ G => by
    reals [(C.live_is G).1, C.at_member G P (.inl rfl) (y := E.hot B i * power E.member) (f := (2 ^ ·)) fun k U => by rw [val_mul, val_power C.both U.ok (has (i := 0)).1.2, update_self, hot, val_whole],
      show (E.pool - 1 : ℤ) = (E.pool - 1 : ℕ) by omega, zpow_natCast]
  have y6 : (Dy.sums [E.member, E.seat] (E.hot B i * E.seated * (E.scores B i).value)).val L e = _ := C.at_member H P (.inl rfl) (f := σ) fun k G =>
    (total_here G _ rfl (f := fun j => if k = j then ((E.picks B i E.pick).plane 0).val L (update e E.member k) * σ j else 0) fun j _ U => by reals [(h _ U).1, hot, seated]; simp [picks, Cell.bits]).trans (by
      have := (C.lt G).2.2; have := @seats E; rw [sum_ite_eq, if_pos (by simp at *; omega)])
  have y7 := total_here (L := L) H E.pick (Nat.sub_add_cancel n.1) (x := E.live i * (E.pickWords B i).field "score") (f := fun p => w "live" [p] * field L i "pick" [a, s, t, p] "score") fun p _ G => by reals [(C.live_is G).1, pickWords, G.tok]
  have y8 : (Dy.sums [lap, turn] (E.turned * (shares B i).value)).val L e = ρ 0 (e E.pick) := (total_here H lap rfl (f := fun k => if k = 0 then ρ 0 (e E.pick) else 0) fun k _ G =>
    (show _ = (Dy.sum turn (E.first * (Ends.Model.is lap 0 * (shares B i).value))).val L _ by simp [turned, mul_assoc]).trans ((C.at_pick G (f := fun j => if k = 0 then ρ k j else 0) fun j m => by
      rw [val_mul, (h _ (G.update turn (by simp; omega))).2.2]; simp [Ends.Model.is]).trans (by simp +contextual))).trans (by simp)
  rw [sum_ite_eq', if_pos (mem_range.2 (by omega))] at y2
  simp only [ranking, List.map_cons, List.map_nil, val_sub, y1, y2, y3, y4, y5, y6, y7, y8, C.ones_is H, C.place_is H P (.inl rfl), C.bits e H.ok, C.mine ("live", each [turn]) (by listed) e H.ok]
  reals [(C.live_is H).1, rankWords, pickWords, H.tok, Ex.val_num, vals_each, div_eq_mul_inv]; simp [field]
end Token
end Mix.Experts
end KL.Bf16
