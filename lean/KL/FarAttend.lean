-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarAttend.lean: the far function's attention is forced. -/
import KL.FarWeights
set_option exponentiation.threshold 900
namespace KL.Far
open Finset Function Spec Nemotron Bf16 Dy
open Ints (Here)
open Nemotron.Axis (keyspan)
variable {P : Setting} {Z : Frame} {B : Seats} {Y : Plan} {a s t i f τ : ℕ} {W L : World} {e : Env} {w : Layer} {x : Dy}

/-- The worlds have the public tensors, and the long one has the numbers w of layer i. -/
structure Ground (P : Setting) (Z : Frame) (B : Seats) (Y : Plan) (W L : World) (i : ℕ) (w : Layer) : Prop where
  ok : P.ok Z B
  admits : B.admits Y
  known : Known P B Y L
  long : Beside (longData P Z B) W L
  weights : ∀ q ∈ shapes Z i, ∀ e, Ok e → (weights i q.1 q.2).val L e = w q.1 (vals e q.2)
theorem Ground.basis (C : Ground P Z B Y W L i w) : Basis Z B.toBatch W L i w :=
  ⟨C.ok.1, ⟨C.long.same, fun q m => C.long.data q (List.mem_append_left _ (List.mem_append_left _ m))⟩, fun q m => C.weights q (List.mem_append_left _ m)⟩
/-- The rules up to the scores. -/
structure Early (P : Setting) (Z : Frame) (B : Seats) (i : ℕ) (x : Dy) (L : World) : Prop where
  norm : (normRules Z B.toBatch i "norm1" "numbers1" x).Hold L
  given : (exactly (given Z B i x)).Hold L
  q : (unread (queries Z B i) (querySum Z B i)).Hold L
  k : (unread (keys Z B i) (keySum Z B i)).Hold L
  v : (valuePlate Z B i x).loose.Hold L
  bounding : (bounding P Z B i).Hold L
  tq : (ties P i (queries Z B i) 14 (.sum Z.source (picked Z B i * lift Z B i))).Hold L
  tk : (ties P i (keys Z B i) 28 (-lift Z B i)).Hold L
theorem Early.of (h : ∀ R ∈ earlyRules P Z B i x, R.Hold L) : Early P Z B i x L ∧ (needs P Z B i).Hold L ∧ (tabled P Z B i).Hold L := by
  simp only [earlyRules, List.forall_mem_cons] at h
  obtain ⟨n, z, q, k, v, N, T, tq, tk, -⟩ := h
  exact ⟨⟨n, z, q, k, v, Rules.Hold.of_all (fun e he => (N e he).plain) (.tail _ (.tail _ (.head _))), tq, tk⟩, fun e he => (N e he).plain, fun e he => (T e he).plain⟩
/-- The place of row t of the request that begins with chunk f. -/
abbrev Row (B : Seats) (f t : ℕ) (e : Env) : Prop := Here B.toBatch (B.cardOf (f + t / B.rows)) (B.slotOf (f + t / B.rows)) (t % B.rows) e
/-- The first n rows from chunk f on are those of its request. -/
def Owns (B : Seats) (Y : Plan) (f n : ℕ) : Prop := ∀ t < n, f + t / B.rows < B.count ∧ B.owner Y (f + t / B.rows) = f
def scoreOf (Z : Frame) (w : Layer) (q k : ℕ → ℕ → ℕ → ℚ) (t h j : ℕ) : ℤ := ∑ c ∈ range 128, near (q t h c * source Z w h (k j · c) / 8 * 2 ^ 15)
theorem turned_sum (K : Fixed P B L) (H : Here B.toBatch a s t e) {turn point} {T : List ℕ → ℚ} (hT : ∀ k < 2, ∀ j < 2, T [t, e pair, k, j] = L ⟨.long, i, turn⟩ [t, e pair, k, j] / 2 ^ point) {y : Dy} {F : ℚ} {A : ℕ → ℚ}
    (hy : ∀ j < 2, y.val L (update e other j) = (turning B i turn point).val L (update e other j) * F * A (2 * e pair + j)) : (Dy.sum other y).val L e = F * turned T t A (2 * e pair + e side) := by
  have r : 32 * e B.span + e pos = t := H.row
  rw [total_here H other rfl fun j m _ => hy j m]
  rcases show e side = 0 ∨ e side = 1 by have := H.ok side; simp at this; omega with q | q <;>
    simp [sum_range_succ, turned, turning, Dy.val, datum, q, r, K.rotation, hT, show (2 * e pair + 1) / 2 = e pair by omega] <;> ring
variable (C : Ground P Z B Y W L i w)
include C
theorem row_of {n} (h : Owns B Y f n) (ht : t < n) (H : Row B f t e) : B.number (e B.card) (e B.slot) = f + t / B.rows ∧ B.request Y (e B.card) (e B.slot) = f ∧ B.part Y (e B.card) (e B.slot) = t / B.rows := by
  have k := h t ht; have u : B.number (e B.card) (e B.slot) = f + t / B.rows := by rw [H.card, H.slot, C.ok.2.1.number_seat]
  have v : B.request Y (e B.card) (e B.slot) = f := by rw [Seats.request, u, k.2]
  exact ⟨u, v, by rw [Seats.part, u, v, Nat.add_sub_cancel_left]⟩
theorem heating_val (short : ∀ k < 256, ∀ j < 2, (L ⟨.long, i, "heat/short"⟩ [k, j] : ℚ) / 2 ^ 16 = w "heat" [k, j]) (he : Ok e) (ht : t = B.part Y (e B.card) (e B.slot) * B.rows + row B.toBatch e) : (heating B i).val L e = heat B.rows w t := by
  have r := rows_lt C.ok he; have o := C.ok.2.1; have s0 := o.2.2.1; have pt := o.part_lt C.admits r.2.2.1 r.2.2.2.1; have := o.2.2.2.2.2.1
  have last : (row B.toBatch e + 1) / B.rows < 2 := Nat.div_lt_of_lt_mul (by omega)
  have is : (t + 1) / B.rows = B.part Y (e B.card) (e B.slot) + (row B.toBatch e + 1) / B.rows := by rw [ht, add_assoc, mul_comm, Nat.mul_add_div o.rows_pos]
  have h (k) (m : k < 2) (x) (m' : x < 256) := C.known.heated (B.slots * e B.card + e B.slot) (by unfold Seats.count; nlinarith [r.2.2.1, r.2.2.2.1]) k m x m'
  rw [Nat.mul_add_div s0, Nat.mul_add_mod, Nat.div_eq_of_lt r.2.2.2.1, Nat.mod_eq_of_lt r.2.2.2.1, add_zero] at h
  have l (k) (m : k < 2) := C.known.last _ (he B.span) _ (Nat.lt_succ_of_le (he pos)) k m
  rw [heating, sums_cons, val_sum, sum_congr rfl (g := fun k => if k = (t + 1) / B.rows then w "heat" [k, 0] + w "heat" [k, 1] else 0) fun k m => by
    have m : k < 256 := mem_range.1 m
    have (j : Env) : (Ix.on [B.card, B.slot, Far.last]).val j = 2 * (B.slots * j B.card + j B.slot) + j Far.last := by simp [Ix.val, volume, tops, Batch.slot, Nat.sub_add_cancel s0]; ring
    have h0 := h 0 two_pos k m; rw [add_zero] at h0
    simp [sum_range_succ, datum, this, h0, h 1 one_lt_two k m, l, ← short k m, truth, is, row] at last ⊢
    interval_cases (32 * e B.span + e pos + 1) / B.rows <;> simp <;> split_ifs <;> simp]
  rw [sum_ite_eq', if_pos (by simp; omega), heat, min_eq_left (by omega)]
variable {X : ℕ → ℕ → ℚ}
theorem sums_are (nr : (normRules Z B.toBatch i "norm1" "numbers1" x).Hold L) (z : (exactly (given Z B i x)).Hold L) {n} (hn : Owns B Y f n) (ht : t < n) (hx : ∀ e, Row B f t e → x.val L e = X t (e Z.d)) (H : Row B f t e) : let c := 2 * e pair + e side
    (querySum Z B i).val L e = heat B.rows w t * turned (w "turn_q") (t % B.rows) (line Z.width (input Z w X t) (w "q") [e Z.head, ·]) c ∧
    (keySum Z B i).val L e = turned (w "turn_k") (t % B.rows) (line Z.width (input Z w X t) (w "k") [e Z.source, ·]) c ∧ (times Z i (first Z B.toBatch i x) "v" (channel Z.source)).val L e = line Z.width (input Z w X t) (w "v") [e Z.source, c] := by
  have n : ∀ e, _ → (first Z B.toBatch i x).val L e = input Z w X t _ := normed_forced C.basis.long C.ok.1.1 nr hx (C.basis.weights ("numbers1", _) (by simp [Bf16.shapes, each])) (C.basis.weights ("gain1", _) (by simp [Bf16.shapes, each]))
  have z {e} (he : Ok e) := zeros (z e he); simp only [given, common, List.forall_mem_cons, val_sub, sub_eq_zero] at z
  have y (j) (hj : j < 2) := by
    have H := H.update side (i := j) (by simp; omega); have z := z H.ok
    rw [val_times C.basis H n "q" (channel Z.head) (by simp [Bf16.shapes, each]), val_times C.basis H n "k" (channel Z.source) (by simp [Bf16.shapes, each])] at z
    exact And.intro z.1 z.2.1
  have at' (k) (hk : k < 2) (j) (hj : j < 2) := ((H.ok.update (v := Z.turn) (i := t % B.rows) (by have := C.ok.2.2.1; have := Nat.mod_lt t C.ok.2.1.rows_pos; simp; omega)).update (v := trig) (i := k) (by simp; omega)).update (v := half) (i := j) (by simp; omega)
  have tw (turn) (m : (turn, each [Z.turn, pair, trig, half]) ∈ shapes Z i) (k hk j hj) := C.weights _ m _ (at' k hk j hj)
  have r := row_of C hn ht H
  refine ⟨turned_sum C.known.toFixed H (i := i) (turn := "turn_q/short") (point := 117) (fun k hk j hj => ?_) fun j m => ?_, (turned_sum C.known.toFixed H (i := i) (turn := "turn_k") (point := 133) (F := 1) (fun k hk j hj => ?_) fun j m => ?_).trans (one_mul _),
    by rw [val_times C.basis H n "v" _ (by simp [Bf16.shapes, each])]; simp [channel]⟩
  · simpa using ((z (at' k hk j hj)).2.2.1.trans (tw _ (by simp [shapes, Bf16.shapes]) k hk j hj)).symm
  · rw [val_mul, val_mul, heating_val C (t := t) (fun k hk j hj => ?_) (H.update other (i := j) (by simp; omega)).ok (by simp [r.2.2, H.row, Nat.div_add_mod'])]
    · have := (y j m).1; simp [plainSums, channel] at this; simp [plainSums, channel, this]
    have o := (ok_zero.update (v := warmth) (Nat.le_of_lt_succ hk)).update (v := portion) (Nat.le_of_lt_succ hj)
    simpa using (z o).2.2.2.1.trans (C.weights ("heat", each [warmth, portion]) (by simp [shapes, farShapes]) _ o)
  · simpa [weights] using (tw "turn_k" (by simp [shapes, Bf16.shapes]) k hk j hj).symm
  · have := (y j m).2; simp [plainSums, channel] at this; simp [plainSums, channel, this]
theorem copies_of (z : (exactly (common Z B i)).Hold L) (he : Ok e) : (∀ g < Z.sources, (onAt L i (e B.card) (e Z.head) g : ℚ) = w "heard" [e Z.head, g] ∧ (picks Z i).val L (update e Z.source g) = w "heard" [e Z.head, g]) ∧ (farAt L i (e B.card) : ℚ) = w "far" [0, 0] := by
  have z {e} (he : Ok e) := (zeros (z e he)); simp only [common, List.forall_mem_cons, val_sub, sub_eq_zero] at z
  refine ⟨fun g m => ?_, ?_⟩
  · have o := he.update (v := Z.source) (Nat.le_sub_one_of_lt m); have o' := o.update (v := spare) (Nat.zero_le _)
    have u {e} (o : Ok e) := (z o).2.2.1.trans (C.weights ("heard", each [Z.head, Z.source]) (by simp [shapes, farShapes]) _ o)
    exact ⟨by simpa [copies, Cell.bits, onAt] using (z o').2.2.2.1.trans (u o'), by simpa using u o⟩
  · have o := ((he.update (v := Z.head) (Nat.zero_le _)).update (v := Z.source) (Nat.zero_le _)).update (v := spare) (Nat.zero_le _)
    refine Eq.trans (by simp [copies, Cell.bits, farAt]) ((z o).2.2.2.2.1.trans ?_)
    simpa [weights] using C.weights ("far", each [number, piece]) (by simp [shapes, farShapes]) _ ok_zero
omit C in
theorem common_of (z : (exactly (given Z B i x)).Hold L) : (exactly (common Z B i)).Hold L := fun e he => ⟨⟨nofun, nofun, nofun⟩, fun a m => zeros (z e he) a (.tail _ (.tail _ m)), nofun, nofun⟩
/-- Stores q and k with their codes, and their values at the rows of a request. -/
structure Valued (P : Setting) (Z : Frame) (B : Seats) (i : ℕ) (L : World) (f τ : ℕ) (vq vk : Env → ℚ) (q k : ℕ → ℕ → ℕ → ℚ) : Prop where
  common : (exactly (common Z B i)).Hold L
  bounding : (bounding P Z B i).Hold L
  tq : ∀ e, Ok e → Tied P i (queries Z B i) L e (vq e) 14 (.sum Z.source (picked Z B i * lift Z B i))
  tk : ∀ e, Ok e → Tied P i (keys Z B i) L e (vk e) 28 (-lift Z B i)
  values : ∀ r ≤ τ, ∀ e, Row B f r e → vq e = q r (e Z.head) (2 * e pair + e side) ∧ vk e = k r (e Z.source) (2 * e pair + e side)
theorem Valued.of {sq sk : Site} {q k} (T : sq.table = (queries Z B i).table ∧ sk.table = (keys Z B i).table) (st : ∀ e, Ok e → Stores sq L e ∧ Stores sk L e) (c : (exactly (Far.common Z B i)).Hold L) (b : (Far.bounding P Z B i).Hold L)
    (tq : (ties P i sq 14 (.sum Z.source (picked Z B i * lift Z B i))).Hold L) (tk : (ties P i sk 28 (-lift Z B i)).Hold L)
    (v : ∀ r ≤ τ, ∀ e, Row B f r e → worth sq L e = q r (e Z.head) (2 * e pair + e side) ∧ worth sk L e = k r (e Z.source) (2 * e pair + e side)) : Valued P Z B i L f τ (worth sq L) (worth sk L) q k :=
  ⟨c, b, fun e he => tie_of C.known.small T.1 (st e he).1 (least := 14) tq he, fun e he => tie_of C.known.small T.2 (st e he).2 (least := 28) tk he, v⟩
section
variable (h : Early P Z B i x L)
include h
theorem projected {n} (hn : Owns B Y f n) (ht : t < n) (hx : ∀ e, Row B f t e → x.val L e = X t (e Z.d)) (H : Row B f t e) : let c := 2 * e pair + e side
    turnedEntry.value ((queries Z B i).bits L e) = query Z B.rows w X t (e Z.head) c ∧ turnedEntry.value ((keys Z B i).bits L e) = key Z B.rows w X t (e Z.source) c ∧ (values Z B i).value.val L e = value Z w X t (e Z.source) c := by
  obtain ⟨n, z, q, k, v, -⟩ := h; have s := sums_are C n z hn ht hx H
  exact ⟨(unread_stored (q e H.ok)).trans (congrArg _ s.1), (unread_stored (k e H.ok)).trans (congrArg _ s.2.1), (stored ((v e H.ok).of_all (.head _)) (.tail _ (.head _))).trans (congrArg _ s.2.2)⟩
theorem Early.valued {n} (hn : Owns B Y f n) (ht : τ < n) (hx : ∀ r ≤ τ, ∀ e, Row B f r e → x.val L e = X r (e Z.d)) : Valued P Z B i L f τ (worth (queries Z B i) L) (worth (keys Z B i) L) (query Z B.rows w X) (key Z B.rows w X) :=
  .of C ⟨rfl, rfl⟩ (fun e he => ⟨stores ⟨rfl, le_rfl⟩ (h.q e he).plain, stores ⟨rfl, le_rfl⟩ (h.k e he).plain⟩) (common_of h.given) h.bounding h.tq h.tk fun r m _ H => have p := projected C h hn (m.trans_lt ht) (hx r m) H; ⟨p.1, p.2.1⟩
end
section
variable {vq vk : Env → ℚ} {q' k' : ℕ → ℕ → ℕ → ℚ} (h : Valued P Z B i L f τ vq vk q' k')
include h
/-- The codes give the score. -/
theorem fine_score {Q R} (hQ : Reads P L i (queries Z B i) Q) (hR : Reads P L i (keys Z B i) R) (he : Ok e) {g} (hg : g < Z.sources) (one : ∀ k < Z.sources, onAt L i (e B.card) (e Z.head) k = if k = g then 1 else 0)
    (same : B.request Y (e (keyCard B)) (e (keySlot B)) = B.request Y (e B.card) (e B.slot)) {q k : ℕ → ℚ} (hq : ∀ u < 64, ∀ v < 2, vq (update (update e pair u) side v) = q (2 * u + v))
    (hk : ∀ u < 64, ∀ v < 2, vk (update (update (atKey B (update e Z.source g)) pair u) side v) = k (2 * u + v)) :
    fineOf P Q R (vals e (tok B.toBatch [Z.head])) (vals e (keyIx B) ++ [g]) = ∑ c ∈ range 128, near (q c * k c / 8 * 2 ^ 15) := by
  obtain ⟨-, N, tq, tk, -⟩ := h
  unfold fineOf dot; refine sum_congr rfl fun c m => ?_
  have m := mem_range.1 m; have o := he.update (v := Z.source) (Nat.le_sub_one_of_lt hg); have ko := atKey_ok (B := B) o
  have two {e} (he : Ok e) := (he.update (v := pair) (i := c / 2) (by simp; omega)).update (v := side) (i := c % 2) (by simp; omega)
  have ek : vals (atKey B (update e Z.source g)) (tok B.toBatch [Z.source]) = vals e (keyIx B) ++ [g] := by simp [keyIx, -vals_tok]
  have cq := hQ _ (two he); have ck := hR _ (two ko)
  have wq := hq (c / 2) (by omega) (c % 2) (by omega); have wk := hk (c / 2) (by omega) (c % 2) (by omega)
  have lf {e} : (lift Z B i).val L e = spell (reachAt L i (vals e (tok B.toBatch [Z.source]))) 0 8 - 99 := by rw [lift, Ex.val_sub, Cell.val_number]; rfl
  have lq : (Ex.sum Z.source (picked Z B i * lift Z B i)).val L (update (update e pair (c / 2)) side (c % 2)) = (lift Z B i).val L (update e Z.source g) := by
    rw [Ex.val_sum, Frame.source_top, Nat.sub_add_cancel C.ok.1.2.2.2.2.1, ← sum_hot hg one fun k => (lift Z B i).val L (update e Z.source k)]; simp [lf]
  cases t : P.total
  · have s1 := same_at C.ok ko C.known N t C.admits (first := 0) (n := 8) (by omega) (List.mem_cons_of_mem _ (mem_else (by simp [t]) (by simp)))
    have s2 := same_at C.ok o C.known N t C.admits (first := 0) (n := 8) (by omega) (List.mem_cons_of_mem _ (mem_else (by simp [t]) (by simp)))
    rw [show atKey B (update e Z.source g) B.card = e (keyCard B) by simp [atKey], show atKey B (update e Z.source g) B.slot = e (keySlot B) by simp [atKey], same, atKey_other (by simp)] at s1
    rw [update_other (by simp), update_other (by simp)] at s2; replace s2 := s2.trans s1.symm
    have b := (reach_bits N t ko).spell 0 8
    have lk : (-lift Z B i).val L (update (update (atKey B (update e Z.source g)) pair (c / 2)) side (c % 2)) = -(lift Z B i).val L (update e Z.source g) := by rw [Ex.val_neg, lf, lf, s2]; simp
    have u := (tq _ (two he) _ cq.toCoded).2 t (by rw [lq, lf, s2, abs_le]; omega)
    have v := (tk _ (two ko) _ ck.toCoded).2 t (by rw [lk, lf, s2, abs_le]; omega)
    have x := cq.sizes; have y := ck.sizes
    erw [lq, wq] at u; erw [lk, wk] at v; rw [channel_at (v := Z.head) rfl (.inl rfl), Nat.div_add_mod] at u x; rw [channel_at (v := Z.source) rfl (.inr rfl), Nat.div_add_mod, ek] at v y
    simp only [Setting.order, t, Bool.false_eq_true, if_false] at x y ⊢
    exact (near_first t ⟨x.2.1, x.2.2.1⟩ ⟨y.2.1, y.2.2.1⟩ u v).symm
  · have u := (tq _ (two he) _ cq.toCoded).1 t; have v := (tk _ (two ko) _ ck.toCoded).1 t
    erw [wq] at u; erw [wk] at v; rw [channel_at (v := Z.head) rfl (.inl rfl), Nat.div_add_mod] at u; rw [channel_at (v := Z.source) rfl (.inr rfl), Nat.div_add_mod, ek] at v
    rw [u, v, if_pos rfl]; congr 1; norm_num; ring
omit h in
theorem visible (z : (exactly (common Z B i)).Hold L) {n} (hn : Owns B Y f n) (ht : τ < n) (H : Row B f τ e) (r4 : Alive P B Y e) (live : liveAt Z L i (e B.card) (e Z.head) = 1) {u} (ha : a < B.cards) (hs : s < B.slots) (hu : u < B.rows) :
    Open P Z B Y L i (withKey B e a s u) ∧ ¬Later P B (withKey B e a s u) ↔ ∃ j ∈ seen B.rows w τ, B.at' f j = [a, s, u] := by
  obtain ⟨r1, r2, r3⟩ := row_of C hn ht H
  have o := C.ok.2.1; have p := o.rows_pos; have far := (copies_of C z H.ok).2; have k := withKey_is (B := B) (e := e) (a := a) (s := s) (t := u)
  have d := Nat.div_add_mod' τ B.rows; have m := Nat.mod_lt τ p; have lt := (hn τ ht).1
  have near : u / P.g ≤ τ % B.rows / P.g ∧ ¬(τ % B.rows / P.g = u / P.g ∧ τ % B.rows < u) ↔ u ≤ τ % B.rows :=
    ⟨fun q => by_contra fun c => q.2 ⟨(Nat.div_le_div_right (not_le.1 c).le).antisymm q.1, not_le.1 c⟩, fun q => ⟨Nat.div_le_div_right q, fun c => by omega⟩⟩
  simp only [Open, Later, Same, Earlier, Alive, k.1, k.2.1, k.2.2.1, withKey_row, H.row, withKey_other (v := B.card) (by simp) (by simp) (by simp) (by simp), withKey_other (v := B.slot) (by simp) (by simp) (by simp) (by simp),
    withKey_other (v := Z.head) (by simp) (by simp) (by simp) (by simp), live, r1, r2, seen, mem_Icc, true_and, ← Int.cast_inj (α := ℚ) (n := 1), far, Int.cast_one]
  have cut {q} (h : q < B.rows) (c) : (c * B.rows + q) / B.rows = c ∧ (c * B.rows + q) % B.rows = q := by rw [mul_comm, Nat.mul_add_div p, Nat.mul_add_mod, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; exact ⟨rfl, rfl⟩
  constructor
  · rintro ⟨⟨-, ⟨q, q'⟩ | ⟨⟨q, q'⟩, z⟩⟩, y⟩
    · have := near.1 ⟨q', fun c => y ⟨q, c⟩⟩
      exact ⟨τ / B.rows * B.rows + u, ⟨by split_ifs <;> omega, by omega⟩, by rw [Seats.at', (cut hu _).1, (cut hu _).2, ← H.card, ← H.slot, q.1, q.2]⟩
    · have le := o.request_add C.admits ha hs; rw [q] at le
      have : (B.part Y a s + 1) * B.rows ≤ τ / B.rows * B.rows := Nat.mul_le_mul_right _ (by omega)
      exact ⟨B.part Y a s * B.rows + u, ⟨by rw [if_pos z]; omega, by rw [add_mul] at this; omega⟩, by rw [Seats.at', (cut hu _).1, (cut hu _).2, le, (o.seat_number hs).1, (o.seat_number hs).2]⟩
  · rintro ⟨j, ⟨j0, j1⟩, q⟩
    simp only [Seats.at', List.cons.injEq, and_true] at q
    have nb : B.number a s = f + j / B.rows := by rw [← q.1, ← q.2.1, o.number_seat]
    have dj := Nat.div_add_mod' j B.rows
    rcases (Nat.div_le_div_right (c := B.rows) j1).eq_or_lt with c | c
    · have := near.2 (show u ≤ τ % B.rows by rw [c] at dj; omega)
      exact ⟨⟨by simpa [Alive, r1, H.row] using r4, .inl ⟨⟨by rw [H.card, ← c, q.1], by rw [H.slot, ← c, q.2.1]⟩, this.1⟩⟩, fun y => this.2 y.2⟩
    · have : (j / B.rows + 1) * B.rows ≤ τ / B.rows * B.rows := Nat.mul_le_mul_right _ c
      have := Nat.mod_lt j p
      refine ⟨⟨by simpa [Alive, r1, H.row] using r4, .inr ⟨⟨by rw [Seats.request, nb, (hn j (by omega)).2], by omega⟩, by_contra fun z => by rw [if_neg z] at j0; rw [add_mul] at *; omega⟩⟩, fun y => ?_⟩
      rw [← y.1.1, ← y.1.2] at nb; omega
theorem pair_score {n} (hn : Owns B Y f n) (ht : τ < n) (H : Row B f τ e) {Q R} (hQ : Reads P L i (queries Z B i) Q) (hR : Reads P L i (keys Z B i) R) {g} (hg : g < Z.sources)
    (one : ∀ k < Z.sources, onAt L i (e B.card) (e Z.head) k = if k = g then 1 else 0) {j} (m : j ≤ τ) : fineOf P Q R (vals e (tok B.toBatch [Z.head])) ([B.cardOf (f + j / B.rows), B.slotOf (f + j / B.rows), j % B.rows] ++ [g]) = scoreOf Z w q' k' τ (e Z.head) j := by
  have o := C.ok.2.1; have st := o.seat_lt (hn j (m.trans_lt ht)).1; have ko := withKey_ok H.ok st.1 st.2 (Nat.mod_lt j o.rows_pos); have is := withKey_is (B := B) (e := e) (a := B.cardOf (f + j / B.rows)) (s := B.slotOf (f + j / B.rows)) (t := j % B.rows)
  have source (a : ℕ → ℚ) : Far.source Z w (e Z.head) a = a g := by
    rw [Far.source, sum_congr rfl fun k m => by rw [← ((copies_of C h.common H.ok).1 k (mem_range.1 m)).1, one k (mem_range.1 m)]]; simp [hg]
  have l := fine_score C h hQ hR ko hg (by simpa using one) (by rw [is.1, is.2.1, Seats.request, o.number_seat, (hn j (m.trans_lt ht)).2]; simpa using (row_of C hn ht H).2.1.symm) (q := q' τ (e Z.head)) (k := k' j g) (fun u mu v mv => by
    simpa using (h.values τ le_rfl _ (((show Row B f τ (withKey B e _ _ _) from ⟨ko, by simpa using H.card, by simpa using H.slot, by simpa using H.row⟩).update pair (i := u) (by simp; omega)).update side (i := v) (by simp; omega))).1) fun u mu v mv => by
    have K : Row B f j (atKey B (update (withKey B e (B.cardOf (f + j / B.rows)) (B.slotOf (f + j / B.rows)) (j % B.rows)) Z.source g)) :=
      ⟨atKey_ok (ko.update (Nat.le_sub_one_of_lt hg)), by simp [atKey, withKey], by simp [atKey, withKey], by simp [atKey, withKey, row, Nat.div_add_mod]⟩
    simpa using (h.values j m _ ((K.update pair (i := u) (by simp; omega)).update side (i := v) (by simp; omega))).2
  rw [is.2.2.2] at l; simpa [scoreOf, source] using l
variable (N : (needs P Z B i).Hold L) (T : (tabled P Z B i).Hold L)
include N T
/-- The implicit sums. -/
theorem implicit_val {n} (hn : Owns B Y f n) (ht : τ < n) (H : Row B f τ e) (alive : Alive P B Y e) {g} (hg : g < Z.sources) (one : ∀ k < Z.sources, onAt L i (e B.card) (e Z.head) k = if k = g then 1 else 0)
    {y : Dy} {v : ℕ → ℚ} (hy : ∀ j ≤ τ, ∀ k, y.val L (update (withKey B e (B.cardOf (f + j / B.rows)) (B.slotOf (f + j / B.rows)) (j % B.rows)) (listed 168) k) = v j) : let cell j := cellOf (referenceOf P ((rows Z B i).bits L e)) (scoreOf Z w q' k' τ (e Z.head) j)
    (implicit P Z B i "pairs/hi" 0 168 y).val L e = ∑ j ∈ seen B.rows w τ, decay (cell j) * v j ∧ (P.total = true → (implicit P Z B i "pairs/more" 168 8 1).val L e = ∑ j ∈ seen B.rows w τ, again (cell j)) := by
  intro cell
  have z := h.common
  obtain ⟨Q, hQ⟩ := reads C.known.toFixed (s := queries Z B i) (low_channel (by simp)) (.inl rfl) (N.of_all (.head _))
  obtain ⟨R, hR⟩ := reads C.known.toFixed (s := keys Z B i) (low_channel (by simp)) (.inr rfl) (N.of_all (.tail _ (.head _)))
  have o := C.ok.2.1
  have live : liveAt Z L i (e B.card) (e Z.head) = 1 := by simpa [liveAt] using sum_hot hg one 1
  have le {j} (m : j ∈ seen B.rows w τ) : j ≤ τ := (mem_Icc.1 m).2
  have inside (j) (m : j ∈ seen B.rows w τ) := (hn j ((le m).trans_lt ht)).1
  have at' (j) (m : j ∈ seen B.rows w τ) : ∃ x : ℕ, (decay x = decay (cell j) ∧ again x = again (cell j)) ∧ ∀ k < P.octaves,
      L ⟨.cell, i, "pairs/low"⟩ (vals (withKey B e (B.cardOf (f + j / B.rows)) (B.slotOf (f + j / B.rows)) (j % B.rows)) (pairIx Z B) ++ [k]) = if k = x / 256 then (curve.getD (x % 256) 0 : ℤ) else 0 := by
    have st := o.seat_lt (inside j m); have mj := Nat.mod_lt j o.rows_pos
    have l := low_val C.ok (withKey_ok H.ok st.1 st.2 mj) C.known N T C.admits hQ hR hg (by simpa using one) ((visible C z hn ht H alive live st.1 st.2 mj).2 ⟨j, m, rfl⟩)
    rwa [show (rows Z B i).bits L (withKey B e _ _ _) = (rows Z B i).bits L e by unfold Cell.bits; simp [rows], withKey_is.2.2.2, show vals (withKey B e _ _ _) (tok B.toBatch [Z.head]) = vals e (tok B.toBatch [Z.head]) by simp,
      pair_score C h hn ht H hQ hR hg one (le m)] at l
  have none {hi first n} (hn' : 0 < n ∧ first + n ≤ P.octaves) {y : Dy} (a) (ha : a < B.cards) (s) (hs : s < B.slots) (u) (hu : u < B.rows) (c : ∀ t ∈ seen B.rows w τ, B.at' f t ≠ [a, s, u]) :
      (Dy.sums [listed n] (readAt (octave P.octaves) (shift first (listed n)) (onPair Z B i "pairs/low" (each [octave P.octaves])) * long 0 hi (each [listed n]) 179 * y)).val L (withKey B e a s u) = 0 :=
    (val_sum ..).trans (sum_eq_zero fun k m => by
      rw [List.foldr_nil, val_mul, val_mul, val_whole, val_readAt (f := 0) (by simp) fun k m => by
        simpa [onPair, cell, Far.cell, pairIx, keyIx] using low_none C.ok (withKey_ok H.ok ha hs hu) C.known N T (fun G => let ⟨j, m, q⟩ := (visible C z hn ht H alive live ha hs hu).1 G; c j m q) k (by simp at m; omega)]; simp)
  have oc : 0 + 168 ≤ P.octaves := by unfold Setting.octaves; split_ifs <;> omega
  refine ⟨sum_keys C.ok _ _ inside (fun j m => ?_) (none ⟨by omega, oc⟩), fun t => sum_keys C.ok _ _ inside (fun j m => ?_) (none ⟨by omega, by simp [Setting.octaves, t]⟩)⟩ <;> obtain ⟨x, a, b⟩ := at' j m
  · rw [octaves_val ⟨by omega, oc⟩ (hy j (le m)) b fun k m => C.long.data _ (List.mem_append_right _ (.head _)) [k] (by simp; omega), ← a.1, ← (octaves_decay x).1]; rfl
  · rw [octaves_val ⟨by omega, by simp [Setting.octaves, t]⟩ (fun _ => Dy.val_one) b fun k m => C.long.data _ (List.mem_append_right _ (.tail _ (.head _))) [k] (by simp; omega), ← a.2, ← (octaves_decay x).2, mul_one]; rfl
/-- A head has no source, or these sums. -/
theorem row_sums {n} (hn : Owns B Y f n) (ht : τ < n) (H : Row B f τ e) (alive : Alive P B Y e) {sv : Dy} {v' : ℕ → ℕ → ℕ → ℚ} (hv : ∀ r ≤ τ, ∀ e, Row B f r e → sv.val L e = v' r (e Z.source) (2 * e pair + e side))
    (sm : (exactly ((seenAt Z i (tok B.toBatch []) - sum Z.source (picked Z B i * sv)) :: (sums P Z B i).tail)).Hold L) : (mix Z B i).val L e = 0 ∧ (∀ a, source Z w (e Z.head) a = 0) ∨
    ∃ r, let s := scoreOf Z w q' k' τ (e Z.head); (idle P Z B i).val L e = 0 ∧ (total Z B i).val L e = mass (seen B.rows w τ) s r ∧ (mix Z B i).val L e = ∑ j ∈ seen B.rows w τ, decay (cellOf r (s j)) * source Z w (e Z.head) (v' j · (2 * e pair + e side)) ∧
      (P.total = true → (revived Z B i).val L e = ∑ j ∈ seen B.rows w τ, again (cellOf r (s j))) := by
  have im := fun g hg one y v hy => implicit_val C h N T hn ht H alive (g := g) hg one (y := y) (v := v) hy
  have src := fun e he => (copies_of C h.common (e := e) he).1
  have bits := on_bits C.ok H.ok h.bounding; have s0 := C.ok.1.2.2.2.2.1
  have sm {e} (he : Ok e) := zeros (sm e he); simp only [sums, List.cons_append, List.tail_cons, List.forall_mem_cons, val_sub, sub_eq_zero] at sm
  have seen' (j) (m : j ≤ τ) (k) : (seenAt Z i (keyIx B)).val L (update (withKey B e (B.cardOf (f + j / B.rows)) (B.slotOf (f + j / B.rows)) (j % B.rows)) (listed 168) k) = source Z w (e Z.head) (v' j · (2 * e pair + e side)) := by
    have st := C.ok.2.1.seat_lt (hn j (m.trans_lt ht)).1
    have ko := atKey_ok (B := B) (withKey_ok H.ok st.1 st.2 (Nat.mod_lt j C.ok.2.1.rows_pos))
    have K : Row B f j _ := ⟨ko, by simp [atKey, withKey], by simp [atKey, withKey], by simp [atKey, withKey, row, Nat.div_add_mod]⟩
    refine Eq.trans (by simp [seenAt, channel, keyIx, -vals_tok]) ((sm ko).1.trans (total_here K _ (Nat.sub_add_cancel s0) fun g m' G => ?_))
    have := (src _ ko g m').1
    rw [val_mul, hv j m _ G, val_whole, val_picked]; simp at this; simp [this]
  refine bits.2.2.imp (fun l => ?_) fun l => ?_
  · have none (g) (m : g ∈ range Z.sources) : w "heard" [e Z.head, g] = 0 := by rw [← (src _ H.ok g (mem_range.1 m)).1, (sum_eq_zero_iff_of_nonneg fun k m => (bits.1.le (mem_range.1 m)).1).1 l _ m, Int.cast_zero]
    refine ⟨?_, fun a => sum_eq_zero fun g m => by rw [none g m, zero_mul]⟩
    rw [(sm H.ok).2.2.1, implicit, sum_keys C.ok _ _ (S := ∅) (f := f) (g := 0) nofun nofun fun a ha s hs u hu _ => (val_sum ..).trans (sum_eq_zero fun k _ => by
      have ko := atKey_ok (B := B) (withKey_ok H.ok ha hs hu)
      rw [List.foldr_nil, val_mul]; refine mul_eq_zero_of_right _ (Eq.trans (by simp [seenAt, channel, keyIx, -vals_tok]) ((sm ko).1.trans ((val_sum ..).trans (sum_eq_zero fun g m => ?_))))
      rw [Frame.source_top, Nat.sub_add_cancel s0] at m
      have := (src _ ko g (mem_range.1 m)).1
      rw [val_mul, val_whole, val_picked]; simp [none g m] at this; simp [this]), sum_empty]
  obtain ⟨g, hg, one⟩ := bits.1.one_hot l
  obtain ⟨s1, s3⟩ := im g hg one 1 1 fun _ _ _ => Dy.val_one
  refine ⟨_, ?_, (sm H.ok).2.1.trans (s1.trans (sum_congr rfl fun _ _ => mul_one _)), (sm H.ok).2.2.1.trans (im g hg one _ _ seen').1, fun t => (sub_eq_zero.1 ((val_sub ..).symm.trans ((sm H.ok).2.2.2 _ (mem_if t (.head _))))).trans (s3 t)⟩
  have : (Dy.sum Z.source (picks Z i)).val L e = 1 := by
    rw [val_sum, Frame.source_top, Nat.sub_add_cancel s0, sum_congr rfl fun k m => (src _ H.ok k (mem_range.1 m)).2.trans (src _ H.ok k (mem_range.1 m)).1.symm]; exact_mod_cast l
  unfold Far.idle ifLiving; split_ifs with p <;> simp [this]; simp [val_living C.known H.ok p, truth, alive]
end
variable (h : Early P Z B i x L) (N : (needs P Z B i).Hold L) (T : (tabled P Z B i).Hold L) (h' : ∀ R ∈ lateRules P Z B i x, R.Hold L)
include h N T h'
theorem mixed_forced {n} (hn : Owns B Y f n) (ht : τ < n) (hx : ∀ r ≤ τ, ∀ e, Row B f r e → x.val L e = X r (e Z.d)) (H : Row B f τ e) (alive : Alive P B Y e) : (mixes Z B i).value.val L e = mixed Z B.rows w X τ (e Z.head) (2 * e pair + e side) := by
  simp only [lateRules, List.forall_mem_cons] at h'
  obtain ⟨-, qw, sm, z, mx, -⟩ := h'
  rw [stored (mx e H.ok) (by simp [entries, mixes, site]), val_mul, val_mul, mixed]
  obtain ⟨a, zero⟩ | ⟨ref, idle, s1, s2, s3⟩ := row_sums C (h.valued C hn ht hx) N T hn ht H alive (fun r m e H => (projected C h hn (m.trans_lt ht) (hx r m) H).2.2) sm; · simp [a, zero]
  rw [show scoreOf Z w (query Z B.rows w X) (key Z B.rows w X) τ (e Z.head) = score Z B.rows w X τ (e Z.head) from rfl] at s1 s2 s3
  rw [s2]
  have r := Words.range qw H.ok (by unfold queryWords; split_ifs <;> simp) (by unfold queryWords; split_ifs <;> simp) C.long (by unfold queryWords longData; split_ifs with t <;> simp [Bf16.longData, Words.data, queryWords, t])
  have y := zeros (z e H.ok)
  simp only [means, List.cons_append, List.nil_append, List.forall_mem_cons, val_sub, val_add, val_mul, idle, s1] at y
  obtain ⟨y1, y2, y3, y4⟩ := y
  have own : τ ∈ seen B.rows w τ := mem_Icc.2 ⟨by split_ifs; exacts [τ.zero_le, Nat.div_mul_le_self ..], le_rfl⟩
  have key : ∃ F U V A : ℤ, ((queryWords P Z B i).field "factor").val L e = F ∧ ((queryWords P Z B i).field "under").val L e = U ∧ ((queryWords P Z B i).field "over").val L e = V ∧ ((queryWords P Z B i).field "above").val L e = A ∧ 0 ≤ U ∧ 0 ≤ V ∧ 0 ≤ A ∧
      (F < 2 ^ 32 ∨ 1 < mass (seen B.rows w τ) (score Z B.rows w X τ (e Z.head)) (ref - 1)) := by
    cases t : P.total <;> simp only [queryWords, t, if_true, Bool.false_eq_true, if_false] at r y4 ⊢ <;> reals [] at r ⊢
    · exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, r.2.2.1.1, r.2.2.2.1.1, r.2.1.1, .inl r.1.2⟩
    refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, r.2.2.1.1, r.2.2.2.1.1, r.2.1.1, .inr ?_⟩
    have y := y4 _ (.head _); have m := Int.cast_nonneg (R := ℚ) r.2.2.2.2.1.1
    rw [val_sub, val_sub, val_mul, val_sub, val_add, val_mul, val_add, idle, s1, s3 t] at y
    reals [] at y
    rw [mass_pred]; linarith
  obtain ⟨F, U, V, A, k1, k2, k3, k4, u, v, a, b⟩ := key
  simp only [k1, k2, k3, k4, Dy.val_two, Dy.val_one, zpow_ofNat, zpow_neg] at y1 y2 y3 ⊢
  have u := Int.cast_nonneg (R := ℚ) u; have v := Int.cast_nonneg (R := ℚ) v; have a := Int.cast_nonneg (R := ℚ) a
  have F0 : (0 : ℚ) < F := by linarith
  have T' := mul_left_cancel₀ F0.ne' (show F * (mass _ _ ref * 2 ^ 179) = F * (U + V + 1) by linarith)
  have T0 : 0 < mass (seen B.rows w τ) (score Z B.rows w X τ (e Z.head)) ref := by linarith
  have lo : F * mass (seen B.rows w τ) (score Z B.rows w X τ (e Z.head)) ref ≤ 2 ^ 24 := by linarith
  have hi : 2 ^ 24 < (F + 1) * mass (seen B.rows w τ) (score Z B.rows w X τ (e Z.head)) ref := by linarith
  have is : reference Z B.rows w X τ (e Z.head) = ref := least_eq own (by nlinarith) (b.elim (fun b => by
    have : (F + 1 : ℚ) ≤ 2 ^ 32 := by exact_mod_cast b
    have := sum_nonneg (s := seen B.rows w τ) fun j _ => again_nonneg (cellOf ref (score Z B.rows w X τ (e Z.head) j))
    rw [mass_pred]; nlinarith) id)
  simp only [mean, weight, is]
  rw [show ⌊(2 : ℚ) ^ 24 / ∑ j ∈ seen B.rows w τ, _⌋ = F from Int.floor_eq_iff.2 ⟨(le_div_iff₀ T0).2 lo, (div_lt_iff₀ T0).2 hi⟩]; rfl
theorem middle_forced {n} (hn : B.Holds Y f n) (ht : τ < n) (hx : ∀ r ≤ τ, ∀ e, Row B f r e → x.val L e = X r (e Z.d)) (e) (H : Row B f τ e) : (middles Z B.toBatch i).value.val L e = middle Z B.rows w X τ (e Z.d) := by
  have md := h' _ (List.mem_of_getElem? (i := 5) rfl); have own : Owns B Y f n := fun t m => ⟨(hn t m).1, (hn t m).2.1⟩
  rw [stored ((md e H.ok).of_all (.head _)) (List.mem_of_getElem? (i := 4) rfl), val_add, hx τ le_rfl e H, middle]
  exact congrArg (nearest <| _ + ·) (total_here H _ (Nat.sub_add_cancel C.ok.1.2.2.1) fun g _ H => (total_here H pair rfl fun p _ H => total_here H side rfl fun j _ H => by
    rw [List.foldr_nil, val_mul, mixed_forced C h N T h' own ht hx H fun _ => by rw [(row_of C own ht H).1, H.row]; exact (Nat.div_mul_le_self ..).trans_lt (hn τ ht).2.2, C.basis.weights ("o", _) (by simp [Bf16.shapes, each]) _ H.ok]; simp [channel]).trans (sum_range_mul _ 64 2).symm)
end KL.Far
