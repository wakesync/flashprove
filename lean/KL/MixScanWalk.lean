-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixScanWalk.lean: the words of a token and head are forced. Cf. VCV-io and ArkLib (Copyright (c) 2026 Quang Dao; Copyright (c) 2024-2026 ArkLib Contributors; Apache-2.0) for a part. -/
import KL.MixScanSums
set_option exponentiation.threshold 900
namespace KL.Bf16.Mix.Scan
open Finset Function Spec Nemotron Dy
open Ints (Here)
variable {K : Scan} {Z : Frame} {B : Batch} {S : Starts} {W L : World} {e : Env} {i a s t o τ r : ℕ} {w : Layer} {x : Dy} {X : ℕ → ℕ → ℚ}
attribute [-simp] Ends.Model.bits_eq

theorem laid_at {t m l} (h : (laid t l).At L e) (k : ∀ x ∈ l, x.small m) (le : m ≤ t.cut + t.width := by simp only [steps, state, floors]; omega) : Bits (t.bits L e) (t.cut + t.width) ∧ Bits (t.bits L e) m ∧ ∀ x ∈ l, x.val (t.bits L e) = 0 :=
  have b : Bits (t.bits L e) (t.cut + t.width) := fun j g => by unfold Spliced.bits; split; exacts [h.plain.bits _ (.head _) _ (by dsimp only; omega), h.plain.bits _ (.tail _ (.head _)) _ (by dsimp only; omega)]
  have c : Bits (t.bits L e) m := fun j g => b j (by omega)
  ⟨b, c, fun x m => Never.zero c (k x m) (never_val x t ▸ h.plain.zero _ (List.mem_map_of_mem m))⟩
theorem laid_of {t : Spliced} {l} (b : AllBits (Cell.bits ⟨t.a, t.ixs⟩ L e)) (b' : AllBits (Cell.bits ⟨t.b, t.ixs⟩ L e)) (h : ∀ x ∈ l, x.val (t.bits L e) = 0) : (laid t l).At L e :=
  ⟨⟨List.forall_mem_map.2 fun x m => by rw [never_val, h x m]; exact dvd_zero _, List.forall_mem_cons.2 ⟨b _, List.forall_mem_singleton.2 (b' _)⟩, nofun⟩, nofun, nofun, nofun⟩
theorem age_bits (hB : B.broad) : (6 ≤ ageBits B ∧ ageBits B ≤ 14) ∧ (32 * B.spans : ℤ) < 2 ^ ageBits B ∧ max B.spans 32 ≤ 256 :=
  have := hB.2.2.2.2; have := hB.2.2.2.1; ⟨⟨Nat.lt_size.2 (by omega), Nat.size_le.2 (by omega)⟩, by exact_mod_cast Nat.lt_size_self _, by omega⟩
/-- The worlds, and the rows of a request up to τ. -/
structure Rows [Reach] (K : Scan) (Z : Frame) (B : Batch) (S : Starts) (W L : World) (i : ℕ) (w : Layer) (x : Dy) (a s o τ : ℕ) (X : ℕ → ℕ → ℚ) : Prop extends (K.part Z).Ground Z B "norm1" "numbers1" S W L i w x where
  (sized : K.ok) (start : B.start S a s (o + τ) = o)
  rows : ∀ r ≤ τ, ∀ e, Here B a s (o + r) e → x.val L e = X r (e Z.d)
abbrev decays (Z : Frame) (w : Layer) (X : ℕ → ℕ → ℚ) (g h t : ℕ) : ℤ := fading (log Z w X g h t + ⌊rate w g h⌋)
theorem flat_lt {a b m n : ℕ} (h : a < m ∧ b < n) : n * a + b < m * n := by nlinarith
theorem seat_val (ok : K.ok) (H : Here B a s t e) {y : Dy} {F : ℕ → ℕ → ℕ → ℚ} (h : ∀ e, Here B a s t e → y.val L e = F (e which) (e K.group) (e K.member)) :
    (Dy.sums (which :: K.heads') (Ex.tie (radix (which :: K.heads')) (var K.seat) * y)).val L e = let n := e K.seat; if n < 2 * K.heads then F (n / K.heads) (n % K.heads / K.members) (n % K.heads % K.members) else 0 := by
  obtain ⟨g0, m0, hm, -⟩ := of_decide_eq_true ok
  have := sum_ite_eq' (range (2 * K.heads)) (e K.seat) fun n => F (n / K.heads) (n % K.heads / K.members) (n % K.heads % K.members)
  simp only [mem_range] at this ⊢; rw [← this, sum_range_mul]
  refine total_here H which rfl fun k _ H => ?_
  conv_rhs => rw [← hm, sum_range_mul, hm]
  refine total_here H _ (Nat.sub_add_cancel g0) fun g l H => total_here H _ (Nat.sub_add_cancel m0) fun m l' H => ?_
  have : K.members * g + m < K.heads := hm ▸ flat_lt ⟨l, l'⟩
  rw [List.foldr_nil, val_mul, h _ H, Nat.mul_add_mod, Nat.mul_add_div (by omega), Nat.mod_eq_of_lt this, Nat.div_eq_of_lt this, Nat.mul_add_mod, Nat.mul_add_div m0, Nat.mod_eq_of_lt l', Nat.div_eq_of_lt l']
  simp [heads', Nat.sub_add_cancel g0, Nat.sub_add_cancel m0, hm]
namespace Rows
variable [Reach] (C : Rows K Z B S W L i w x a s o τ X) (hr : r ≤ τ) (H : Here B a s (o + r) e)
include C
theorem pub : Public K B S W L := ⟨C.toTiled, C.own⟩
theorem given (key ax) (he : Ok e) (m : (key, ax) ∈ K.shapes Z := by simp [shapes, matrices]) : (weights i key ax).val L e = w key (vals e ax) := C.mine _ m e he
include hr
theorem begun : B.start S a s (o + r) = o := (start_between (t := o + τ) (by rw [C.start]; omega) (by omega)).trans C.start
include H
theorem prod (key ax) (m : (key, ax ++ each [Z.d]) ∈ K.shapes Z := by simp [shapes, matrices]) (free : ∀ k, vals (update e Z.d k) ax = vals e ax := by simp [heads', channels, sides]) :
    (times Z i (first Z B i x) key ax).val L e = product Z w X key (vals e ax) r :=
  total_here H Z.d (Nat.sub_add_cancel C.sizes.1) fun k _ H => by
    rw [val_mul, first, normed_forced C.long C.sizes.1 C.normed (C.rows r hr) (C.weights ("numbers1", _) (by simp [Bf16.shapes, each])) (C.weights ("gain1", _) (by simp [Bf16.shapes, each])) _ H, C.given _ _ H.ok m]; simp [free, input]
theorem margin_at {p q} (P : Lin.State ((K.steps B i).bits L e) 0 30 p ∧ Lin.State ((K.steps B i).bits L e) 30 12 q) (k : suits p q) :
    (K.marginAt Z B i x).val L e = margin (argument Z w X (e K.group) (e K.member) r) p q (spell ((K.steps B i).bits L e) 42 22) (e which) := by
  have top : (K.steps B i).bits L e 29 = if 30 = p then 1 else 0 := P.1.2 29 (by omega)
  have v : (soft.of bases).val ((K.steps B i).bits L e) = bases.getD p 0 := P.1.pick _
  have z : p = 0 → q = 3 := by rintro rfl; simpa [suits, widths, eq_comm] using k
  have : e which ≤ 1 := H.ok which
  rw [marginAt, argumentEx]; reals [C.prod hr H "scan_step" (each K.heads'), C.given "scan_bias" (each K.heads') H.ok]
  reals [ ex_val, Lin.val_add, Lin.val_sub, Lin.val_mul, Lin.val_number, Lin.val_plane, v, top, P.2.pick, State.among P.1, Ex.val_sub, val_is, margin, argument, heads', vals_each, decide_eq_true_eq]
  split_ifs with c d f <;> first | omega | (try rw [z ‹_›]); push_cast; ring
theorem rate_val : (sum piece (weights i "scan_rate" (each (K.heads' ++ [piece]))) * two 20).val L e = rate w (e K.group) (e K.member) := by
  rw [val_mul, total_here H piece rfl (f := (w "scan_rate" [e K.group, e K.member, ·])) fun k _ H => by rw [C.given _ _ H.ok]; simp [heads']]; simp [rate]
omit C hr H
/-- What other rules read of the words. -/
structure Told (K : Scan) (Z : Frame) (B : Batch) (L : World) (i : ℕ) (w : Layer) (a s o : ℕ) (X : ℕ → ℕ → ℚ) (r : ℕ) (e : Env) : Prop where
  key : let b := (K.steps B i).bits L e; let A := height Z w X (e K.group) (e K.member) r
    (-40 * 2 ^ 20 ≤ A ∧ A < 23 * 2 ^ 20) ∧ up.out.val b = rising.at A ∧ down.out.val b = falling.at A ∧ (Lin.pick 183 62 (2 ^ ·)).val b = 2 ^ (A / 2 ^ 20 + 40).toNat
  asked : spell ((K.state B i).bits L e) 237 20 = asked Z w X (e K.group) (e K.member) r
  jumped : Lin.State ((K.state B i).bits L e) 257 4 (jump (decays Z w X (e K.group) (e K.member)) r)
  marked : Marked B (marksAt L i a s (o + r) (e K.group) (e K.member)) (edgeAt (decays Z w X (e K.group) (e K.member)) o r)
variable (R : ∀ R ∈ K.worded Z B i x, R.Hold L)
include C R hr H
theorem logged_val : let l := log Z w X (e K.group) (e K.member) r; logged.val ((K.steps B i).bits L e) = l ∧ -40 * 2 ^ 20 ≤ l ∧ l ≤ 15 * 2 ^ 20 := by
  simp only [worded, List.forall_mem_cons] at R
  obtain ⟨st, -, -, -, mg, z, -⟩ := R
  obtain ⟨g0, m0, hm, -⟩ := of_decide_eq_true C.sized
  have rd {e} (he : Ok e) := let p := laid_at (st e he) curves_ok.2.1; steps_read p.2.1 p.2.2
  choose! p q P k using fun g h (l : g < K.groups ∧ h < K.members) => rd ((H.ok.update (v := K.group) (Nat.le_sub_one_of_lt l.1)).update (v := K.member) (Nat.le_sub_one_of_lt l.2))
  have same {e'} (G : Here B a s (o + r) e') : (K.steps B i).bits L (update (update e K.group (e' K.group)) K.member (e' K.member)) = (K.steps B i).bits L e' := Spliced.congr (by simp [steps, heads', G.card, G.slot, G.row, H.card, H.slot, H.row])
  have lt {e} (he : Ok e) : e K.group < K.groups ∧ e K.member < K.members := ⟨Nat.lt_of_le_sub_one g0 (he _), Nat.lt_of_le_sub_one m0 (he _)⟩
  have ok : (K.margins B i).entry.ok := show scanMargin.ok by decide +kernel
  have sg (n) (l : n ≤ K.seat.top) := (Site.loose ok le_rfl (mg _ (H.ok.update l))).1.sign rfl ok
  have l : K.members * e K.group + e K.member < K.heads := hm ▸ flat_lt (lt H.ok)
  have v (c) (hc : c < 2) := sg (K.heads * c + (K.members * e K.group + e K.member)) (by simp; interval_cases c <;> omega)
  have u := zeros (z e H.ok) _ (.head _)
  obtain ⟨-, -, -, -, -, -, -, d⟩ := data_val C.pub
  rw [val_sum, sum_eq_zero_iff_of_nonneg fun n m => by
    have m := Nat.le_of_lt_succ (mem_range.1 m); rw [val_whole, Ex.val_mul, Site.val_form, show Lin.val _ scanMargin.zero = _ from (sg n m).2]; simp [known, d n m]; positivity] at u
  replace u := u (K.heads * 1 + (K.members * e K.group + e K.member)) (by simp; omega)
  rw [val_whole, Ex.val_mul, Site.val_form, show Lin.val _ scanMargin.zero = _ from (v 1 one_lt_two).2] at u
  have y (c) (hc : c < 2) := seat_val C.sized (H.update K.seat (i := K.heads * c + (K.members * e K.group + e K.member)) (by simp; interval_cases c <;> omega))
    (F := fun c g h => margin (argument Z w X g h r) (p g h) (q g h) (spell ((K.steps B i).bits L (update (update e K.group g) K.member h)) 42 22) c) fun e' G => by
      rw [same G]; exact C.margin_at hr G (same G ▸ P _ _ (lt G.ok)) (k _ _ (lt G.ok)).1.2.2.1
  simp only [update_self, Nat.mul_add_mod, Nat.mul_add_div (Nat.zero_lt_of_lt l), Nat.mod_eq_of_lt l, Nat.div_eq_of_lt l, Nat.mul_add_div m0, Nat.mod_eq_of_lt (lt H.ok).2, Nat.div_eq_of_lt (lt H.ok).2, add_zero, update_eq_self, ← marginSum.eq_1] at y
  have v0 := (v 0 two_pos).1; have v1 := (v 1 one_lt_two).1
  rw [y 0 two_pos, if_pos (by omega)] at v0; rw [y 1 one_lt_two, if_pos (c := _ < _) (by omega)] at v1 u
  replace k := k _ _ (lt H.ok); rw [same H] at k
  have lies : Lies _ _ _ _ := ⟨k.1, v0, sub_pos.1 (v1.lt_of_ne' fun c => by
    simp [known, c, d _ (show K.heads + (K.members * e K.group + e K.member) ≤ K.seat.top by simp; omega), Nat.add_div_left _ (Nat.zero_lt_of_lt l), l] at u)⟩
  exact ⟨k.2.1.trans lies.softly.1.symm, lies.softly.2⟩
omit hr in
theorem marked : ∃ M, Marked B (marksAt L i a s (o + r) (e K.group) (e K.member)) M := by
  simp only [worded, List.forall_mem_cons] at R
  obtain ⟨-, -, mk, wk, -⟩ := R
  have n := (age_bits C.ok.broad).2.2
  have b (k) (hk : k < 3) (p) (hp : p < 2) : Bits (marksAt L i a s (o + r) (e K.group) (e K.member) p k) (max B.spans 32) := fun m l => by
    have G := (H.update edge (Nat.le_of_lt_succ hk)).update (mark B) (i := m) (by simp; omega)
    have := (mk _ G.ok).plain.bits _ (.head _) p hp; rw [← Cell.val_plane, marks_at G] at this; simpa using this
  have one (k) (hk : k < 3) (p) (hp : p < 2) := (b k hk p hp).one_hot (by
    have G := H.update edge (Nat.le_of_lt_succ hk); have z := (wk _ G.ok).plain.zero _ (.head _)
    have s0 := (b k hk 0 two_pos).sum; have s1 := (b k hk 1 one_lt_two).sum
    rw [Ex.val_sub, (mark_sums C.pub G).1] at z; simp only [update_self, update_other (u := K.group) (v := edge) (by simp), update_other (u := K.member) (v := edge) (by simp), Ex.val_num] at z
    have h : (max B.spans 32 : ℤ) = (max B.spans 32 : ℕ) := by simp
    have : 32 ≤ max B.spans 32 := le_max_right ..
    rw [h] at z; generalize max B.spans 32 = m at *
    have := zero_of_le z (by nlinarith) (by nlinarith)
    have : ∑ j ∈ range m, marksAt L i a s (o + r) (e K.group) (e K.member) 1 k j = 1 := by nlinarith
    interval_cases p; exacts [by nlinarith, this])
  choose! c l h using one
  have low (k) (hk : k < 3) : c k 1 < 32 := by
    by_cases g : 32 < B.spans; swap; · have := l k hk 1 one_lt_two; omega
    have z := (wk _ H.ok).plain.zero _ (List.mem_append_right _ (by rw [if_pos g]; exact .head _))
    rw [(mark_sums C.pub H).2, sum_congr rfl fun k m => sum_hot (l k (mem_range.1 m) 1 one_lt_two) (h k (mem_range.1 m) 1 one_lt_two) _] at z
    simp only [sum_range_succ, range_zero, sum_empty] at z
    have := zero_of_le z (by omega) (by omega); interval_cases k <;> omega
  exact ⟨fun k => 32 * c k 0 + c k 1, fun k hk => have := low k hk; ⟨by have := l k hk 0 two_pos; dsimp only; omega, fun m u => by
    rw [h k hk 0 two_pos m u, h k hk 1 one_lt_two m u, Nat.mul_add_mod, Nat.mul_add_div (by omega), Nat.mod_eq_of_lt this, Nat.div_eq_of_lt this]; exact ⟨rfl, rfl⟩⟩⟩
omit hr H in
theorem walks : ∀ r ≤ τ, ∀ e, Here B a s (o + r) e → let d := decays Z w X (e K.group) (e K.member); let n := ageBits B
    (fine.val ((K.state B i).bits L e) = (walk d r).1 ∧ (K.ages B i).val L e = age d r 0 + (4 ^ n * age d r 1 + 4 ^ (n * 2) * age d r 2)) ∧ Told K Z B L i w a s o X r e := by
  intro r; induction r using Nat.strong_induction_on with | _ r ih =>
  intro hr e H d n
  obtain ⟨M, mk⟩ := C.marked H R; have lg := C.logged_val hr H R; have sp := H.span C.ok
  simp only [worded, List.forall_mem_cons] at R
  obtain ⟨st, sd, -, wk, -, z, -⟩ := R
  obtain ⟨-, -, -, -, -, key⟩ := let p := laid_at (st e H.ok) curves_ok.2.1; steps_read p.2.1 p.2.2
  obtain ⟨b, b', y⟩ := laid_at (sd e H.ok) curves_ok.2.2
  obtain ⟨dc, fn, as, J, hJ⟩ := state_read b' y
  replace z := zeros (z e H.ok) _ (.tail _ (.head _))
  rw [val_sub, val_add, C.rate_val hr H, val_whole, val_whole, ex_val, ex_val, lg.1] at z
  rw [show summed.val _ = log Z w X (e K.group) (e K.member) r + ⌊rate w (e K.group) (e K.member)⌋ by rw [← Int.floor_intCast_add, sub_eq_zero.1 z, Int.floor_intCast]] at dc
  have pv : (previous B (fine.on (K.state B i))).val L e = (if r = 0 then 0 else (walk d (r - 1)).1) ∧ (previous B (K.ages B i)).val L e = prior d r 0 + (4 ^ n * prior d r 1 + 4 ^ (n * 2) * prior d r 2) := by
    simp only [previous_val C.pub H, C.begun hr, prior, add_eq_left, ex_val]; split_ifs with c; · simp
    have := (ih (r - 1) (by omega) (by omega) _ (here_far H (by omega)).1).1
    rwa [far_other (by simp), far_other (by simp), ← Nat.add_sub_assoc (by omega)] at this
  replace wk := (List.forall_mem_append.1 (wk e H.ok).plain.zero).1
  have ag := ages_val C.pub H mk
  simp only [List.forall_mem_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_one, ex_val, never_val, pv, ag, digits_val, moved_val hJ, old, State.among hJ, (opening_val C.pub H).1, C.begun hr, add_eq_left, dc, lg.1,
    Lin.val_add, Lin.val_mul, State.state hJ, decide_eq_true_eq] at wk ag ⊢
  obtain ⟨-, w1, w2, w3, w4, -⟩ := wk
  have hd (t) : 0 ≤ d t ∧ d t ≤ 2 ^ 53 := fading_le _
  have := hd r; have := jump_is hd r; have := walk_lt d r; have := walk_lt d (r - 1); have := hJ.1
  obtain ⟨f, rfl⟩ : fine.val ((K.state B i).bits L e) = (walk d r).1 ∧ J = jump d r := by
    change prime ∣ _ - _ - _ * d r - _ at w3; split_ifs at * <;> have := zero_of_le w3 (by omega) (by omega) <;> omega
  have dp : deep.val ((K.state B i).bits L e) = depth Z w X (e K.group) (e K.member) r := by rw [← fn.2.2, f]; rfl
  obtain ⟨n0, n1, n2⟩ := age_bits C.ok.broad
  have bf (k) (l : k < 3) : 0 ≤ (before n k).val ((K.state B i).bits L e) ∧ (before n k).val ((K.state B i).bits L e) < 2 ^ n := Lin.val_number .. ▸ b.spell _ _ (by simp only [state]; nlinarith)
  have pr (k) : prior d r k ≤ r := by have := age_le d (r - 1) k; unfold prior; split <;> omega
  let v (k) := (before n k).val ((K.state B i).bits L e) - prior d r k
  have p := apart (x := v 0) (y := v 1) (z := v 2) n0 (w2.trans (dvd_of_eq (by ring))) (by
    have := bf 0; have := bf 1; have := bf 2; have := pr 0; have := pr 1; have := pr 2; simp only [List.forall_mem_cons, abs_le, n, v] at *; exact ⟨by omega, by omega, by omega, nofun⟩)
  have ae (k) (l : k < 3) : (if jump d r ≤ k then (before (ageBits B) (k - jump d r)).val ((K.state B i).bits L e) + 1 else 0) = age d r k := by
    rw [age_eq d r l]; split; swap; · rfl
    have : k - jump d r < 3 := by omega
    generalize k - jump d r = j at *; simp only [v, n] at p; interval_cases j <;> omega
  rw [ae 0 (by omega), ae 1 (by omega), ae 2 (by omega)] at w1
  let u (k) : ℤ := (o + r : ℕ) * (if jump d r ≤ k then 1 else 0) - M k - age d r k
  have q := apart (x := u 0) (y := u 1) (z := u 2) n0 (w1.trans (dvd_of_eq (by ring))) (by
    have l (k) (l : k < 3) : |u k| ≤ 3 * 2 ^ ageBits B + 1024 := by have := (mk k l).1; have := age_le d r k; simp only [u, abs_le]; split <;> omega
    simp [l])
  refine ⟨⟨f, by linear_combination q.1 + 4 ^ ageBits B * q.2.1 + 4 ^ (ageBits B * 2) * q.2.2⟩, ?_, by rwa [dp] at as, hJ, fun k l => ?_⟩
  · rwa [show raised.val _ = height Z w X (e K.group) (e K.member) r by have := zero_of_le w4 (by omega) (by omega); rw [height, ← dp]; omega] at key
  have : u k = 0 := by interval_cases k; exacts [q.1, q.2.1, q.2.2]
  rw [show edgeAt _ o r k = M k by simp only [u, edgeAt, d] at this ⊢; split_ifs at this ⊢ <;> omega]; exact mk k l
end Rows
end KL.Bf16.Mix.Scan
