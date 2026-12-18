-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixScanForced.lean: the scan's entries and update are forced. -/
import KL.MixScanWalk
set_option exponentiation.threshold 900
namespace KL.Bf16.Mix.Scan
open Finset Function Spec Nemotron Dy
open Ints (Here)
open Nemotron.Axis (keyspan)
open KL.Mamba (look)
variable {K : Scan} {Z : Frame} {B : Batch} {S : Starts} {W L : World} {e : Env} {i a s t o τ r f : ℕ} {w : Layer} {x : Dy} {X : ℕ → ℕ → ℚ}
attribute [-simp] Ends.Model.bits_eq

theorem low_iff {v : ℚ} : (Low v ↔ Within v 14) ∧ (Low (v / unit f) ↔ Within (v / unit (f + 1)) 13) := by
  have : v / unit f = 2 * (v / unit (f + 1)) := by simp only [unit]; field_simp; ring
  simp only [Low, Within, this, zpow_ofNat]; exact ⟨trivial, by constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith⟩
theorem low_mono {v : ℚ} {g} (l : f ≤ g) (h : Low (v / unit f)) : Low (v / unit g) := by
  induction g, l using Nat.le_induction with
  | base => exact h
  | succ g _ ih => exact (low_iff (f := 0)).1.2 ((low_iff.2.1 ih).mono (by omega))
theorem floor_iff {v : ℕ → ℚ} (hf : f ≤ 252) : (List.range 253).findIdx (fun f => ∀ k < 128, Low (v k / unit f)) = f ↔ (∀ k < 128, Within (v k / unit f) 14) ∧ (f = 0 ∨ ∃ k < 128, ¬Within (v k / unit f) 13) := by
  rw [List.findIdx_eq (by simpa using Nat.lt_succ_of_le hf)]
  simp only [List.getElem_range, decide_eq_true_eq, decide_eq_false_iff_not, ← (low_iff (f := 0)).1]
  refine and_congr_right' ?_
  cases f; · simp
  simp only [Nat.succ_ne_zero, false_or, ← low_iff.2]
  exact ⟨fun h => by simpa using h _ (Nat.lt_succ_self _), fun ⟨k, m, h⟩ j l y => h (low_mono (by omega) (y k m))⟩
theorem floors_at (H : Here B a s t e) (u) : (K.floors B i u).bits L e = fun k => if k < 252 then L ⟨.cell, i, "scan_floors"⟩ [k, a, s, t, u.val e, e K.group] else L ⟨.cell, i, "scan_counts"⟩ [k - 252, a, s, t, u.val e, e K.group] := funext fun _ => by simp [floors, Spliced.bits, H.card, H.slot, H.row]
theorem lane_lt (he : Ok e) : (64 * e K.member + e lane64) / 64 = e K.member := by have : e lane64 ≤ 63 := he _; omega
theorem sum_channels (ok : K.ok) (H : Here B a s t e) {y : Dy} {F : ℕ → ℚ} (h : ∀ e', Here B a s t e' → (∀ v : Var, v.name < 111 → e' v = e v) → y.val L e' = F (64 * e' K.member + e' lane64)) :
    (Dy.sums [K.member, lane64] y).val L e = ∑ c ∈ range K.frame.width, F c :=
  (total_here H _ (Nat.sub_add_cancel (of_decide_eq_true ok).2.1) fun _ _ H => total_here H lane64 rfl fun _ _ H => (h _ H fun v l => by simp [show v.name ≠ 111 ∧ v.name ≠ 112 by omega]).trans (by simp)).trans (sum_range_mul ..).symm
namespace Rows
variable [Reach] (C : Rows K Z B S W L i w x a s o τ X) (hr : r ≤ τ) (H : Here B a s (o + r) e)
include C H
theorem norm_sums {Y : ℕ → ℚ} (hx : ∀ e', Here B a s (o + r) e' → e' K.group = e K.group → (K.outs B i).value.val L e' = Y (64 * e' K.member + e' lane64)) : let g k := (Dy.sum piece (weights i "scan_numbers" [.num k, .on [piece]])).val L e
    (g 0 = ∑ j ∈ range 4, w "scan_numbers" [0, j] ∧ g 1 = ∑ j ∈ range 4, w "scan_numbers" [1, j]) ∧ (Dy.sums [K.member, lane64] ((K.outs B i).value * (K.outs B i).value)).val L e = ∑ c ∈ range K.frame.width, Y c * Y c :=
  have g (k) (hk : k ≤ 1) := total_here (L := L) H piece (x := weights i "scan_numbers" [.num k, .on [piece]]) (f := (w "scan_numbers" [k, ·])) rfl fun j _ H => by
    simpa [weights] using C.given "scan_numbers" (each [number, piece]) (H.ok.update (v := number) hk)
  ⟨⟨g 0 zero_le_one, g 1 le_rfl⟩, sum_channels C.sized H fun e' G k => by rw [val_mul, hx e' G (k _ (by simp))]⟩
theorem factor_val (h : (K.normed' B i).Hold L) {Y} (hx : ∀ e', Here B a s (o + r) e' → e' K.group = e K.group → (K.outs B i).value.val L e' = Y (64 * e' K.member + e' lane64)) :
    L ⟨.long, i, "norm_scan" ++ "/" ++ "factor"⟩ [a, s, o + r, e K.group] / 2 ^ 148 = factor K.frame (w "scan_numbers") Y := by
  have r := Words.range (h.of_all (.head _)) H.ok (by simp [words, normWords]) (by simp [words, normWords]) C.long (words_in (i := i).1 "")
  have z := zeros ((h e H.ok).of_all (.tail _ (.head _)))
  reals [words, normWords, C.norm_sums H hx, H.tok] at r z
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, -⟩ := z
  obtain ⟨m, m', st, -, -, -, -, T, u, v, -⟩ := r
  have u := (Int.cast_nonneg (R := ℚ) u.1); have v := (Int.cast_nonneg (R := ℚ) v.1)
  rw [sub_eq_zero] at z2 z3 z4 z5
  rw [sub_sub, sub_eq_zero, z5, z4] at z6
  rw [z5, z4] at z7; rw [z6] at z8
  rw [factor, root_eq ⟨m.1, by have : _ + _ + (1 : ℤ) = 8192 := (by exact_mod_cast z3); omega⟩ ⟨st.1, by exact_mod_cast z2⟩ ⟨T.1, by linear_combination -z1⟩ (by linarith) (by linarith), z4]

include hr
theorem conv_val : (convEx Z B i x "scan_x" K.channels).val L e = conv Z w X "scan_x" [e K.group, 64 * e K.member + e lane64] r ∧ (convEx Z B i x "scan_bc" K.sides).val L e = conv Z w X "scan_bc" [e which, e K.group, e states] r := by
  have sp := H.span C.ok
  have k (key ax) (m : (key, ax ++ each [Z.d]) ∈ K.shapes Z ∧ (key ++ "_taps", ax ++ each [tap]) ∈ K.shapes Z ∧ (key ++ "_bias", ax) ∈ K.shapes Z) (free : ∀ e k, vals (update e Z.d k) ax = vals e ax ∧ vals (update e tap k) ax = vals e ax ∧
      vals (look B e k) ax = vals e ax ∧ vals (far B e k) ax = vals e ax) : (convEx Z B i x key ax).val L e = conv Z w X key (vals e ax) r := by
    rw [convEx, val_add, C.given _ _ H.ok m.2.2, recent_val C.pub H _ _ (f := fun k => w (key ++ "_taps") (vals e ax ++ [k])) (g := product Z w X key (vals e ax))
      (fun k l j n => by rw [C.given _ _ (here_far (H.update tap (Nat.le_of_lt_succ l)) n).2.ok m.2.1]; simp [free]) fun k l j n u => ?_, C.begun hr, Nat.add_sub_cancel_left, conv]
    rw [C.begun hr] at u ⊢; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le u
    rw [C.prod (by omega) (here_far (H.update tap (Nat.le_of_lt_succ l)) (by omega)).1 key ax m.1 (free _ · |>.1)]; simp [free]
  exact ⟨(k _ _ (by simp [shapes, matrices]) (by simp [channels])).trans (by simp [channels]), (k _ _ (by simp [shapes, matrices]) (by simp [sides])).trans (by simp [sides])⟩
theorem x_sum (T : Told K Z B L i w a s o X r e) (g : ((K.xGates B i).rules (convEx Z B i x "scan_x" K.channels)).At L e) : let c := 64 * e K.member + e lane64
    ((K.xGates B i).value * ⟨up.out.on (K.steps B i), 13⟩).val L e = silu (conv Z w X "scan_x" [e K.group, c] r) * (rising.at (height Z w X (e K.group) (c / 64) r) / 2 ^ 13) := by
  rw [val_mul, gated g (by listed) ⟨rfl, show 0 + scanGate.width ≤ 227 by decide⟩, (C.conv_val hr H).1, Dy.val, ex_val, T.key.2.1]; simp only [lane_lt H.ok]
theorem bc_sum (F : Lin.State ((K.floors B i).bits L e) 0 252 f) (g : ((K.bcGates B i).rules (convEx Z B i x "scan_bc" K.sides)).At L e) :
    ((K.bcGates B i).value * ⟨(Lin.pick 0 252 fun j => 2 ^ (252 - j)).on (K.floors B i), 119⟩).val L e = full Z w X (e which) (e K.group) (e states) r / unit f := by
  obtain ⟨k, u⟩ := Nat.exists_eq_add_of_le F.1
  rw [val_mul, gated g (by listed) ⟨rfl, show 0 + scanGate.width ≤ 198 by decide⟩, (C.conv_val hr H).2, Dy.val, ex_val, F.pick, full, unit, show 252 - f = k by omega, div_div_eq_mul_div, mul_div_assoc]
  congr 1; push_cast; rw [div_eq_div_iff (by positivity) (by positivity), ← pow_add, ← pow_add, add_comm, ← u]
omit C hr H
/-- What the scan reads of the entries. -/
structure Kept (K : Scan) (Z : Frame) (B : Batch) (L : World) (i : ℕ) (w : Layer) (X : ℕ → ℕ → ℚ) (r : ℕ) (e : Env) : Prop where
  z : (K.gates B i).value.val L e = silu (product Z w X "scan_z" [e K.group, 64 * e K.member + e lane64] r)
  x : (K.xs B i).value.val L e = entry Z w X (e K.group) (64 * e K.member + e lane64) r
  bc : ∀ c ≤ 1, (K.lifted B i c).val L e = unit (floor Z w X c (e K.group) r) ∧ (K.sideEx B i c).val L e = floored Z w X c (e K.group) (e states) r
include C hr H
theorem kept (T : Told K Z B L i w a s o X r e) (E : ∀ R ∈ K.entered Z B i x, R.Hold L) : Kept K Z B L i w X r e := by
  simp only [entered, plated, List.map, List.cons_append, List.nil_append, List.forall_mem_cons] at E
  obtain ⟨z, y, bc, fl, q, -⟩ := E
  refine ⟨(gated ((z e H.ok).of_all (.head _)) (by listed) ⟨rfl, le_rfl⟩).trans (by rw [C.prod hr H "scan_z" K.channels]; simp [channels]),
    (stored ((y e H.ok).of_all (.tail _ (.head _))) (by listed)).trans (congrArg _ (C.x_sum hr H T ((y e H.ok).of_all (.head _)))), fun c hc => ?_⟩
  have G := H.update which hc
  obtain ⟨-, b, p⟩ := laid_at (fl _ G.ok) (m := 260) (by decide +kernel)
  obtain ⟨f, F⟩ := hot_state b (by omega) (p _ (.head _))
  have u (k) (l : k < 128) := by
    have G' := G.update states (Nat.le_of_lt_succ l); have := rounded ((bc _ G'.ok).of_all (.tail _ (.head _))) (by listed)
    rw [C.bc_sum hr G' (f := f) (by simpa [floors_at G, floors_at G'] using F) ((bc _ G'.ok).of_all (.head _))] at this
    simp only [update_self, update_other (u := which) (v := states) (by simp), update_other (u := K.group) (v := states) (by simp), update_other (u := K.group) (v := which) (by simp)] at this; exact this
  obtain rfl : floor Z w X c (e K.group) r = f := (floor_iff F.1).2 ⟨(u · · |>.1), or_iff_not_imp_left.2 fun n => by_contra fun h => by
    have := zeros (q _ G.ok) _ (.head _); have p := (b.spell 252 8).1
    rw [val_add, val_sum, states_top, sum_eq_zero fun k m => ((u k (mem_range.1 m)).2.2.resolve_right fun y => h ⟨k, mem_range.1 m, y.2⟩).1, zero_add, val_whole, ex_val, Int.cast_eq_zero] at this
    simp [State.among F, n] at this; omega⟩
  exact ⟨by rw [lifted, Dy.val, ex_val, show (K.floors B i (.num c)).bits L e = (K.floors B i).bits L (update e which c) by simp [floors_at H, floors_at G], F.pick, unit]; simp,
    .trans (by simp [sideEx, Site.part, Dy.val_leaf, lows, site, sides]) (u _ (Nat.lt_succ_of_le (H.ok states))).2.1⟩
theorem win_val (A : Told K Z B L i w a s o X r e) (j) (l : j < 32 * B.spans) : let d := decays Z w X (e K.group) (e K.member)
    (K.windows B i).val L (look B e j) = if o ≤ j ∧ j ≤ o + r then window ((walk d r).2 - (walk d (j - o)).2) else 0 := by
  generalize hd : decays Z w X (e K.group) (e K.member) = d
  have dl (t) : 0 ≤ d t ∧ d t ≤ 2 ^ 53 := hd ▸ fading_le _
  dsimp only
  rw [windows_val C.pub H l A.marked]; simp only [old, State.among A.jumped, hd, edgeAt, decide_eq_true_eq]
  by_cases c : j = o + r
  · rw [sum_eq_zero fun k _ => by rw [if_neg (by omega), if_neg (by split <;> omega)]; simp]; simp [c, window]
  rw [if_neg c, zero_add]; by_cases y : o ≤ j ∧ j ≤ o + r
  · rw [if_pos y, window_is dl (by omega)]; congr 2; exact sum_congr rfl fun k m => by have := age_le d r k; have := age_eq d r (mem_range.1 m); split_ifs at * <;> omega
  rw [if_neg y, sum_eq_zero fun k m => by have := age_le d r k; split_ifs <;> omega]; simp
omit hr in
theorem by_names (h : ∀ e, Ok e → ∀ y ∈ K.factors B i, y.val L e = 0) : (K.byNames B i).val L e = (K.scanEx B i).val L e := by
  simp only [factors, List.forall_mem_cons, val_sub, sub_eq_zero] at h
  have u {e} (he : Ok e) (c) (l : c ≤ 1) : (K.units B i (.num c)).val L e = (K.lifted B i c).val L e := by
    have := (h _ (he.update (v := which) l)).2.1
    rw [Dy.val, Dy.val, ex_val, floors_at ((here he).update which l)] at this; rw [lifted, Dy.val, Dy.val, ex_val, floors_at (here he)]; simpa [units, long, Dy.leaf, floors] using this
  simp only [byNames, scanEx, scanOf, val_add, val_mul, sum_keys C.ok.broad, (h e H.ok).1, u H.ok 1 le_rfl]
  congr 2; refine sum_congr rfl fun j m => ?_
  have G := here_far H (mem_range.1 m); simp only [of_key (mem_range.1 m), val_mul, (h _ G.2.ok).2.2.1, (h _ G.1.ok).2.2.2.1, u G.1.ok 0 zero_le_one]
theorem scan_val (T : ∀ r ≤ τ, ∀ e, Here B a s (o + r) e → Told K Z B L i w a s o X r e ∧ Kept K Z B L i w X r e) : (K.scanEx B i).val L e = scanned Z w X (e K.group) (64 * e K.member + e lane64) r := by
  obtain ⟨A, D⟩ := T r hr e H; have sp := H.span C.ok
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show o + (r + 1) ≤ 32 * B.spans by omega)
  generalize hd : decays Z w X (e K.group) (e K.member) = d
  have dl (t) : 0 ≤ d t ∧ d t ≤ 2 ^ 53 := hd ▸ fading_le _
  have wv := C.win_val hr H A; rw [hd] at wv; dsimp only at wv
  reals [scanEx, scanOf, scanned, sum_keys C.ok.broad, Lin.val_number, A.asked, (D.bc 1 le_rfl).1, D.x, C.given "scan_skip" (each K.heads') H.ok, ex_val, A.key.2.2.1, lane_lt H.ok]
  rw [hn, sum_range_add, sum_range_add, sum_eq_zero fun j m => by have := mem_range.1 m; rw [wv _ (by omega), if_neg (by omega)]; simp, sum_eq_zero (s := range n) fun j m => by have := mem_range.1 m; rw [wv _ (by omega), if_neg (by omega)]; simp,
    sum_congr rfl (g := fun j => paired Z w X (e K.group) (e K.member) r j * entry Z w X (e K.group) (64 * e K.member + e lane64) j) fun j m => ?_]
  · simp [heads', div_eq_mul_inv]
  have := mem_range.1 m; have l : o + j < 32 * B.spans := by omega
  obtain ⟨A', D'⟩ := T j (by omega) _ (here_far H l).1
  rw [wv _ l, if_pos (by omega), of_key l, of_key l, D'.x, total_here (here_far H l).2 states rfl (f := fun k => floored Z w X 1 (e K.group) k r * floored Z w X 0 (e K.group) k j) fun k u G => by
    rw [val_mul, ((T r hr _ G).2.bc 1 le_rfl).2, look_update (by simp), of_key l, ((T j (by omega) _ (here_far (H.update states (Nat.le_of_lt_succ u)) l).1).2.bc 0 zero_le_one).2]; simp]
  have := A'.key.1
  reals [ex_val, A'.key.2.2.2, (D'.bc 0 zero_le_one).1, paired, Nat.add_sub_cancel_left, far_other, group_name, member_name, lane64_name, walked, ← hd, Int.cast_pow, Int.cast_ofNat] at this ⊢
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ two_ne_zero]; simp
theorem out_val (R : ∀ R ∈ K.ruled Z B i x, R.Hold L) : (K.updateEx Z B i).val L e = K.output Z w X r (e Z.d) := by
  simp only [ruled, List.forall_mem_append, List.forall_mem_cons] at R
  obtain ⟨R, E, y, g, n, -⟩ := R
  have T r hr e H := And.intro (C.walks R r hr e H).2 (C.kept hr H (C.walks R r hr e H).2 E)
  have v {e} (H : Here B a s (o + r) e) : (K.outs B i).value.val L e = passed Z w X (e K.group) r (64 * e K.member + e lane64) := by
    rw [Bf16.floored (g e H.ok) (by listed), val_mul, (T r hr e H).2.z, sub_eq_zero.1 ((val_sub ..).symm.trans (zeros (y e H.ok) _ (.head _))), C.by_names H fun e he _ m => zeros (y e he) _ (.tail _ m), C.scan_val hr H T, passed]
  refine total_here H _ (Nat.sub_add_cancel (of_decide_eq_true C.sized).1) fun g _ H => sum_channels C.sized H fun e' G k => ?_
  have := C.factor_val G n fun _ H k => k ▸ v H
  have u : e' K.group = g ∧ e' Z.d = e Z.d := by simp [k]
  reals [v G, C.given "scan_gain" K.channels G.ok, C.given "scan_out" (.on [Z.d] :: K.channels) G.ok, words, normWords, G.tok, normed, u] at this ⊢
  simp [← this, channels, u]; left; ring
end Rows
end KL.Bf16.Mix.Scan
