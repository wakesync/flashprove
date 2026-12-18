-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BroadRanks.lean: the router of the family wide: gaps, ranks and shares are forced. -/
import KL.BroadGaps
set_option linter.unusedSectionVars false
namespace KL.Broad
open Finset Function Spec KL.Ints
open Nemotron hiding Layer Row cell line near
open Llama (shares member)
open Sized (channel group line swap swap_off swap_weights swap_planes)
open Wide (Hot hot_of Hot.pick abs_exp abs_sigmoid leader sigmoidAt fineSigmoid fineExp best choice ranks nears hot)
variable [Z : Shape] [Reach] {W W' : World} {e : Env} {B : Batch} {a s t i : ℕ} {D : Data} {m w : Layer}

/-- The sizes of the router's and the experts' weights. -/
structure Routes (w : Layer) : Prop where
  top : Z.e < 256
  lift : |word w "words/lift"| ≤ 2 ^ 46
  bySigmoid : |word w "words/by_sigmoid"| ≤ 2 ^ 22
  rule : ∀ k < 8, ∀ r < 8, |w "words/rule" [k, r]| ≤ 2 ^ 38
  bonus : ∀ k < Z.e + 1, |w "words/bonus" [k]| ≤ 2 ^ 22
  bias : ∀ k < Z.e + 1, |w "words/bias" [k]| ≤ 2 ^ 46
  router : ∀ k < Z.e + 1, ∀ c < Z.c + 1, |w "router" [k, c]| ≤ 2 ^ 15
  groups : ∀ g < Z.r + 1, (0 ≤ w "words/routed_times" [g] ∧ w "words/routed_times" [g] ≤ 127) ∧ |w "words/routed_loudness" [g]| ≤ 2 ^ 11 ∧ ∀ k < Z.e + 1, ∀ j < 128, ∀ c < Z.c + 1,
    |w "routed_down" [k, c, g, j]| ≤ 512 ∧ ∀ f < 2, |w "routed_gate" [k, g, j, f, c]| ≤ 128 ∧ |w "routed_up" [k, g, j, f, c]| ≤ 128
theorem Facts.routes (F : Facts m w) : Routes w := by
  have r := F.ranges; have a := F.words ("lift", 46) (by decide); have b := F.words ("by_sigmoid", 22) (by decide)
  simp only [Broad.ranges, halfRanges, bytes, Broad.words, one_ne_zero, if_false, List.cons_append, List.nil_append, List.forall_mem_cons, List.forall_mem_append, String.reduceAppend] at r a b
  obtain ⟨-, -, -, -, -, -, rt, -, -, -, -, bi, bo, ru, -, ⟨-, g, u, d, -, ti, lo, -⟩, -⟩ := r
  exact ⟨F.ok.2.2.2.2.1, abs_le.2 (by omega), abs_le.2 (by omega), fun _ _ _ _ => ru.abs inside (by simp), fun _ _ => bo.abs inside (by simp), fun _ _ => bi.abs inside (by simp), fun _ _ _ _ => rt.abs inside (by simp),
    fun _ _ => ⟨ti _ inside, lo.abs inside (by simp), fun _ _ _ _ _ _ => ⟨d.abs inside (by simp), fun _ _ => ⟨g.abs inside (by simp), u.abs inside (by simp)⟩⟩⟩⟩
theorem val_number (hW : Based (data B) W) (z : Z.e < 256) (he : Ok e) : (datum "wide/number" [expert]).val W e = number (e expert) := by
  simpa [datum] using hW.data _ (.head _) [e expert] (.cons ((he expert).trans (Nat.le_of_lt_succ z)) .nil)
omit Z in
theorem ranked_eq {n : ℕ} {K : ℕ → ℤ} {p : ℕ → ℕ} (hp : ∀ r < 8, p r < n + 1) (down : ∀ r' < 8, ∀ r < r', K (p r') < K (p r)) (rest : ∀ x < n + 1, (∀ r < 8, p r ≠ x) → K x < K (p 7))
    {r} (hr : r < 8) : first (fun e => if #{x ∈ range (n + 1) | K e < K x} = r then 1 else 0) n = p r := by
  have card (j) (hn : j ≤ 8) : #((range j).image p) = j := by
    rw [card_image_of_injOn, card_range]
    intro u hu v hv h
    simp only [coe_range, Set.mem_Iio] at hu hv
    have := down u (by omega) v; have := down v (by omega) u
    rw [h] at *; omega
  have le (u v) (h : u ≤ v) (hv : v < 8) : K (p v) ≤ K (p u) := h.eq_or_lt.elim (· ▸ le_rfl) fun h => (down v hv u h).le
  have count (r) (hr : r < 8) : #{x ∈ range (n + 1) | K (p r) < K x} = r := by
    rw [← card r hr.le, card r hr.le]
    refine Eq.trans (congrArg _ ?_) (card r hr.le)
    ext x; simp only [mem_filter, mem_range, mem_image]
    refine ⟨fun h => ?_, fun ⟨u, hu, e⟩ => e ▸ ⟨hp u (by omega), down r hr u hu⟩⟩
    by_contra! c
    have := rest x h.1 fun u hu e => c u (not_le.1 fun m => by have := le r u m hu; rw [e] at this; omega) e
    have := le r 7 (by omega) (by omega); omega
  refine first_eq (by have := hp r hr; omega) (fun k _ => by simp only [count r hr, if_true]; omega) fun k hk => ?_
  suffices #{x ∈ range (n + 1) | K k < K x} ≠ r by simp [this, count r hr]
  by_cases c : ∃ u < 8, p u = k
  · obtain ⟨u, hu, rfl⟩ := c
    rw [count u hu]; rintro rfl; omega
  · have := rest k (by have := hp r hr; omega) (by simpa using c)
    have : #((range 8).image p) ≤ #{x ∈ range (n + 1) | K k < K x} := card_le_card fun x m => by
      obtain ⟨u, hu, rfl⟩ := mem_image.1 m
      have := le u 7 (by simpa [Nat.lt_succ_iff] using hu) (by omega)
      exact mem_filter.2 ⟨mem_range.2 (hp u (mem_range.1 hu)), by omega⟩
    rw [card 8 le_rfl] at this; omega
theorem lines_one {Format} : (lines B i).One D Format := by
  intro W W' e he _ _ _ same0 h h' k hk
  have same (n : Nm) (m : n.key ≠ "lines") : W' n = W n := same0 _ (by cases n; simp_all [lines, tab, cell])
  have same' (key) (m : key ≠ "lines") : planes W' ⟨.cell, i, key⟩ = planes W ⟨.cell, i, key⟩ := by unfold planes; rw [same _ m]
  have hw : W'.weights = W.weights := funext₂ fun i k => same0 _ (by simp [lines, tab, cell])
  have bs : (best B i).val W' e = (best B i).val W e := by values [best, Placed.argument, Placed.overOf, Placed.underOf, shares, same' "share" (by simp)]
  obtain ⟨r, z⟩ := tab_at h
  obtain ⟨r', z'⟩ := tab_at h'
  have := abs_le.1 (abs_exp r); have := abs_le.1 (abs_exp r'); have := abs_le.1 (abs_sigmoid r); have := abs_le.1 (abs_sigmoid r')
  values [bs, hw, datum, Ex.val_leaf, same ⟨.data, 0, "wide/number"⟩ (by simp), choice, ranks, same' "choice" (by simp), same' "ranks" (by simp), same ⟨.cell, i, "logits"⟩ (by simp)] at z z'
  have := zero_of_le (z.1.sub z'.1) (by omega) (by omega)
  have := zero_of_le (z.2.2.1.sub z'.2.2.1) (by omega) (by omega)
  have sg {k} := Placed.one (c := fineSigmoid) (k := k) finer_sigmoid_ok r r' (by decide) (by decide) z.2.2.2.2.1 z'.2.2.2.2.1 (by omega) (Nat.zero_le _)
  by_cases q : k < 114
  · exact sg q
  by_cases q' : k < 186
  · exact Placed.one (c := fineExp) finer_exp_ok r r' (by decide) (by decide) z.2.2.2.2.2 z'.2.2.2.2.2 (by omega) (not_lt.1 q) q'
  have f := Form.congr (f := share.finer 8) (low := 40) (n := 48) (by decide +kernel) fun p m => sg (Placed.place_lt (c := fineSigmoid) m (by decide))
  values [lines, tab] at f r r' hk ⊢
  have := r.spell 186 66; have := r'.spell 186 66
  rw [f] at z'
  have := zero_of_le (z.2.2.2.1.sub z'.2.2.2.1) (by omega) (by omega)
  exact r.inj r' (first := 186) (n := 66) (by omega) (by omega) (by omega)
theorem fired (hW : Based D W) (h : (routedTable B i).own.At W e) {G U A : ℤ} (hG : prime ∣ (onRouted B i "gate_sums").val W e - G) (hG' : |G| ≤ 2 ^ 40)
    (hU : W ⟨.cell, i, "routed_u"⟩ (vals e (tok B [chosen, group, member])) = U) (hU' : |U| ≤ A) (hA : A ≤ 2 ^ 40)
    (ht : 0 ≤ W.weights i "words/routed_times" [e group] ∧ W.weights i "words/routed_times" [e group] ≤ 127)
    (hs : ∀ f < 3, 43 * ∑ k ∈ range 43, W.weights i "words/routed_silu" [e group, f, k] ^ 2 ≤ ([2 ^ 19, 2 ^ 10, 2 ^ 26].getD f 0) ^ 2) :
    W ⟨.cell, i, "routed_h"⟩ (vals e (tok B [chosen, group, member])) = neuron (W.weights i) "routed_" (e group) G U ∧ |neuron (W.weights i) "routed_" (e group) G U| ≤ 144 * A + 1 := by
  obtain ⟨b, z⟩ := tab_at h
  have hh := abs_le.1 (whole_at h (.head _))
  simp only [zero_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_ofNat, Ex.val_one, val_held, val_weight, ixs_cell, val_pow2, Ex.val_upTo, Cell.val_plane, Cell.val_number,
    vals_cons, vals_nil, Ix.val_num, Ix.val_one, vals_each, List.map_cons, List.map_nil, onRouted, String.reduceAppend, one_mul, hU] at z hh hG
  obtain ⟨z0, za, zb, zs, zh, z⟩ := z
  obtain ⟨x1, x2⟩ := steps_lay b z
  generalize (stepValue _ 28 stages).val W e = x at *
  have a0 := abs_silu (by norm_num) b (hs 0 (by omega))
  have a1 := abs_silu (by norm_num) b (hs 1 (by omega))
  have a2 := abs_silu (by norm_num) b (hs 2 (by omega))
  simp only [List.getD_cons_zero, List.getD_cons_succ] at a0 a1 a2
  rw [eq_of_small za (hW.small ..) (a0.trans (by norm_num)), eq_of_small zb (hW.small ..) (a1.trans (by norm_num))] at zs
  have a3 := abs_add_le' (abs_mul_le a0 a1) a2
  rw [eq_of_small zs (hW.small ..) (a3.trans (by norm_num))] at zh
  have a4 := abs_le.1 (abs_mul_le a3 hU')
  have r := b.spell 42 22
  have zh := zero_of_le zh (by omega) (by omega)
  have m := abs_le.1 (abs_mul_le (x := 1 + W.weights i "words/routed_times" [e group]) (A := 128) (by rw [abs_le]; omega) x1)
  have hx := zero_of_le (z0.sub (hG.mul_left 96)) (by rw [abs_le] at hG'; omega) (by rw [abs_le] at hG'; omega)
  have hx : 96 * G / (1 + W.weights i "words/routed_times" [e group]) = x := (floor_eq (r := 0) (by omega) le_rfl (by omega)).1
  have e (c : ℕ → ℤ) : ∑ k ∈ range 42, c k * stepPlane stages x k = _ := sum_congr rfl fun k m => by rw [← x2 k (mem_range.1 m)]
  simp only [neuron, String.reduceAppend, hx, e, Ints.round, abs_le]
  omega
theorem routed_one {Format : Tensors → Prop}
    (ht : ∀ w e, Ok e → Format w → 0 ≤ w i "words/routed_times" [e group] ∧ w i "words/routed_times" [e group] ≤ 127) :
    (routedTable B i).One D Format := by
  intro W W' e he _ _ hF same h h' k hk
  have ht := ht _ e he hF
  have hg : W' ⟨.cell, i, "routed_gate_sums"⟩ = W ⟨.cell, i, "routed_gate_sums"⟩ := same _ (by simp [routedTable, tab, cell])
  have hw : W'.weights = W.weights := funext₂ fun i k => same _ (by simp [routedTable, tab, cell])
  have hu : W' ⟨.cell, i, "routed_u"⟩ = W ⟨.cell, i, "routed_u"⟩ := same _ (by simp [routedTable, tab, cell])
  obtain ⟨b, z⟩ := tab_at h
  obtain ⟨b', z'⟩ := tab_at h'
  have hh := abs_le.1 (whole_at h (.head _))
  have hh' := abs_le.1 (whole_at h' (.head _))
  simp only [zero_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_ofNat, Ex.val_one, val_held, val_weight, ixs_cell, val_pow2, Ex.val_upTo, Cell.val_plane, Cell.val_number,
    vals_cons, vals_nil, Ix.val_num, Ix.val_one, vals_each, List.map_cons, List.map_nil, onRouted, String.reduceAppend, one_mul, hw, hu, hg] at z hh z' hh'
  obtain ⟨z0, za, zb, zs, zh, z⟩ := z
  obtain ⟨z0', za', zb', zs', zh', z'⟩ := z'
  obtain ⟨x1, x2⟩ := steps_lay b z
  obtain ⟨y1, y2⟩ := steps_lay b' z'
  generalize (stepValue _ 28 stages).val W e = x at *
  generalize (stepValue _ 28 stages).val W' e = y at *
  have : prime ∣ (1 + W.weights i "words/routed_times" [e group]) * (y - x) := by have := z0.sub z0'; rwa [sub_sub_sub_cancel_left, ← mul_sub] at this
  obtain rfl : y = x := by
    have := never (A := 128) (B := 2 ^ 29) this (by rw [abs_le]; omega) (by rw [abs_le] at *; omega)
    omega
  have low (k) (hk : k < 42) := (y2 k hk).trans (x2 k hk).symm
  by_cases c : k < 42
  · exact low k c
  have e (c : ℕ → ℤ) : ∑ k ∈ range 42, c k * (cell i "routed_neurons" (tok B [chosen, group, member])).bits W' e k = _ := sum_congr rfl fun k m => by rw [low k (mem_range.1 m)]
  simp only [e] at za' zb' zs'
  rw [← Int.modEq_iff_dvd] at za zb zs zh za' zb' zs' zh'
  have s := (zs.symm.trans (((za.symm.trans za').mul (zb.symm.trans zb')).add_right _)).trans zs'
  have := ((zh.symm.sub zh'.symm).trans ((((s.mul_right _).add_right _).sub_right _).sub_right _)).dvd
  have r := b.spell 42 22
  have r' := b'.spell 42 22
  have := zero_of_le this (by omega) (by omega)
  have := b.inj b' (first := 42) (n := 22) (k := k) (by omega) (by omega) hk
  exact this
/-- What the ranks hold. -/
structure Ranked (W : World) (i a s t : ℕ) (L : ℕ → ℤ) : Prop where
  powers : ∀ k < Z.e + 1, W ⟨.cell, i, "powers"⟩ [a, s, t, k] = powerOf L k ∧ |powerOf L k| ≤ 2 ^ 26
  ranks : ∀ r < 8, let b := planes W ⟨.cell, i, "ranks"⟩ [a, s, t, r]; let p := ranked (W.weights i) L r
    Bits b 156 ∧ (p < Z.e + 1 ∧ Hot W i "picks" a s t r 256 p) ∧ spell b 66 12 = sigmoidOf (W.weights i) L p ∧ spell b 78 31 = level (W.weights i) L r + 2 ^ 30 ∧ spell b 109 23 = powerOf L p
theorem ranks_forced (hW : Based (data B) W) (F : Routes (W.weights i)) (h : (lines B i).own.Hold W) (hr : (ranking B i).Hold W) (H : Here B a s t e) {L : ℕ → ℤ}
    (hL : ∀ k < Z.e + 1, W ⟨.cell, i, "logits"⟩ [a, s, t, k] = L k ∧ |L k| ≤ 2 ^ 47) : (best B i).val W e = largest L Z.e ∧ Ranked W i a s t L := by
  have ze := F.top; have nb := @number_lt
  have bx : |(best B i).val W e + 2 ^ 31| ≤ 2 ^ 32 + 2 ^ 32 * 2 ^ 10 := Placed.abs_argument (c := sigmoidAt) ((hr e H.ok).bitsOf (.tail _ (.head _))) (by decide) (by decide)
  have ar {e'} (H' : Here B a s t e') : (best B i).val W e' = (best B i).val W e := by values [best, Placed.argument, Placed.overOf, Placed.underOf, shares, H.tok, H'.tok]
  generalize (best B i).val W e = x at bx ar ⊢
  have ch := ((hr e H.ok).bitsOf (.tail _ (.tail _ (.head _)))).spell 0 8
  have rk (r) (m : r < 8) : Bits (planes W ⟨.cell, i, "ranks"⟩ [a, s, t, r]) 156 := by
    have H := H.update rank (i := r) inside
    have := (hr _ H.ok).bitsOf (.head _)
    values [ranks, H.token] at this; exact this
  values [choice, H.tok] at ch
  generalize hc : spell (planes W ⟨.cell, i, "choice"⟩ [a, s, t]) 0 8 = c at ch
  have s11 := (rk 7 (by omega)).spell 0 66
  have entry (k) (hk : k < Z.e + 1) : let b := planes W ⟨.cell, i, "lines"⟩ [a, s, t, k]; let g := 256 * (x - L k) + number k - c; let y := 256 * (x - word (W.weights i) "words/lift") - g
      let σ := (sigmoid.finer 8).value (share.finer 8) y; let P := (exp.finer 18).value (coarse.finer 18) g * (exp.finer 18).value (fine.finer 18) g
      Bits b 252 ∧ (0 ≤ g ∧ (b 155 ≠ 0 → g = 0)) ∧ (W ⟨.cell, i, "powers"⟩ [a, s, t, k] = P ∧ |P| ≤ 2 ^ 26) ∧ ((share.finer 8).val fun p => b (fineSigmoid.place p)) = σ ∧
      (spell b 24 16 + 2 ^ 16 * (b 40 + spell b 42 12 - b 41 - spell b 54 12) - 2 ^ 15 = y / 2 ^ 24 ∧ |y| ≤ 2 ^ 53) ∧
      spell b 186 66 = (word (W.weights i) "words/by_sigmoid" * σ + W.weights i "words/bonus" [k]) * 2 ^ 51 - g - spell (planes W ⟨.cell, i, "ranks"⟩ [a, s, t, 7]) 0 66 + 2 ^ 51 + 2 ^ 65 := by
    have H := H.update expert (i := k) inside
    obtain ⟨r, z⟩ := tab_at (h _ H.ok)
    have y := (hr _ H.ok).zero _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    have a1 := abs_le.1 (abs_exp r); have a2 := abs_le.1 (abs_sigmoid r)
    have zr := zero_append.1 (zero_cons.1 (zero_cons.1 (zero_cons.1 (zero_cons.1 z).2).2).2).2
    have v := Placed.value (c := fineSigmoid) finer_sigmoid_ok r (by decide) (by decide) zr.1 (f := share.finer 8) (by decide +kernel)
    have c1 := Placed.value (c := fineExp) finer_exp_ok r (by decide) (by decide) zr.2 (f := coarse.finer 18) (by decide +kernel)
    have c2 := Placed.value (c := fineExp) finer_exp_ok r (by decide) (by decide) zr.2 (f := fine.finer 18) (by decide +kernel)
    have P := abs_mul_le ((Placed.abs_form (c := fineExp) r (by decide) (f := coarse.finer 18) (n := 19) (by decide +kernel) (by decide)).trans (show _ ≤ 2 ^ 15 by decide))
      ((Placed.abs_form (c := fineExp) r (by decide) (f := fine.finer 18) (n := 19) (by decide +kernel) (by decide)).trans (show _ ≤ 2 ^ 11 by decide))
    obtain ⟨ov, -, pl⟩ := Placed.lays (c := fineExp) finer_exp_ok r (by decide) (by decide) zr.2 rfl
    have ab : (cell i "lines" (tok B [expert])).bits W _ 154 = if 0 < (_ + -1) / 2 ^ 40 then 1 else 0 := pl .above rfl
    have be : (cell i "lines" (tok B [expert])).bits W _ 155 = if (_ + -1) / 2 ^ 40 < 0 then 1 else 0 := pl .below rfl
    have ov : ((cell i "lines" (tok B [expert])).number 156 11).val W _ = max ((_ + -1) / 2 ^ 40 - 1) 0 := ov
    have e1 : (fineExp.argument (cell i "lines" (tok B [expert]))).val W (update e expert k) = (Cell.number _ 114 40 + pow2 40 * (Cell.plane _ 154 + Cell.number _ 156 11 - Cell.plane _ 155 - 0) - .num (-1)).val W _ := rfl
    have e2 : (fineSigmoid.argument (cell i "lines" (tok B [expert]))).val W (update e expert k) =
      (Cell.number _ 0 (24 + 16) + pow2 40 * (Cell.plane _ 40 + Cell.number _ 42 12 - Cell.plane _ 41 - Cell.number _ 54 12) - .num (2 ^ 39)).val W _ := rfl
    rw [c1, c2] at P
    values [lines, tab, ar H, val_number hW ze H.ok, choice, ranks, H.tok, H.token, hc, (hL k hk).1, spell_add (first := 0) 24 16, zero_add] at z y r v c1 c2 ab be ov e1 e2
    rw [c1, c2] at y; rw [v] at z
    generalize (fineExp.argument _).val W (update e expert k) = g at *
    generalize (fineSigmoid.argument _).val W (update e expert k) = u at *
    have := abs_le.1 (hL k hk).2
    have := abs_le.1 F.lift
    have := abs_le.1 (F.bonus k hk)
    have sg := finer_share u
    have := abs_le.1 (abs_mul_le F.bySigmoid (y := (sigmoid.finer 8).value (share.finer 8) u) (B := 2048) (by rw [abs_le]; omega))
    rw [abs_le] at bx
    have := nb (hk.trans_le ze)
    have := r.spell 114 40; have := r.spell 0 24; have := r.spell 186 66
    have z1 := zero_of_le z.1 (by omega) (by omega)
    have := never (A := 1) (B := 2 ^ 40) z.2.1 (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    have z3 := zero_of_le z.2.2.1 (by omega) (by omega)
    have z4 : prime ∣ (_ * (sigmoid.finer 8).value (share.finer 8) u + _) * _ - _ - _ := z.2.2.2.1
    have z4 := zero_of_le z4 (by omega) (by omega)
    dsimp only
    rw [sub_eq_zero.1 z1, show 256 * (x - word (W.weights i) "words/lift") - g = u by omega]
    exact ⟨r, by omega, ⟨eq_of_small y (hW.small ..) (P.trans (by norm_num)), P⟩, v, ⟨by omega, by rw [abs_le]; omega⟩, by omega⟩
  have z := (hr e H.ok).zero _ (.tail _ (.tail _ (.head _)))
  rw [Ex.val_sub, H.sum expert (n := Z.e + 1) rfl (f := fun k => planes W ⟨.cell, i, "lines"⟩ [a, s, t, k] 155) fun k _ H => by values [lines, tab, H.tok], Ex.val_one] at z
  have := Bits.sum (b := fun k => planes W ⟨.cell, i, "lines"⟩ [a, s, t, k] 155) (n := Z.e + 1) fun k m => (entry k m).1 155 (by omega)
  have := zero_of_le z (by omega) (by omega)
  obtain ⟨j, hj, hj'⟩ := exists_of_sum_ne (f := fun k => planes W ⟨.cell, i, "lines"⟩ [a, s, t, k] 155) (n := Z.e + 1) (by omega)
  have := (entry j hj).2.1.2 hj'
  have := nb (hj.trans_le ze)
  have e1 := largest_eq (f := fun k => 256 * L k - number k) (n := Z.e) (x := 256 * x - c) (fun k m => by have := (entry k (by omega)).2.1.1; omega) ⟨j, by omega, by omega⟩
  obtain rfl : x = largest L Z.e := (largest_eq (fun k m => by have := (entry k (by omega)).2.1.1; have := nb (k := k) (by omega); omega) ⟨j, by omega, by omega⟩).symm
  simp only [show ∀ k, 256 * (largest L Z.e - L k) + number k - c = gap L k from fun k => by rw [gap, e1]; ring] at entry
  choose! p hq using hot_of (key := "picks") (u := rank) (v := every) (fun e he => ⟨List.forall_mem_singleton.2 ((hr e he).zero _ (.head _)), List.forall_mem_singleton.2 ((hr e he).bits _ (.tail _ (.tail _ (.tail _ (.head _))))), nofun⟩) H (by simp)
  replace hq (r) (m : r < 8) : Hot W i "picks" a s t r 256 (p r) := hq r inside
  have hp (r) (m : r < 8) : Hot W i "picks" a s t r (Z.e + 1) (p r) := ⟨by_contra fun c => by
    have H := H.update rank (i := r) inside
    have z := (hr _ H.ok).zero _ (.tail _ (.head _))
    rw [Ex.val_sub, H.sum expert (n := Z.e + 1) rfl (f := fun _ => 0) fun k hk H => by
      values [picks, hot, H.tok, update_other (u := rank) (v := expert) (by simp), (hq r m).2 k (by omega), show k ≠ p r by omega, if_false]] at z
    simpa using zero_of_le z (by simp) (by simp), fun l hl => (hq r m).2 l (by omega)⟩
  have step (o) (m : o < 7) := (rk o (by omega)).spell 0 66
  have rw' (r) (m : r < 8) : let b := planes W ⟨.cell, i, "ranks"⟩ [a, s, t, r]
      spell (planes W ⟨.cell, i, "lines"⟩ [a, s, t, p r]) 186 66 = ∑ o ∈ range 7, (if r ≤ o then spell (planes W ⟨.cell, i, "ranks"⟩ [a, s, t, o]) 0 66 + 1 else 0) + 2 ^ 65 ∧
      spell b 66 12 = sigmoidOf (W.weights i) L (p r) ∧ spell b 78 31 = lifted (W.weights i) L (p r) / 2 ^ 24 + 2 ^ 30 ∧ spell b 109 23 = powerOf L (p r) := by
    have H := H.update rank (i := r) inside
    have pk := Hot.pick (u := rank) (v := expert) (by rw [update_self]; exact hp r m) H
    have H' := H.update expert (Nat.le_of_lt_succ (hp r m).1)
    have z : Zero _ W _ := (hr _ H.ok).zero
    obtain ⟨b, -, P, σ, lv, -⟩ := entry _ (hp r m).1
    values [ranking, picks, pk, lines, tab, ranks, H'.tok, H.token, P.1, σ, lv.1, sum_ite_eq, mem_range, Nat.lt_succ_iff, ite_mul, one_mul, zero_mul] at z
    have M0 : 0 ≤ ∑ o ∈ range 7, if r ≤ o then spell (planes W ⟨.cell, i, "ranks"⟩ [a, s, t, o]) 0 66 + 1 else 0 := sum_nonneg fun o m => by have := step o (mem_range.1 m); omega
    have M := abs_le.1 (abs_sum_le (n := 7) (A := 2 ^ 66) (f := fun o => if r ≤ o then spell (planes W ⟨.cell, i, "ranks"⟩ [a, s, t, o]) 0 66 + 1 else 0) fun o m => by
      have := step o m; rw [abs_le]; omega)
    have := b.spell 186 66
    have := (rk r m).spell 66 12; have := (rk r m).spell 78 31; have := (rk r m).spell 109 23
    have sg := finer_share (lifted (W.weights i) L (p r))
    have := abs_le.1 P.2; have := abs_le.1 lv.2
    simp only [sigmoidOf, powerOf, lifted] at sg ⊢
    have := zero_of_le z.2.2.2.2.1 (by omega) (by omega)
    have := zero_of_le z.2.2.2.2.2.2.1 (by omega) (by omega)
    omega
  have key (k) (m : k < Z.e + 1) : _ = keyOf (W.weights i) L k - _ + _ + _ := (entry k m).2.2.2.2.2
  have rank (r) (m : r < 8) : ranked (W.weights i) L r = p r := by
    refine ranked_eq (fun r m => (hp r m).1) (fun r' m' r m => ?_) (fun k hk c => ?_) m
    · have := key _ (hp r (by omega)).1; have := key _ (hp r' m').1; have := (rw' r (by omega)).1; have := (rw' r' m').1
      have := sum_lt_sum (s := range 7) (f := fun o => if r' ≤ o then spell (planes W ⟨.cell, i, "ranks"⟩ [a, s, t, o]) 0 66 + 1 else 0)
        (g := fun o => if r ≤ o then spell (planes W ⟨.cell, i, "ranks"⟩ [a, s, t, o]) 0 66 + 1 else 0) (fun o m => by have := step o (mem_range.1 m); omega)
        ⟨r, mem_range.2 (by omega), by have := step r (by omega); omega⟩
      omega
    · have H := H.update expert (i := k) inside
      have z := (hr _ H.ok).zero _ (.tail _ (.tail _ (.tail _ (.head _))))
      rw [Ex.val_sub, H.sum rank (n := 8) rfl (f := fun _ => 0) fun r m H => by
        values [picks, hot, H.tok, update_other (u := expert) (v := rank) (by simp), (hp r m).2 k hk, (c r m).symm, if_false]] at z
      values [lines, tab, H.tok, sum_const_zero] at z
      have b := (entry k hk).1
      have := b 251 (by omega); have := b.spell 186 65
      have := zero_of_le z (by omega) (by omega)
      have := key k hk; have := key _ (hp 7 (by omega)).1
      have l := (rw' 7 (by omega)).1
      rw [sum_eq_zero fun o m => if_neg (by simpa using m)] at l
      have : spell (planes W ⟨.cell, i, "lines"⟩ [a, s, t, k]) 186 66 = _ + _ * planes W _ _ 251 := spell_succ 65
      omega
  exact ⟨rfl, fun k m => (entry k m).2.2.1, fun r m => by rw [level, rank r m]; exact ⟨rk r m, ⟨(hp r m).1, hq r m⟩, (rw' r m).2⟩⟩
theorem sharing_forced (F : Routes (W.weights i)) (hs : (sharing B i).Hold W) (H : Here B a s t e) {L : ℕ → ℤ} (R : Ranked W i a s t L) :
    ∀ r < 8, spell (planes W ⟨.cell, i, "shares"⟩ [a, s, t, r]) 0 16 = given (W.weights i) L r ∧ |given (W.weights i) L r| ≤ 2 ^ 16 := by
  have nr (l) (hl : l < 2) (o) (ho : o < 8) : planes W ⟨.cell, i, "near"⟩ [a, s, t, l, o] 80 = near (W.weights i) L l o := by
    have H := (H.update leader (i := l) inside).update other (i := o) inside
    have n := (hs _ H.ok).bitsOf (.head _)
    have z : Zero _ W _ := (hs _ H.ok).zero
    have u : update (update e leader l) other o leader = l := by simp
    have up := (H.sum (W := W) rank (x := .tie (var rank) (var leader) * ((ranks B i (.on [rank])).number 78 31 - pow2 30)) (n := 8) rfl
      (f := fun r => (if r = l then 1 else 0) * (spell (planes W ⟨.cell, i, "ranks"⟩ [a, s, t, r]) 78 31 - 2 ^ 30)) fun r _ H => by values [ranks, H.token]; simp).trans (sum_hot (by omega) (fun _ _ => rfl) _)
    values [sharing, up] at z
    values [nears, ranks, H.token, u, spell_succ 39, Nat.reduceAdd] at n z
    have := (R.ranks l (by omega)).1.spell 78 31; have := (R.ranks o ho).1.spell 78 31
    have := (R.ranks l (by omega)).2.2.2.1; have := (R.ranks o ho).2.2.2.1
    have := n.spell 0 39; have := n.spell 40 39; have := n 39 (by omega); have := n 79 (by omega); have := n 80 (by omega)
    have := zero_of_le z.1 (by omega) (by omega)
    have := zero_of_le z.2.1 (by omega) (by omega)
    have := never (A := 3) (B := 3) z.2.2.1 (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    unfold near; omega
  have rule (k) (hk : k < 8) (r) (hr : r < 8) := F.rule k hk r hr
  have mk (r) (hr : r < 8) : spell (planes W ⟨.cell, i, "ranks"⟩ [a, s, t, r]) 132 24 = mark (W.weights i) L r := by
    have H := H.update rank (i := r) inside
    have z := (hs _ H.ok).zero _ (.tail _ (.tail _ (.tail _ (.head _))))
    obtain ⟨q, -, q1, -, q2⟩ := R.ranks r hr
    values [ranks, H.token] at z
    have := abs_le.1 (abs_add_le' (abs_add_le' (rule 0 (by omega) r hr) (abs_mul_le (rule 1 (by omega) r hr) (q.abs_spell 66 12))) (abs_mul_le (rule 2 (by omega) r hr) (q.abs_spell 109 23)))
    have := q.spell 132 24
    rw [mark, ← q1, ← q2, sub_eq_zero.1 (zero_of_le z (by omega) (by omega))]
  intro r hr
  · have H := H.update rank (i := r) inside
    have z : Zero _ W _ := (hs _ H.ok).zero
    have q' := (R.ranks r hr).1; have q := (hs _ H.ok).bitsOf (.tail _ (.head _))
    have s1 := H.sum (W := W) expert (x := held i "powers" (tok B [expert])) (n := Z.e + 1) rfl fun k m H => by values [H.tok]; exact (R.powers k m).1
    have s2 := H.sum (W := W) rank (x := (ranks B i (.on [rank])).number 132 24) (n := 8) rfl fun k m H => by values [ranks, H.token]; exact mk k m
    have s3 : (if r < 2 then ∑ k ∈ range (8 - r), planes W ⟨.cell, i, "near"⟩ [a, s, t, r, r + k] 80 * spell (planes W ⟨.cell, i, "ranks"⟩ [a, s, t, r + k]) 109 23 else 0) = if r < 2 then _ else 0 :=
      if_ctx_congr .rfl (fun m => sum_congr rfl fun k hk => by have := mem_range.1 hk; rw [nr r m _ (by omega), (R.ranks _ (by omega)).2.2.2.2]) fun _ => rfl
    values [sharing, s1, s2] at z
    values [nears, ranks, parts, H.tok, H.token, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, s3, mk r hr] at z q
    have bt : |total (W.weights i) L r| ≤ 2 ^ 80 := (abs_add_le' (abs_add_le' (abs_add_le' (rule 3 (by omega) r hr) (abs_mul_le (rule 4 (by omega) r hr) (Sized.sum_le F.top fun k m => (R.powers k m).2)))
      (abs_mul_le (rule 5 (by omega) r hr) (abs_sum_le fun k m => mk k m ▸ (R.ranks k m).1.abs_spell 132 24))) (abs_mul_le (rule 6 (by omega) r hr) (B := 12 * 2 ^ 26) (by
        split_ifs
        · exact (abs_sum_le fun k m => abs_mul_le (A := 1) (by unfold near; split_ifs <;> simp) (R.powers _ (R.ranks _ (by omega)).2.1.1).2).trans (by omega)
        · simp))).trans (by norm_num)
    have z1 : prime ∣ total (W.weights i) L r - _ := z.2.2.2.2.1
    have := q.spell 16 56; have := q.spell 72 56; have := mk r hr ▸ q'.spell 132 24
    have := abs_le.1 (abs_mul_le (q.abs_spell 0 16) bt)
    rw [abs_le] at bt
    have z1 := sub_eq_zero.1 (zero_of_le z1 (by omega) (by omega))
    have z2 := zero_of_le (z1 ▸ z.2.2.2.2.2.1) (by omega) (by omega)
    rw [given, (floor_eq (q := spell _ 0 16) (r := spell _ 16 56) (by linarith) (by omega) (by omega)).1]
    exact ⟨rfl, q.abs_spell 0 16⟩
theorem val_features (F : Facts (W.weights 0) w) (H : Here B a s t e) {key forms} {n : ℕ → ℤ} (h : forms.val W e = codeFine.feature (n (e channel)) (e two)) :
    (features B i key forms).val W e = W ⟨.cell, i, key⟩ [a, s, t, e two, e channel] - codeFine.feature (input (W.weights 0) n (e channel)) (e two) := by
  have c : codeFine.feature (512 + 1024) 0 = 48 ∧ codeFine.feature (512 + 1024) 1 = 64 := by decide +kernel
  values [features, last, h, H.tok, input]
  obtain u | u : W.weights 0 _ [e channel] = 0 ∨ W.weights 0 _ [e channel] = 1 := F.last.1 _ ((H.ok channel).trans_lt F.ok.1); · simp [u]
  rw [u, if_pos rfl]; obtain v | v : e two = 0 ∨ e two = 1 := by have : e two ≤ 1 := H.ok two; omega
  all_goals rw [v]; simp only [c]; simp
theorem val_coded (H : Here B a s t e) {table first n} (hb : ∀ k < 11, planes W ⟨.cell, i, table⟩ [a, s, t, e channel] (first + k) = bit n k) : (Sized.coded B i table first).val W e = codeFine.feature n (e two) :=
  Code.val_rule fine_ok (Nat.lt_succ_of_le (H.ok two)) (by values [H.tok]; exact hb)
theorem features_forced (hW : Based D W) (F : Facts (W.weights 0) w) (H : Here B a s t e) {key forms} {n : ℕ → ℤ} (z : ∀ e, Ok e → prime ∣ (features B i key forms).val W e)
    (h : ∀ e, Here B a s t e → forms.val W e = codeFine.feature (n (e channel)) (e two)) : ∀ j < codeFine.length, ∀ c < Z.c + 1, W ⟨.cell, i, key⟩ [a, s, t, j, c] = codeFine.feature (input (W.weights 0) n c) j := fun j hj c hc => by
  have H := (H.update two (Nat.le_of_lt_succ hj)).update channel (Nat.le_of_lt_succ hc)
  have z := val_features F H (h _ H) ▸ z _ H.ok
  rw [update_self, update_other (by simp), update_self] at z
  exact eq_of_small z (hW.small ..) ((Code.abs_feature fine_ok _ hj).trans (by norm_num))
theorem abs_fine (z : Z.c < 8192) (n) {x} (h : ∀ j < 2, ∀ c < Z.c + 1, |x [j, c]| ≤ 128) : |line codeFine n x| ≤ 2 ^ 28 :=
  (abs_sum_le (n := 2) fun j m => Sized.sum_le z fun c m' => abs_mul_le (Code.abs_feature fine_ok _ m) (h j m c m')).trans (by norm_num)
theorem norms_ok (z : Z.c < 8192) (i) : (outer i).ok (Wide.most i) ∧ inner.ok (2 ^ 60) := by
  have k {N : Ints.Norm} {A} (h : Norm.ok N A) : Norm.ok { N with width := Z.c + 1 } A := decide_eq_true ⟨decide_eq_true ⟨Nat.succ_pos _, z, (of_decide_eq_true (of_decide_eq_true h).1).2.2⟩, (of_decide_eq_true h).2⟩
  exact ⟨k (by cases Z.aim <;> cases i <;> simp only [Aim.outer, Wide.outer, Wide.most, Nat.succ_ne_zero, if_true, if_false] <;> decide), k (by cases Z.aim <;> decide)⟩
theorem Facts.innerWords (F : Facts m w) : inner.Words w := have a := F.words ("inner_eps", 90) (by decide); have b := F.words ("inner_floor", 34) (by decide)
  ⟨⟨a.1, a.2.le.trans (by norm_num)⟩, fun _ => ⟨b.1, b.2.le.trans (by norm_num)⟩⟩
theorem words_off : (inner.words B i "middle" 0).as (swap i) = inner.words B i "middle" 0 :=
  Rules.as_off fun n m => swap_off (of_decide_eq_true (List.all_eq_true (p := fun n : Nm => n.key ≠ "inner" ∧ n.key ≠ "routed/inner").1 (by computes) n m))
theorem val_among {j mask n} {v : Var} (h : ∀ k < v.top + 1, W.weights j ("mask/" ++ mask ++ "*") [k] = if k < n then 1 else 0) (hn : n ≤ v.top + 1) (x) : (among j mask v x).val W e = ∑ k ∈ range n, x.val W (update e v k) := by
  rw [among, Ex.val_sum, sum_congr rfl fun g m => by values [h g (mem_range.1 m), ite_mul, one_mul, zero_mul]; rfl, ← sum_filter]
  exact sum_congr (by ext; simp; omega) fun _ _ => rfl
section
variable {code : ℕ → ℤ} (H : Here B a s t e)
include H
theorem router_val (h : ∀ c < Z.c + 1, W ⟨.cell, i, "inner/x"⟩ [a, s, t, c] = sixteenths (code c)) :
    (Ex.sum channel (inner.innerX B i * weight i "router" (each [expert, channel]))).val W e = ∑ c ∈ range (Z.c + 1), sixteenths (code c) * W.weights i "router" [e expert, c] :=
  H.sum channel rfl fun c hc H => by values [Norm.innerX, show inner.channel = channel from rfl, H.tok, h c hc]; simp
variable (F : Facts (W.weights 0) (W.weights i)) (h : ∀ r < 8, Hot W i "picks" a s t r 256 (ranked (W.weights i) (logit (W.weights i) code) r))
include F h
theorem val_routedSum {n : ℕ → ℤ} (f : ∀ j < codeFine.length, ∀ c < Z.c + 1, W ⟨.cell, i, "routed/features"⟩ [a, s, t, j, c] = codeFine.feature (n c) j) (key) :
    (routedSum B i key).val W e = line codeFine n fun k => W.weights i key (ranked (W.weights i) (logit (W.weights i) code) (e chosen) :: e group :: e member :: k) := by
  have q := h _ ((H.ok chosen).trans_lt F.ok.2.2.2.2.2); have := F.ok.2.2.2.2.1
  rw [routedSum, picks, Hot.pick (v := expert) ⟨ranked_lt .., fun l m => q.2 l (by simp at m; omega)⟩ H, lineOf, Sized.val_line (H.update expert (Nat.le_of_lt_succ (ranked_lt ..))) (by decide) (by simp) f]; simp
theorem val_routedOf (up : lit (W.weights i) "experts" = 1) (g : ∀ r < Z.k + 1, W ⟨.cell, i, "given"⟩ [a, s, t, r] = given (W.weights i) (logit (W.weights i) code) r ∧ ∀ u < Z.r + 1, ∀ j < 128,
    W ⟨.cell, i, "routed_h"⟩ [a, s, t, r, u, j] = hidden (W.weights 0) (W.weights i) "routed_" [ranked (W.weights i) (logit (W.weights i) code) r] (shared (W.weights i) code) u j) :
    (routedOf B i).val W e = routed (W.weights 0) (W.weights i) code (e channel) := by
  obtain ⟨-, -, m1, m2, m3⟩ := F.routed up; obtain ⟨-, -, z1, -, z2, z3⟩ := F.ok
  refine (val_among (v := rank) (mask := "wide/chosen") m1 z3 _).trans (sum_congr rfl fun r m => ?_)
  replace m := mem_range.1 m; have H := H.update rank (i := r) inside; have p := ranked_lt (W.weights i) (logit (W.weights i) code) r
  rw [Ex.val_mul, val_among (v := every) (mask := "wide_expert") m2 z2, sum_congr rfl fun k hk => by
    have H := H.update every (i := k) (by have := mem_range.1 hk; simp; omega)
    rw [Ex.val_mul, show (picks B i rank every).val W _ = planes W ⟨.cell, i, "picks"⟩ [a, s, t, r, k] 0 by values [picks, hot, H.tok, update_other (u := rank) (v := every) (by simp)]],
    sum_hot p (fun l _ => (h r (by omega)).2 l (by omega)), val_among (v := groups) (mask := "wide_group") m3 z1]
  refine congrArg₂ _ (by values [H.tok, (g r m).1]) (sum_congr rfl fun u hu => ?_)
  replace hu := mem_range.1 hu
  exact ((H.update every inside).update groups inside).sum member rfl fun j hj H => by values [H.tok]; simp [(g r m).2 u hu j hj]
end
/-- **The kind experts is forced.** -/
theorem routed_forced (hW : Based (data B) W) (F : Facts (W.weights 0) (W.weights i)) (up : lit (W.weights i) "experts" = 1) (h1 : (inner.words B i "middle" 0).Hold W) (h : (routing B i).Hold W) (H : Here B a s t e) {V : ℕ → ℤ}
    (hV : ∀ c < Z.c + 1, W ⟨.cell, i, "middle"⟩ [a, s, t, c] = V c ∧ |V c| ≤ 2 ^ 60) : ∀ e, Here B a s t e → let code := inner.code (W.weights i) V
    (Sized.coded B i "routed/inner" (inner.shift + 3)).val W e = codeFine.feature (code (e channel) / 8) (e two) ∧
    (routedOf B i).val W e = routed (W.weights 0) (W.weights i) code (e channel) ∧ |routed (W.weights 0) (W.weights i) code (e channel)| ≤ 2 ^ 87 + 2 ^ 85 := by
  have h' := h.of_all (.head _); have hr := h.of_all (.tail _ (.tail _ (.tail _ (.head _)))); have hs := h.of_all (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))); have h8 := h.of_all (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have R := F.routes; obtain ⟨z0, -, z1, -, z2, z3⟩ := id F.ok
  have hc := inner.inner_forced (W := W ∘ swap i) (V := V) (norms_ok z0 0).2 (by rw [swap_weights]; exact F.innerWords) H (fun e he => Rules.at_as.1 (by rw [words_off]; exact h1 e he))
    (fun e he => Rules.at_as.1 (h' e he)) (by rw [comp_apply, swap_off (by simp)]; exact hV)
  rw [swap_weights, swap_planes.1] at hc
  generalize inner.code (W.weights i) V = code at *
  have sh := (hr e H.ok).bitsOf (.tail _ (.head _))
  have v : _ = sigmoid.value share ((best B i).val W e) := Placed.value (c := sigmoidAt) sigmoid_ok sh (by decide) (by decide)
    (fun x m => (hr e H.ok).zero x (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ m))))))))) (f := share) (by decide)
  have v' := (Placed.abs_form (c := sigmoidAt) sh (by decide) (f := share) (n := 48) (by decide) le_rfl).trans (show _ ≤ 2 ^ 20 by decide)
  values [shares, H.tok] at v v'
  have inn (c) (m : c < Z.c + 1) := by
    have H := H.update inner.channel (i := c) (Nat.le_of_lt_succ m)
    have := inner.routed_forced (W := W ∘ swap i) (D := []) ⟨fun _ => hW.small _, nofun⟩ H (Rules.at_as.1 (h' _ H.ok)) (by values [shares, H.tok, swap_planes.2]; exact v') (code := code c) (by rw [update_self, swap_planes.1]; exact (hc c m).2)
    values [shares, H.tok, swap_planes.1, swap_planes.2, v, comp_apply, swap_off (n := ⟨.cell, i, "inner/x"⟩) (by simp)] at this
    exact this
  obtain ⟨bst, K⟩ := ranks_forced hW R (h.of_all (.tail _ (.head _))) hr H (L := logit (W.weights i) code) fun k m => by
    have H := H.update expert (i := k) inside
    have z := (hr _ H.ok).zero _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    values [router_val H fun c m => (inn c m).1.1, lines, tab, H.tok] at z
    have : |logit (W.weights i) code k| ≤ 2 ^ 47 := (abs_add_le' (Sized.sum_le z0 fun c hc => abs_mul_le (inn c hc).1.2 (R.router k m c hc)) ((abs_sub ..).trans (add_le_add (R.bias k m) le_rfl))).trans (by norm_num)
    exact ⟨eq_of_small z (hW.small ..) (this.trans (by norm_num)), this⟩
  have sh := sharing_forced R hs H K
  have f2 := features_forced hW F H (n := shared (W.weights i) code) (fun e he => (h8 e he).zero _ (.head _)) fun e H => val_coded H fun k hk => by rw [shared, ← bst]; exact (inn _ (Nat.lt_succ_of_le (H.ok channel))).2 k hk
  have hot r m := (K.ranks r m).2.1.2
  have hid (r) (hr : r < Z.k + 1) (u) (hu : u < Z.r + 1) (j) (hj : j < 128) : let y := hidden (W.weights 0) (W.weights i) "routed_" [ranked (W.weights i) (logit (W.weights i) code) r] (shared (W.weights i) code) u j
      W ⟨.cell, i, "routed_h"⟩ [a, s, t, r, u, j] = y ∧ |y| ≤ 144 * 2 ^ 28 + 1 := by
    obtain ⟨e, H, rfl, rfl, rfl⟩ : ∃ e, Here B a s t e ∧ e chosen = r ∧ e group = u ∧ e member = j := ⟨_, ((H.update chosen (i := r) inside).update group (i := u) inside).update member (i := j) inside, by simp⟩
    have z : Zero _ W _ := (h8 _ H.ok).zero
    have q := R.groups _ hu; have q' := q.2.2 _ (ranked_lt (W.weights i) (logit (W.weights i) code) (e chosen)) _ hj
    values [val_routedSum H F hot f2] at z
    have b := abs_fine z0 (input (W.weights 0) (shared (W.weights i) code)) (x := fun k => W.weights i "routed_up" (_ :: _ :: _ :: k)) fun f m c m' => ((q' c m').2 f m).2
    have := fired hW (h.of_all (.tail _ (.tail _ (.head _))) _ H.ok) z.2.1 ((abs_fine z0 _ fun f m c m' => ((q' c m').2 f m).1).trans (by norm_num))
      (eq_of_small z.2.2 (hW.small ..) (b.trans (by norm_num))) b (by norm_num) q.1 ((F.routed up).1 _ (Nat.le_of_lt_succ hu))
    rw [H.tok] at this; exact this
  intro e H; have m := Nat.lt_succ_of_le (H.ok channel)
  refine ⟨val_coded H fun k hk => by rw [(hc _ m).2]; exact Llama.code_bits (hc _ m).1 hk le_rfl, val_routedOf H F hot up fun r hr => ⟨?_, fun u hu j hj => (hid r hr u hu j hj).1⟩,
    (Sized.sum_le z3 fun r hr => abs_mul_le (sh r (by omega)).2 (Sized.sum_le z1 fun u hu => abs_sum_le fun j hj => abs_mul_le (abs_mul_le (R.groups u hu).2.1 (hid r hr u hu j hj).2)
      ((R.groups u hu).2.2 _ (ranked_lt ..) j hj _ m).1)).trans (by norm_num)⟩
  have H := H.update chosen (i := r) inside
  have z : Zero _ W _ := (hs _ H.ok).zero
  values [sharing, parts, H.tok, (sh r (by omega)).1] at z
  exact eq_of_small z.2.2.2.2.2.2 (hW.small ..) ((sh r (by omega)).2.trans (by norm_num))
end KL.Broad
