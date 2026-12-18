-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixGated.lean: the gated neurons' update is forced, and their tables can be filled. After Bf16Body and Bf16FillExperts. -/
import KL.MixRules
set_option exponentiation.threshold 900
namespace KL.Bf16.Mix
open Finset Function Spec Nemotron Dy
open Ints (Here atKey later_names)
open Nemotron.Axis (keyspan tile)
variable {W L : World} {e : Env} {B : Batch} {Z : Frame} {a s t i : ℕ} {S : Starts} {w : Layer} {x : Dy}
theorem gated_forced (lone : Z.hidden i = 0) (C : Basis Z B W L i w) (h : ∀ R ∈ gatedRules Z B i, R.Hold L) {X : ℕ → ℚ} (hx : ∀ e, Here B a s t e → (middles Z B i).value.val L e = X (e Z.d))
    (e) (H : Here B a s t e) : (gatedEx Z B i).val L e = gatedSum Z w X (e Z.d) := by
  simp only [gatedRules, List.eraseIdx, expertRules, expertPlates, List.map_cons, List.cons_append, List.nil_append, List.forall_mem_cons] at h
  obtain ⟨n, rw', ch, gp, z, pl, ro, -⟩ := h
  obtain ⟨d0, -, -, -, -, n0, -, e0, -⟩ := C.sizes
  have fa := norm_forced C.long d0 n H hx (by simpa using C.weights ("numbers2", each [number, piece]) (by simp [shapes, lone]))
  have n : ∀ e, _ → (normedMiddle Z B i).val L e = second Z w X _ := normed_forced C.long d0 n hx (C.weights ("numbers2", _) (by simp [shapes, lone, each])) (C.weights ("gain2", _) (by simp [shapes, lone, each]))
  have seats : Z.experts ≤ Z.seat.top + 1 := by simp; omega
  have hot {e} (H : Here B a s t e) : ((choice Z B i).plane 0).val L e = L ⟨.cell, i, "chosen"⟩ [0, a, s, t, e Z.expert] := by simp [choice, Cell.bits, H.card, H.slot, H.row]
  have y := zeros (z e H.ok)
  simp only [List.forall_mem_cons] at y
  obtain ⟨y1, y2, y3, y4, y⟩ := y
  rw [val_sub, total_here H _ (Nat.sub_add_cancel e0) (f := fun k => L ⟨.cell, i, "chosen"⟩ [0, a, s, t, k]) (fun k _ H => by reals [hot H]), Dy.val_one, sub_eq_zero] at y3
  obtain ⟨c, hc, one⟩ := Bits.one_hot (n := Z.experts) (b := fun k => L ⟨.cell, i, "chosen"⟩ [0, a, s, t, k]) (fun k m => by
    have H := H.update Z.expert (i := k) (by simp; omega); simpa [choice, Cell.bits, H.card, H.slot, H.row, -update_other, -row_update] using (ch _ H.ok).plain.bits _ (.head _) 0 one_pos) (by exact_mod_cast y3)
  have pick {e} (H : Here B a s t e) {y : Dy} {f : ℕ → ℚ} (h : ∀ k, Here B a s t (update e Z.expert k) → y.val L (update e Z.expert k) = ((choice Z B i).plane 0).val L (update e Z.expert k) * f k) :
      (Dy.sum Z.expert y).val L e = f c := (total_here H _ (Nat.sub_add_cancel e0) (f := fun k => if k = c then f k else 0) fun k m H => by rw [h k H, hot H, update_self, one k m]; simp).trans (by simp [hc])
  have bs {e'} (H' : Here B a s t e') : (best B i).val L e' = (best B i).val L e := by reals [best, routeWords, H.tok, H'.tok]
  generalize hb : (best B i).val L e = top at bs
  have gap (j) (m : j < Z.seat.top + 1) : let g := if j < Z.experts then top - logit Z w X j else 0; 0 ≤ g ∧ ((gaps Z B i).form marginEntry.zero).val L (update e Z.seat j) = if g = 0 then 1 else 0 := by
    have H := H.update Z.seat (Nat.le_of_lt_succ m); have ok : (gaps Z B i).entry.ok := (entries_ok marginEntry (by simp [entries])).1
    have := (Site.loose ok le_rfl (gp _ H.ok)).1.sign rfl ok
    rw [total_here H _ (Nat.sub_add_cancel e0) (f := fun k => if k = j then top - logit Z w X k else 0) fun k _ H => by reals [bs H, val_times C H n "router" (each [Z.expert]) (by simp [shapes, lone, each])]; simp [logit], sum_ite_eq'] at this
    simp only [mem_range, Site.val_form] at this ⊢; exact this
  rw [val_sub, pick H (f := (2 ^ ·)) fun k H => by rw [val_mul, val_power C.long H.ok (by simp [longData]), update_self, val_whole], sub_eq_zero] at y2
  rw [val_sub, val_mul, ← y2, total_here H _ rfl (f := fun j => 2 ^ j * ((gaps Z B i).form marginEntry.zero).val L (update e Z.seat (0 + j))) (fun j _ H => by
    rw [val_mul, val_power C.long H.ok (by simp [longData]), update_self, val_whole, mul_comm, zero_add]), sub_eq_zero] at y1
  reals [H.tok] at y1
  obtain ⟨l1, l2⟩ := lowest (b := fun j => ((gaps Z B i).form marginEntry.zero).val L (update e Z.seat j)) (fun j m => by simp only [(gap j m).2]; omega) (hc.trans_le seats) (by exact_mod_cast y1)
  have le (k) (m : k < Z.experts) : logit Z w X k ≤ top := by have := (gap k (by omega)).1; rwa [if_pos m, sub_nonneg] at this
  obtain rfl : top = logit Z w X c := by simpa [(gap c (by omega)).2, hc, sub_eq_zero, -Site.val_form] using l1
  have cs : chosen Z w X = c := (List.findIdx_eq (by simpa)).2 ⟨by simpa using le, fun j m => by
    have := l2 j m; simp only [(gap j (by omega)).2, if_pos (m.trans hc), sub_eq_zero, ite_eq_right_iff, one_ne_zero] at this
    simpa using ⟨c, hc, (le j (by omega)).lt_of_ne' this⟩⟩
  obtain ⟨j, hj, pk⟩ := step_picked C.long rw' H.ok (by simpa [sub_eq_zero] using y4)
  have len := steps_sorted.1
  have r := Words.range rw' H.ok (by simp [routeWords]) (by simp [routeWords]) C.long words_in.2.2
  have dn : (weights i "dense" [.num 0, .num 0]).val L e = w "dense" [0, 0] := by simpa [weights] using C.weights ("dense", each [number, piece]) (by simp [shapes, lone]) _ ok_zero
  obtain ⟨y5, y6, y7, y8, -⟩ := y
  reals [hb, dn, pk _ _ (.tail _ (.head _)) (by simp [stepStarts, len]), pk _ _ (.tail _ (.tail _ (.head _))) (by simp [stepStarts, len]), pk _ _ (.tail _ (.tail _ (.tail _ (.head _)))) (by simp [len])] at y5 y6 y7
  reals [routeWords, normWords, H.tok, sub_eq_zero] at y5 y6 y7 y8 r
  have u := Int.cast_nonneg (R := ℚ) r.2.1.1; have v := Int.cast_nonneg (R := ℚ) r.2.2.1.1
  have sh : L ⟨.long, i, "route" ++ "/" ++ "share"⟩ [a, s, t] = share Z w X * factor Z (w "numbers2") X * 2 ^ 281 := by rw [share, cs, sigmoid_eq hj (by linarith only [y5, u]) (by generalize List.getD _ j _ = q at y6 ⊢; linarith only [y6, v]), ← fa, y8, y7]; ring
  have rs {e} (H : Here B a s t e) (key) (m : (key, each [Z.expert, Z.d, Z.neuron]) ∈ (shapes Z i).filter (·.1 ≠ "sources") := by simp [shapes, lone]) : (routedEx Z B i key).val L e = routedSum Z w X key (e Z.neuron) :=
    total_here H _ (Nat.sub_add_cancel d0) fun d _ H => cs ▸ pick H (f := fun k => second Z w X d * share Z w X * w key [k, d, e Z.neuron]) fun k H => by
      reals [hx _ H, routeWords, H.tok, sh, C.weights _ m _ H.ok, C.weights ("gain2", each [Z.d]) (by simp [shapes, lone]) _ H.ok, second, normed]; simp; ring
  have ns {e} (H : Here B a s t e) : (neuronSite Z B i false).value.val L e = neuron Z w X (e Z.neuron) ∧ (neuronSite Z B i true).value.val L e = routed Z w X (e Z.neuron) := by
    have y := zeros (z e H.ok)
    simp only [List.forall_mem_cons, val_sub, sub_eq_zero, rs H "routed_gate", rs H "routed_up", val_times C H n "up" (each [Z.neuron]) (by simp [shapes, lone, each])] at y
    obtain ⟨-, -, -, -, -, -, -, -, y1, y2, y3, -⟩ := y
    rw [stored ((pl e H.ok).of_all (.tail _ (.head _))) (List.mem_of_getElem? (i := 7) rfl), stored ((ro e H.ok).of_all (.tail _ (.head _))) (List.mem_of_getElem? (i := 8) rfl), val_mul, val_mul,
      gated ((pl e H.ok).of_all (.head _)) (List.mem_of_getElem? (i := 5) rfl) ⟨rfl, show 0 + (gateEntry false).width ≤ 244 by decide⟩,
      gated ((ro e H.ok).of_all (.head _)) (List.mem_of_getElem? (i := 6) rfl) ⟨rfl, show 0 + (gateEntry true).width ≤ 252 by decide⟩, y1, y2, y3, val_times C H n "gate" (each [Z.neuron]) (by simp [shapes, lone, each]), vals_each]
    exact ⟨rfl, rfl⟩
  rw [gatedEx, val_add, gatedSum, cs]
  refine congrArg₂ (· + ·) (total_here H _ (Nat.sub_add_cancel n0) fun k _ H => by rw [val_mul, (ns H).1, C.weights ("down", each [Z.d, Z.neuron]) (by simp [shapes, lone]) _ H.ok]; simp)
    (pick H (f := fun k => ∑ n ∈ range Z.neurons, routed Z w X n * w "routed_down" [k, n, e Z.d]) fun k G => (total_here G _ (Nat.sub_add_cancel n0) fun n _ H => ?_).trans (mul_sum ..).symm)
  reals [(ns H).2, C.weights ("routed_down", each [Z.expert, Z.neuron, Z.d]) (by simp [shapes, lone]) _ H.ok, hot H, hot G]; simp; ring
theorem gated_tags : Plan.gatedTags = normTags "norm2" ++ ((routeWords ⟨0, 0, 0, false⟩ 0).tags ++ ([(.cell, "chosen")] ++ (codedTags marginEntry "gaps" "margin" ++
  ([(.long, "ups/distance")] ++ ([(.long, "routed_ups/distance")] ++ ([(.long, "routed_neurons/routed_gate/sum")] ++
  ((plateTags "neurons" ++ (siteTags (gateEntry false) "neurons" "gate" ++ siteTags (neuronEntry false) "neurons" "neuron")) ++
   (plateTags "routed_neurons" ++ (siteTags (gateEntry true) "routed_neurons" "routed_gate" ++ siteTags (neuronEntry true) "routed_neurons" "routed_neuron"))))))))) := by decide +kernel
theorem gated_fill (lone : Z.hidden i = 0) (hZ : Z.ok B) (hw : Plain Z w) (hd : Switched w) {X : ℕ → ℕ → ℕ → ℕ → ℚ} (hX : ∀ a s t d, Short (X a s t d)) : FillAt i Plan.gatedTags fun L => ∀ W, Basis Z B W L i w →
    (∀ a s t e, Here B a s t e → (middles Z B i).value.val L e = X a s t (e Z.d)) → ∀ R ∈ gatedRules Z B i ++ gatedMore Z B i, R.Hold L := by
  let Y (l : List ℕ) := X (l.getD 0 0) (l.getD 1 0) (l.getD 2 0); let N (l key) := line Z.width (second Z w (Y l)) (w key) [l.getD 3 0]; let M (l key) := routedSum Z w (Y l) key (l.getD 3 0)
  choose j f1 f2 f3 f4 f5 f6 hf using fun l : List ℕ => route_is hZ hw (X := Y l) (hX _ _ _) hd
  rw [gated_tags]
  refine ((norm_fill (B := B) (i := i) ⟨hZ.1, hZ.2.1⟩ "norm2" "numbers2" hw.norms.2 hX).and (((routeWords B i).fill (fun l => [(832, f1 l), (832, f2 l), (832, f3 l), (448, f4 l * f5 l), (1152, 2 ^ j l), (256, f4 l), (256, 2 ^ chosen Z w (Y l)), (256, f6 l)])
    (by simp [routeWords]) (by simp [routeWords])).and ((FillAt.table "chosen" (b := fun l _ => if l.getD 3 0 = chosen Z w (Y l) then 1 else 0) fun _ _ => by split_ifs <;> simp).and
    ((coded_fill (ixs := tok B [Z.seat]) (List.mem_of_getElem? (i := 9) rfl) fun l => gap Z w (Y l) (l.getD 3 0)).and
    ((long_fill _ 547 (N · "up")).and ((long_fill _ 680 (M · "routed_up")).and ((long_fill _ 680 (M · "routed_gate")).and
    ((double_fill (ixs := tok B [Z.neuron]) (List.mem_of_getElem? (i := 5) rfl) (List.mem_of_getElem? (i := 7) rfl) (N · "gate") (fun l => silu (N l "gate") * N l "up") (n := 146) (w := 244)).and
     (double_fill (ixs := tok B [Z.neuron]) (List.mem_of_getElem? (i := 6) rfl) (List.mem_of_getElem? (i := 8) rfl) (M · "routed_gate") (fun l => silu (M l "routed_gate") * M l "routed_up") (n := 150) (w := 252)))))))))).imp
    fun L ⟨n, ⟨bt, fd, rw'⟩, ch, gp, u1, u2, u3, pl, ro⟩ W C hx R m e he => ?_
  replace n := n W _ C.long (C.weights ("numbers2", _) (by simp [shapes, lone, each])) hx
  obtain ⟨a, s, t, H⟩ : ∃ a s t, Here B a s t e := ⟨_, _, _, here he⟩
  replace hx := hx a s t; replace hf := hf [a, s, t]; replace fd := fd [a, s, t]; replace bt := bt e
  have T {e} (H : Here B a s t e) (v) : vals e (tok B [v]) = [a, s, t, e v] := H.tok _
  obtain ⟨d0, -, -, -, -, n0, n1, e0, e1, -⟩ := id hZ
  have fa := norm_forced C.long d0 n H hx (by simpa using C.weights ("numbers2", each [number, piece]) (by simp [shapes, lone]))
  have nm : ∀ e, _ → (normedMiddle Z B i).val L e = second Z w (X a s t) _ := normed_forced C.long d0 n hx (C.weights ("numbers2", _) (by simp [shapes, lone, each])) (C.weights ("gain2", _) (by simp [shapes, lone, each]))
  have hc := (chosen_is (w := w) (X := X a s t) e0).1
  have hot {e} (H : Here B a s t e) : ((choice Z B i).plane 0).val L e = if e Z.expert = chosen Z w (X a s t) then 1 else 0 := (congrFun (ch _ e) 0).trans (by rw [T H]; rfl)
  have pick {e} (H : Here B a s t e) {y : Dy} {f : ℕ → ℚ} (h : ∀ k, Here B a s t (update e Z.expert k) → y.val L (update e Z.expert k) = ((choice Z B i).plane 0).val L (update e Z.expert k) * f k) :
      (Dy.sum Z.expert y).val L e = f (chosen Z w (X a s t)) := (total_here H _ (Nat.sub_add_cancel e0) (f := fun k => if k = chosen Z w (X a s t) then f k else 0) fun k m H => by rw [h k H, hot H, update_self]; simp).trans (by simp [hc])
  rw [show vals e (routeWords B i).ixs = [a, s, t] from H.tok []] at bt; rw [← bt] at fd
  have sp := spells_pack _ 0 fun k => (congrFun bt _).trans (by rw [zero_add])
  rw [show Y [a, s, t] = X a s t from rfl] at hf sp
  generalize j _ = j, f1 _ = f1, f2 _ = f2, f3 _ = f3, f4 _ = f4, f5 _ = f5, f6 _ = f6 at hf sp
  obtain ⟨⟨hj, r1, r2, r3, r4, r5, r6⟩, q1, q2, q3, q4, q5, q6, q7⟩ := hf
  simp only [Spells, Nat.reduceAdd] at sp
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, -⟩ := sp
  have pk (key) (l : Array ℤ) (m : onSteps key l ∈ stepData) (n : l.size = 1069) : ((routeWords B i).pick key).val L e = l.getD j 0 := by
    rw [pick_val C.long key l m n, sum_hot hj fun k m => by
      rw [Bits.bit_spell (b := (routeWords B i).bit L e) (w := 4096) (n := 1152) (fun _ _ => bt ▸ pack_bit ..) (by omega), s5 (by positivity) (pow_lt_pow_right₀ one_lt_two (by omega)), bit]
      rcases lt_trichotomy k j with c | rfl | c
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt c; rw [if_neg (by omega), add_assoc, pow_add, Int.mul_ediv_cancel_left _ (two_pow_pos k).ne', pow_succ, Int.mul_emod_left]
      · simp
      · rw [if_neg c.ne', Int.ediv_eq_zero_of_lt (by positivity) (pow_lt_pow_right₀ one_lt_two c)]; rfl]
  generalize (routeWords B i).bit L e = p at *
  simp only [routeWords, List.forall_mem_cons, Nat.reduceMul, s1 r1.1 r1.2, s2 r2.1 r2.2, s3 r3.1 r3.2, s4 r5.1 r5.2, s6 r4.1 (by omega), s7 (by positivity) (pow_lt_pow_right₀ one_lt_two (by omega)), s8 r6.1 r6.2] at fd
  have bs {e} (H : Here B a s t e) : (best B i).val L e = logit Z w (X a s t) (chosen Z w (X a s t)) := by reals [best, routeWords, H.tok, fd, ← q1]; ring
  have gv {e} (H : Here B a s t e) : (Dy.sum Z.expert (Ex.tie (var Z.expert) (var Z.seat) * (best B i - times Z i (normedMiddle Z B i) "router" (each [Z.expert])))).val L e = gap Z w (X a s t) (e Z.seat) := by
    rw [total_here H _ (Nat.sub_add_cancel e0) (f := fun k => if k = e Z.seat then logit Z w (X a s t) (chosen Z w (X a s t)) - logit Z w (X a s t) k else 0) fun k _ H => by
      reals [bs H, val_times C H nm "router" (each [Z.expert]) (by simp [shapes, lone, each])]; simp [logit], sum_ite_eq']; simp [gap]
  replace gp {e} (H : Here B a s t e) := gp e _ (show 0 + max (max (0 + 547) 0) 547 ≤ 547 by omega) ((gv H).trans (by rw [T H]; rfl)) (gap_fits hZ hw (hX _ _ _) _)
  have rs {e} (H : Here B a s t e) (key) (m : (key, each [Z.expert, Z.d, Z.neuron]) ∈ (shapes Z i).filter (·.1 ≠ "sources") := by simp [shapes, lone]) : (routedEx Z B i key).val L e = routedSum Z w (X a s t) key (e Z.neuron) :=
    total_here H _ (Nat.sub_add_cancel d0) fun d _ H => pick H (f := fun k => second Z w (X a s t) d * share Z w (X a s t) * w key [k, d, e Z.neuron]) fun k H => by
      reals [hx _ H, routeWords, H.tok, fd, q5, q6, C.weights _ m _ H.ok, C.weights ("gain2", each [Z.d]) (by simp [shapes, lone]) _ H.ok, second, normed]; simp; ring
  have up {e} (H : Here B a s t e) : let l := vals e (tok B [Z.neuron]); (ups Z B i false).val L e = N l "up" ∧ (ups Z B i true).val L e = M l "routed_up" ∧ ((gateSite Z B i true).part "sum" 680).val L e = M l "routed_gate" :=
    ⟨u1 _ ((second_le hZ hw (hX _ _ _) ..).1), u2 _ ((routed_le hZ hw (hX _ _ _) hd ..).1), u3 _ ((routed_le hZ hw (hX _ _ _) hd ..).1)⟩
  have fit (r) {x y : ℚ} (hy : |y| ≤ 2 ^ 270) : (gateEntry r).Fits y ∧ (neuronEntry r).Fits (silu x * y) := by
    have := mul_le (silu_le x) hy; cases r <;> exact ⟨⟨hy.trans (show _ ≤ 2 ^ (270 : ℤ) by norm_num), by rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)⟩, this.trans (show _ ≤ 2 ^ (404 : ℤ) by norm_num), by rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)⟩
  have g1 {e} (H : Here B a s t e) : _ = N (vals e (tok B [Z.neuron])) "gate" := (val_times C H nm "gate" (each [Z.neuron]) (by simp [shapes, lone, each])).trans (by rw [T H, vals_each]; rfl)
  replace pl {e} (H : Here B a s t e) := pl e _ (le_refl 547) (g1 H) ((fit _ (x := 0) (second_le hZ hw (hX _ _ _) ..).2).1)
  replace ro {e} (H : Here B a s t e) := ro e _ (le_refl 680) (up H).2.2 ((fit _ (x := 0) (routed_le hZ hw (hX _ _ _) hd ..).2).1)
  have v1 {e} (H : Here B a s t e) : ((gateSite Z B i false).value * ups Z B i false).val L e = silu (N (vals e (tok B [Z.neuron])) "gate") * N (vals e (tok B [Z.neuron])) "up" := by
    rw [val_mul, gated (c := gateSite Z B i false) (pl H).1.1 (List.mem_of_getElem? (i := 5) rfl) ⟨rfl, show 0 + (gateEntry false).width ≤ 244 by decide⟩, g1 H, (up H).1]
  have v2 {e} (H : Here B a s t e) : ((gateSite Z B i true).value * ups Z B i true).val L e = silu (M (vals e (tok B [Z.neuron])) "routed_gate") * M (vals e (tok B [Z.neuron])) "routed_up" := by
    rw [val_mul, gated (c := gateSite Z B i true) (ro H).1.1 (List.mem_of_getElem? (i := 6) rfl) ⟨rfl, show 0 + (gateEntry true).width ≤ 252 by decide⟩, (up H).2.2, (up H).2.1]
  have pl' {e} (H : Here B a s t e) := (pl H).2 _ (le_refl 727) (v1 H) ((fit _ (second_le hZ hw (hX _ _ _) ..).2).2)
  have ro' {e} (H : Here B a s t e) := (ro H).2 _ (le_refl 860) (v2 H) ((fit _ (routed_le hZ hw (hX _ _ _) hd ..).2).2)
  have ns {e} (H : Here B a s t e) : (neuronSite Z B i false).value.val L e = neuron Z w (X a s t) (e Z.neuron) ∧ (neuronSite Z B i true).value.val L e = routed Z w (X a s t) (e Z.neuron) :=
    ⟨(stored (pl' H).1 (List.mem_of_getElem? (i := 7) rfl)).trans (by rw [v1 H, T H]; rfl), (stored (ro' H).1 (List.mem_of_getElem? (i := 8) rfl)).trans (by rw [v2 H, T H]; rfl)⟩
  revert R
  simp only [gatedRules, gatedMore, List.eraseIdx, expertRules, expertPlates, expertMore, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.forall_mem_cons, List.flatMap_cons, List.flatMap_nil]
  refine ⟨n e he, rw' _ W C.long words_in.2.2 e he, ⟨⟨nofun, List.forall_mem_singleton.2 fun k _ => by rw [show (choice Z B i, 1).1.bits L e = _ from ch _ e]; dsimp only; omega, nofun⟩, nofun, nofun, nofun⟩, (gp H).1, exactly_of ?_,
    both_of (pl H).1.1 (pl' H).1, both_of (ro H).1.1 (ro' H).1, both_of (pl H).1.2.1 (pl' H).2.1, both_of (ro H).1.2.1 (ro' H).2.1, Site.hashed_of (gp H).2,
    (pl H).1.tights, (pl' H).tights, (ro H).1.tights, (ro' H).tights, nofun⟩
  have len := steps_sorted.1; have u := up H
  have dn : (weights i "dense" [.num 0, .num 0]).val L e = w "dense" [0, 0] := by simpa [weights] using C.weights ("dense", each [number, piece]) (by simp [shapes, lone]) _ ok_zero
  have y1 : (Dy.sum Z.seat ((gaps Z B i).form marginEntry.zero * power Z.seat)).val L e = (2 ^ chosen Z w (X a s t) * (1 + 2 * f6) : ℤ) := by
    rw [← q7, spell, Int.cast_sum]
    refine total_here H _ rfl fun k _ H => ?_
    have ok : (gaps Z B i).entry.ok := (entries_ok marginEntry (by simp [entries])).1
    rw [val_mul, val_power C.long H.ok (by simp [longData]), val_whole, Site.val_form, show marginEntry.zero.val _ = _ from ((Site.loose ok le_rfl (gp H).1).1.sign rfl ok).2, gv H]; simp
  have y2 := pick H (y := (choice Z B i).plane 0 * power Z.expert) (f := (2 ^ ·)) fun k H => by rw [val_mul, val_power C.long H.ok (by simp [longData]), update_self, val_whole]
  have y3 := pick H (y := (choice Z B i).plane 0) (f := fun _ => 1) fun k H => by simp
  rw [T H] at u
  reals [y1, y2, y3, bs H, dn, u, pk _ _ (.head _) Array.size_replicate, pk _ _ (.tail _ (.head _)) (by simp [stepStarts, len]), pk _ _ (.tail _ (.tail _ (.head _))) (by simp [stepStarts, len]),
    pk _ _ (.tail _ (.tail _ (.tail _ (.head _)))) (by simp [len]), rs H "routed_gate", rs H "routed_up", val_times C H nm "up" (each [Z.neuron]) (by simp [shapes, lone, each]), vals_each]
  reals [routeWords, normWords, H.tok, fd, Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD, ← q4]
  exact ⟨by push_cast; ring, by push_cast; ring, by ring, by simp [hj], by linear_combination -q2, by linear_combination -q3, by ring, by rw [Int.cast_mul]; linear_combination (-2 ^ 148 * f4 : ℚ) * (fa.trans q6), sub_self _, sub_self _, sub_self _, nofun⟩
end KL.Bf16.Mix
