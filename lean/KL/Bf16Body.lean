-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Body.lean: the exact function's experts and layers are forced. -/
import KL.Bf16Attend
import KL.Bf16Gate
set_option exponentiation.threshold 900
namespace KL.Bf16
open Finset Function Spec Nemotron Dy
open Ints (Here)
variable {W L : World} {e : Env} {B : Batch} {Z : Frame} {a s t i : ℕ} {S : Starts} {w : Layer} {x : Dy}

theorem gated {c : Site} (h : (c.rules x).At L e) (m : c.entry ∈ entries) (k : c.entry.shape = .gate ∧ c.first + c.entry.width ≤ c.width) :
    c.value.val L e = silu (x.val L e) := have ok := (entries_ok _ m).1; have l := Site.loose ok k.2 h; (l.2.2.1 (by simp [Site.outs, k.1])).trans (l.1.gate k.1 ok)
theorem lowest {b : ℕ → ℤ} {n c : ℕ} {y : ℤ} (h : Bits b n) (hc : c < n) (z : spell b 0 n = 2 ^ c * (1 + 2 * y)) : b c = 1 ∧ ∀ k < c, b k = 0 := by
  have q (k) (m : k < n) : b k = bit (2 ^ c * (1 + 2 * y)) k := by rw [← z, ← h.bit_spell m, zero_add]
  refine ⟨by rw [q c hc, bit, Int.mul_ediv_cancel_left _ (two_pow_pos c).ne']; omega, fun k m => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt m
  rw [q k (by omega), bit, add_assoc, pow_add, mul_assoc, Int.mul_ediv_cancel_left _ (two_pow_pos k).ne', pow_succ', mul_assoc, Int.mul_emod_right]
/-- The words name one of the sigmoid's steps. -/
theorem step_picked (b : Beside (longData Z B) W L) (h : (routeWords B i).rules.Hold L) (he : Ok e) (one : ((routeWords B i).pick "route/ones").val L e = 1) :
    ∃ j < 1069, ∀ key (l : List ℤ), onSteps key l.toArray ∈ stepData → l.length = 1069 → ((routeWords B i).pick key).val L e = l.getD j 0 := by
  have bits := Words.bits h he (by simp [routeWords]) (by simp [routeWords])
  have pick (key) (l : Array ℤ) (m : onSteps key l ∈ stepData) (n : l.size = 1069) : ((routeWords B i).pick key).val L e = (∑ j ∈ range 1069, (routeWords B i).bit L e (2944 + j) * l.getD j 0 : ℤ) := by
    rw [Words.pick, Words.sum (by simp [routeWords]) (by simp [routeWords]), sum_congr rfl (g := fun k => (((routeWords B i).bit L e k * if 2944 ≤ k then l.getD (k - 2944) 0 else 0 : ℤ) : ℚ)) fun k hk => by
      have : k < 4864 := mem_range.1 hk
      simp [Nat.div_add_mod, show L ⟨.long, 0, key⟩ [k] = _ from b.data _ (List.mem_append_right _ m) [k] (by simp [onSteps]; omega), onSteps, -mul_ite],
      ← Int.cast_sum, show (routeWords B i).n * 32 = 2944 + 1069 + 851 from rfl, sum_range_add, sum_range_add, sum_eq_zero fun k m => by rw [if_neg (by simpa using m), mul_zero],
      sum_eq_zero (s := range 851) fun k _ => by rw [if_pos (by omega), Array.getD, dif_neg (by omega), mul_zero]]
    simp only [Nat.le_add_right, if_true, Nat.add_sub_cancel_left, zero_add, add_zero]
  rw [pick _ _ (.head _) Array.size_replicate, Int.cast_eq_one, sum_congr rfl fun j m => by rw [Array.getD, dif_pos (by simpa using m), Array.getInternal_eq_getElem, Array.getElem_replicate, mul_one]] at one
  obtain ⟨j, hj, hot⟩ := Bits.one_hot (fun k m => bits (2944 + k) (show _ < 4864 by omega)) one
  exact ⟨j, hj, fun key l m n => by rw [pick key _ m n, sum_hot hj hot]; simp⟩
theorem added_forced (C : Basis Z B W L i w) (hk : Z.hidden i = 0) (h : ∀ R ∈ expertRules Z B i ++ (expertPlates Z B i).map (·.loose), R.Hold L) {X : ℕ → ℚ} (hx : ∀ e, Here B a s t e → (middles Z B i).value.val L e = X (e Z.d))
    (e) (H : Here B a s t e) : (outputs Z B i).value.val L e = added Z w X (e Z.d) := by
  simp only [expertRules, expertPlates, List.map_cons, List.cons_append, List.nil_append, List.forall_mem_cons] at h
  obtain ⟨n, rw', ch, gp, out, z, pl, ro, -⟩ := h
  obtain ⟨d0, -, -, -, -, n0, -, e0, -⟩ := C.sizes
  have fa := norm_forced C.long d0 n H hx (by simpa using C.weights ("numbers2", each [number, piece]) (by simp [shapes, hk]))
  have n : ∀ e, _ → (normedMiddle Z B i).val L e = second Z w X _ := normed_forced C.long d0 n hx (C.weights ("numbers2", _) (by simp [shapes, each])) (C.weights ("gain2", _) (by simp [shapes, each]))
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
    rw [total_here H _ (Nat.sub_add_cancel e0) (f := fun k => if k = j then top - logit Z w X k else 0) fun k _ H => by reals [bs H, val_times C H n "router" (each [Z.expert]) (by simp [shapes, hk, each])]; simp [logit], sum_ite_eq'] at this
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
  have dn : (weights i "dense" [.num 0, .num 0]).val L e = w "dense" [0, 0] := by simpa [weights] using C.weights ("dense", each [number, piece]) (by simp [shapes, hk]) _ ok_zero
  obtain ⟨y5, y6, y7, y8, -⟩ := y
  reals [hb, dn, pk _ _ (.tail _ (.head _)) (by simp [stepStarts, len]), pk _ _ (.tail _ (.tail _ (.head _))) (by simp [stepStarts, len]), pk _ _ (.tail _ (.tail _ (.tail _ (.head _)))) (by simp [len])] at y5 y6 y7
  reals [routeWords, normWords, H.tok, sub_eq_zero] at y5 y6 y7 y8 r
  have u := Int.cast_nonneg (R := ℚ) r.2.1.1; have v := Int.cast_nonneg (R := ℚ) r.2.2.1.1
  have sh : L ⟨.long, i, "route" ++ "/" ++ "share"⟩ [a, s, t] = share Z w X * factor Z (w "numbers2") X * 2 ^ 281 := by rw [share, cs, sigmoid_eq hj (by linarith only [y5, u]) (by generalize List.getD _ j _ = q at y6 ⊢; linarith only [y6, v]), ← fa, y8, y7]; ring
  have rs {e} (H : Here B a s t e) (key) (m : (key, each [Z.expert, Z.d, Z.neuron]) ∈ (shapes Z i).filter (·.1 ≠ "sources") := by simp [shapes, hk]) : (routedEx Z B i key).val L e = routedSum Z w X key (e Z.neuron) :=
    total_here H _ (Nat.sub_add_cancel d0) fun d _ H => cs ▸ pick H (f := fun k => second Z w X d * share Z w X * w key [k, d, e Z.neuron]) fun k H => by
      reals [hx _ H, routeWords, H.tok, sh, C.weights _ m _ H.ok, C.weights ("gain2", each [Z.d]) (by simp [shapes, hk]) _ H.ok, second, normed]; simp; ring
  have ns {e} (H : Here B a s t e) : (neuronSite Z B i false).value.val L e = neuron Z w X (e Z.neuron) ∧ (neuronSite Z B i true).value.val L e = routed Z w X (e Z.neuron) := by
    have y := zeros (z e H.ok)
    simp only [List.forall_mem_cons, val_sub, sub_eq_zero, rs H "routed_gate", rs H "routed_up", val_times C H n "up" (each [Z.neuron]) (by simp [shapes, hk, each])] at y
    obtain ⟨-, -, -, -, -, -, -, -, y1, y2, y3, -⟩ := y
    rw [stored ((pl e H.ok).of_all (.tail _ (.head _))) (List.mem_of_getElem? (i := 7) rfl), stored ((ro e H.ok).of_all (.tail _ (.head _))) (List.mem_of_getElem? (i := 8) rfl), val_mul, val_mul,
      gated ((pl e H.ok).of_all (.head _)) (List.mem_of_getElem? (i := 5) rfl) ⟨rfl, show 0 + (gateEntry false).width ≤ 244 by decide⟩,
      gated ((ro e H.ok).of_all (.head _)) (List.mem_of_getElem? (i := 6) rfl) ⟨rfl, show 0 + (gateEntry true).width ≤ 252 by decide⟩, y1, y2, y3, val_times C H n "gate" (each [Z.neuron]) (by simp [shapes, hk, each]), vals_each]
    exact ⟨rfl, rfl⟩
  rw [stored (out e H.ok) (List.mem_of_getElem? (i := 4) rfl), val_add, val_add, hx e H, added, add_assoc, cs]
  refine congrArg₂ (fun x y => nearest (_ + (x + y))) (total_here H _ (Nat.sub_add_cancel n0) fun k _ H => by rw [val_mul, (ns H).1, C.weights ("down", each [Z.d, Z.neuron]) (by simp [shapes, hk]) _ H.ok]; simp)
    (pick H (f := fun k => ∑ n ∈ range Z.neurons, routed Z w X n * w "routed_down" [k, n, e Z.d]) fun k G => (total_here G _ (Nat.sub_add_cancel n0) fun n _ H => ?_).trans (mul_sum ..).symm)
  reals [(ns H).2, C.weights ("routed_down", each [Z.expert, Z.neuron, Z.d]) (by simp [shapes, hk]) _ H.ok, hot H, hot G]; simp; ring
theorem lone_sum (C : Basis Z B W L i w) (hk : Z.hidden i ≠ 0) (H : Here B a s t e) {f : ℕ → ℚ} (h : ∀ {e}, Here B a s t e → (loneNeuron Z B i).value.val L e = f (e (Z.wide i))) :
    (loneSum Z B i).val L e = line (Z.hidden i) f (w "down") [e Z.d] :=
  total_here H _ (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)) fun k _ H => by rw [val_mul, h H, C.weights ("down", each [Z.d, Z.wide i]) (by simp [shapes, hk]) _ H.ok]; simp
theorem lone_neuron (C : Basis Z B W L i w) (hk : Z.hidden i ≠ 0) (h : ∀ R ∈ (loneRules Z B i).take 3, R.Hold L) {X : ℕ → ℚ} (hx : ∀ e, Here B a s t e → (middles Z B i).value.val L e = X (e Z.d))
    (H : Here B a s t e) : (loneNeuron Z B i).value.val L e = neuron Z w X (e (Z.wide i)) := by
  simp only [loneRules, List.take, List.forall_mem_cons] at h
  obtain ⟨n, z, pl, -⟩ := h
  have n : ∀ e, _ → (normedMiddle Z B i).val L e = second Z w X _ := normed_forced C.long C.sizes.1 n hx (C.weights ("numbers2", _) (by simp [shapes, each])) (C.weights ("gain2", _) (by simp [shapes, each]))
  have y := zeros (z e H.ok) _ (.head _)
  rw [val_sub, sub_eq_zero, val_times C H n "up" (each [Z.wide i]) (by simp [shapes, hk, each])] at y
  rw [stored ((pl e H.ok).of_all (.tail _ (.head _))) (List.mem_of_getElem? (i := 7) rfl), val_mul, gated ((pl e H.ok).of_all (.head _)) (List.mem_of_getElem? (i := 5) rfl) ⟨rfl, show 0 + (gateEntry false).width ≤ 244 by decide⟩,
    y, val_times C H n "gate" (each [Z.wide i]) (by simp [shapes, hk, each]), vals_each]; rfl
/-- **The second block is forced**, with experts or without. -/
theorem second_forced (C : Basis Z B W L i w) (h : ∀ R ∈ secondRules Z B i, R.Hold L) {X : ℕ → ℚ} (hx : ∀ e, Here B a s t e → (middles Z B i).value.val L e = X (e Z.d))
    (e) (H : Here B a s t e) : (outputs Z B i).value.val L e = finished Z w X i (e Z.d) := by
  unfold secondRules at h; unfold finished; split_ifs at h ⊢ with k; · exact added_forced C k h hx e H
  rw [stored (h _ (List.mem_of_getElem? (i := 3) rfl) e H.ok) (List.mem_of_getElem? (i := 4) rfl), val_add, hx e H, lone_sum C k H (lone_neuron C k (fun R m => h R (List.mem_of_mem_take m)) hx)]; rfl
theorem spelled_out {D l} (b : Beside D W L) (h : (spelledOut i l).Hold L) : ∀ q ∈ l, ∀ e, Ok e → (weights i q.1 q.2).val L e = numbers W.weights i q.1 (vals e q.2) := fun q m e he => by
  rw [weights, val_long, (h e he).exact.limbs _ (List.mem_map_of_mem m), b.same _ (by simp)]; rfl
/-- **The body's rules force the function.** -/
theorem forces [Reach] (hZ : Z.ok B) (hB : B.tiled) : Forces Z B := by
  intro S W L u e n hA he based b h hn hu o ht
  obtain ⟨τ, hτ⟩ : ∃ τ, row B e = o + τ := Nat.exists_eq_add_of_le start_le
  rw [show row B e - o = τ by omega]
  have lay (i) (hi : i < Z.layers) {R} (m) := (h.of_all (.tail _ (.tail _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))).of_all (R := R) m
  have C (i) (hi : i < Z.layers) : Set Z B S W L i (numbers W.weights i) := ⟨⟨hB, based.mono (List.subset_append_left ..), ⟨based.mono (List.subset_append_right ..), hA⟩, b.same⟩, hZ, b, spelled_out b (lay i hi (.head _))⟩
  have all (i) : i ≤ Z.layers → ∀ r ≤ τ, ∀ e', Here B (e B.card) (e B.slot) (o + r) e' → (streamEx Z B i).val L e' = stream Z (numbers W.weights) (fun r => u (o + r)) i r (e' Z.d) := by
    induction i with
    | zero => exact fun _ r _ e' H => by reals [streamEx, H.tok]; exact hu _ (by omega) _ (by have := H.ok Z.d; have := hZ.1; simp at *; omega)
    | succ i ih =>
      exact fun hi r _ => second_forced (C i hi).toBasis (fun R m => lay i hi (List.mem_append_right _ m)) (middle_forced (C i hi)
        (fun R m => lay i hi (.tail _ (List.mem_append_left _ m))) (start_between (t := row B e) (by omega) (by omega)) fun r _ => ih (by omega) r (by omega))
  intro i hi
  have H : Here B (e B.card) (e B.slot) (o + τ) e := ⟨he, rfl, rfl, hτ⟩
  unfold probedEx probed; split_ifs with c
  · exact normed_forced b hZ.1 (lay i c (.tail _ (.head _))) (all i hi τ le_rfl) ((C i c).weights ("numbers1", _) (by simp [shapes, each])) ((C i c).weights ("gain1", _) (by simp [shapes, each])) e H
  · obtain rfl : i = Z.layers := by omega
    exact normed_forced b hZ.1 (h.of_all (.tail _ (.head _))) (all _ hi τ le_rfl) (spelled_out b (h.of_all (.head _)) _ (.head _)) (spelled_out b (h.of_all (.head _)) _ (.tail _ (.head _))) e H
end KL.Bf16
