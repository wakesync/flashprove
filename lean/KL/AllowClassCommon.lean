-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowClassCommon.lean: the common rules of a class, for any families, against their plain words. From an earlier text of ../lean-spec. -/
import KL.AllowClassMasks
import KL.AllowClassPositions
open KL KL.Spec Finset Function
open Conditions (IsMask AllowsEnds)
open Allow.ClassPositions (posRooms regular_fit regular_to Regular Tabled)
namespace Allow.ClassFormat
open Menu
set_option maxRecDepth 20000
attribute [local instance] Depth.reach
theorem two {a b : ℕ} {l : List ℕ} (h : List.Forall₂ (· < ·) l [a, b]) : ∃ x y, l = [x, y] ∧ x < a ∧ y < b := by
  match l, h with | [x, y], .cons p (.cons q .nil) => exact ⟨x, y, rfl, p, q⟩
variable [Depth] {fs : List Family} {w : Tensors} {W : World} {F : Family} {d n : ℕ}
theorem line_lt {u} : u ≤ Menu.line.top ↔ u < tokens := by have := tokens_le; simp only [Menu.line]; omega
theorem mem_masks {m} : m ∈ masks fs ↔ m = Menu.wide ∨ m = Menu.bytes ∨ ∃ j ≤ layers, ∃ G ∈ fs, m ∈ G.masks j := by simp only [masks, List.mem_cons, List.mem_flatMap, List.mem_range, Nat.lt_succ_iff]
/-- What the ends ask beyond the body. -/
def Ends (w : Tensors) : Prop := w 0 "head/unused" [0] = 0 ∧ ∀ u < tokens, ∀ c < 8192, w 0 "embedding/lines" [u, c] ∈ Set.Icc (-2 ^ 22 - 32896) (2 ^ 22 + 32639)
variable (p : Plain fs)
include p
theorem Plain.numbers : numbers = [("wide", 8), ("half_root", 7), ("turn", 14), ("head_cap", 44), ("gain", 7)] := by simp [Menu.numbers, p.flat]
theorem Plain.masks : ∀ m ∈ masks fs, m.ok := List.all_eq_true.1 (of_decide_eq_true p.ok).1
theorem Plain.one {F G} (f : F ∈ fs) (g : G ∈ fs) (h : G.name = F.name) : G = F := List.inj_on_of_nodup_map p.names g f h
theorem forward (h : (common fs).Passes [] w) (E : Ends w) : ∃ F, Common fs w F (depth w) (width w) := by
  obtain ⟨F, C⟩ := chosen p.ok h
  obtain ⟨W, ⟨small, -⟩, rfl, h⟩ := h
  have z (a m e he) := (h.of_all (.head _) e he).zero a m; have r (a m e he) := (h.of_all (.head _) e he).within a m
  simp only [both, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.forall_mem_flatMap, List.mem_range] at z
  obtain ⟨⟨⟨⟨-, -, -, z3, -⟩, ⟨z4, -⟩, -, l1, l2, l3, -⟩, z6⟩, -⟩ := z
  have run (m) (k : m ∈ masks fs) := gives (p.masks m k) small (List.forall_mem_cons.2 ⟨z4 m k, z6 m k⟩)
  have T := C.tidy _ C.mem
  have wd := run Menu.wide (.head _); have by' := run Menu.bytes (.tail _ (.head _))
  have bl : Menu.bytes.live W.weights = F.head.length := card_run (of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true p.ok).2.2.2 _ C.mem)).1.2.1.1 fun j hj => by
    rw [show W.weights Menu.bytes.layer Menu.bytes.name.key [j] = _ from C.bytes j (Nat.le_of_lt_succ hj)]; simp
  refine ⟨F, C.mem, fun G g => ?_, ⟨?_, C.deep.1, C.skip⟩, ⟨T.width.2, wd⟩, bl ▸ by', ⟨p.numbers ▸ T.words, T.roots⟩, fun u hu c hc => ⟨E.2 u hu c hc, fun far => ?_⟩,
    fun l hl => ?_, fun u hu j hj c hc far => ?_, E.1, fun u hu => ?_, C.logit.trans_eq (by norm_num [Menu.logit])⟩
  · have TG := C.tidy _ g
    refine ⟨fun i hi m k => ⟨_, run m (mem_masks.2 (.inr (.inr ⟨i, hi, G, g, k⟩)))⟩, fun i hi y => ?_, fun i hi y => ?_, TG.parts, TG.needs⟩
    · obtain rfl := p.one C.mem g y.1; exact (C.deep.2 i hi).trans (if_pos y.2)
    rcases C.others G g with rfl | off; · exact (C.deep.2 i hi).trans (if_neg fun x => y ⟨rfl, x⟩)
    exact (TG.lead i hi).resolve_right fun x => by omega
  · have a := C.skip 0 layers_le.1; have b : W.weights 1 skips [0] = 0 := eq_of_small (by simpa [word, World.weights] using z3 _ ok_zero) (small ..) (by simp)
    rw [zero_add, b] at a; split_ifs at a <;> omega
  · have := l1 _ ((ok_zero.update (v := Menu.line) (line_lt.2 hu)).update (v := channel) (i := c) (by show c ≤ 8191; omega))
    have x : W ⟨.weight, 0, "mask/d0*"⟩ [c] = 0 := (wd.2.2 c hc).1.trans (if_neg (not_lt.2 far))
    exact eq_of_small (by simpa [lines, Mask.on, Mask.name, Menu.wide, Menu.line, channel, x, World.weights] using this) (small ..) (by simp)
  · obtain ⟨u, c, rfl, hu, hc⟩ := two hl
    have := r _ (.head _) _ ((ok_zero.update (v := Menu.line) (line_lt.2 hu)).update (v := inputs) (i := c) (by show c ≤ 3 * 8192 - 1; omega))
    simp [Menu.line, inputs] at this; simp only [World.weights]; omega
  · have e := ((ok_zero.update (v := Menu.line) (line_lt.2 hu)).update (v := channel) (i := c) (by show c ≤ 8191; omega)).update (v := Menu.byte) (i := j) (by show j ≤ 2; omega)
    refine eq_of_small ?_ (small ..) (by simp)
    rcases far with far | far
    · have x : W ⟨.weight, 0, "mask/d0*"⟩ [c] = 0 := (wd.2.2 c hc).1.trans (if_neg (not_lt.2 far))
      simpa [lines, Mask.on, Mask.name, Menu.wide, Menu.line, Menu.byte, channel, x, World.weights] using l2 _ e
    · have x : W ⟨.weight, 0, "mask/head_byte*"⟩ [j] = 0 := (by'.2.2 j hj).1.trans (if_neg (by omega))
      simpa [lines, Mask.on, Mask.name, Menu.bytes, Menu.line, Menu.byte, channel, x, World.weights] using l3 _ e
  · have s := (C.lines u (line_lt.2 hu)).1; rw [show inputs.top + 1 = 3 * 8192 by simp] at s
    exact ⟨by simpa [World.weights] using r _ (.tail _ (.head _)) _ (ok_zero.update (line_lt.2 hu)), s⟩
omit p in
theorem Common.lead (A : Common fs w F d n) {G} (g : G ∈ fs) {i} (hi : i ≤ layers) : G.on i w (G.lead i) = if G.name = F.name ∧ i ≤ d then 1 else 0 := by
  split; exacts [(A.set G g).lit i hi ‹_›, (A.set G g).dark i hi ‹_›]
omit p in
theorem Common.family (A : Common fs w F d n) {G} (g : G ∈ fs) : G.on 0 w "family" = if G.name = F.name then 1 else 0 := by simpa [Family.lead] using A.lead g (Nat.zero_le _)
theorem Common.own (A : Common fs w F d n) (f : Family → ℤ) : own fs w f = f F := by
  rw [Menu.own, List.map_congr_left (g := fun G => if G.name = F.name then f F else 0) fun G g => by
    rw [A.family g]; split_ifs with e; exacts [by rw [p.one A.mem g e, one_mul], zero_mul _]]
  have := List.count_eq_one_of_mem p.names (List.mem_map_of_mem A.mem); rw [List.count, List.countP_map, List.countP_eq_length_filter] at this
  rw [List.sum_map_ite]; simp only [comp_def, beq_eq_decide] at this; simp [this]
omit p [Depth] in
theorem total_free {l : List Ex} (h : ∀ a ∈ l, a.free = [] ∧ ∀ x ∈ a.names, x.kind = .weight) : (Ex.total l).free = [] ∧ ∀ x ∈ (Ex.total l).names, x.kind = .weight := by
  unfold Ex.total; induction l with | nil => exact ⟨rfl, nofun⟩ | cons a l ih => ?_
  have := ih fun b m => h b (.tail _ m); have k := h a (.head _)
  exact ⟨(congrArg₂ (· ++ ·) k.1 this.1 :), List.forall_mem_append.2 ⟨k.2, this.2⟩⟩
omit p [Depth] in
theorem reads_names : ∀ {a : Ex}, a.reads [] [] → ∀ x ∈ a.names, x.kind = .weight
  | .num _, _ | .tie .., _ => nofun
  | .leaf .., h => List.forall_mem_singleton.2 (by simpa [Ex.reads, seen] using h)
  | .add .., h | .mul .., h => have h := Bool.and_eq_true_iff.1 h; List.forall_mem_append.2 ⟨reads_names h.1, reads_names h.2⟩
  | .sum _ a, h => reads_names (a := a) h
omit p [Depth] in
theorem turns_ok [r : Reach] : let qs := turnRooms "" [Llama.cA] ++ turnRooms "wide/" broadPairs
    (["menu/wide", "menu/half_root", "menu/lines", "menu/logit"] ++ qs.map (·.key)).Nodup ∧ ∀ q ∈ qs, q.a.free ⊆ q.axes ∧ ∀ x ∈ q.a.names, x.kind = .weight := by
  obtain ⟨_ | _⟩ := r <;> decide +kernel
theorem rooms_ok (f : Bool) : let qs := rooms fs ++ if f then posRooms else []
    (qs.map (·.key)).Nodup ∧ ∀ q ∈ qs, q.a.free ⊆ q.axes ∧ ∀ x ∈ q.a.names, x.kind = .weight := by
  have s : (if f then posRooms else []).Sublist (turnRooms "" [Llama.cA] ++ turnRooms "wide/" broadPairs) := by
    unfold posRooms; split_ifs <;> simp
  have t : (byFamily fs (·.squares)).free = [] ∧ ∀ x ∈ (byFamily fs (·.squares)).names, x.kind = .weight := total_free (List.forall_mem_map.2 fun G g =>
    ⟨(p.squares G g).1, List.forall_mem_cons.2 ⟨rfl, reads_names (of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true p.ok).2.2.2 _ g)).1.2.2⟩⟩)
  refine ⟨by rw [List.map_append]; exact turns_ok.1.sublist ((s.map _).append_left _), List.forall_mem_append.2 ⟨?_, fun q m => turns_ok.2 q (s.subset m)⟩⟩
  refine List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_cons.2 ⟨by decide +kernel, List.forall_mem_cons.2 ⟨⟨?_, show ∀ x ∈ [_, _, _, _], _ by decide +kernel⟩, List.forall_mem_singleton.2 ⟨?_, ?_⟩⟩⟩⟩
  · show [Menu.line] ++ ([Menu.line, inputs, Menu.line, inputs].filter (· ≠ inputs)) ⊆ [Menu.line]; simp [List.filter_cons]; split <;> simp
  · exact fun _ (m : _ ∈ (byFamily fs (·.squares)).free) => nomatch t.1 ▸ m
  exact List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, t.2⟩⟩⟩
theorem rooms_fit (A : Common fs w F d n) : ∀ q ∈ rooms fs, ∀ e, Ok e → 0 ≤ q.a.val (ofWeights w) e ∧ q.a.val (ofWeights w) e < 128 ^ q.limbs := by
  have own := A.own p; have s0 := (p.squares F A.mem).2 w A.width.2.runs
  obtain ⟨⟨nums, r1, r2⟩, -, -, -, -, tok, lg⟩ := A.ends
  simp only [List.forall_mem_cons, String.reduceAppend] at nums r1 r2 tok lg
  obtain ⟨a1, a2, -, a4, a5, -⟩ := nums
  have en := (of_gives (W := ofWeights w) (m := Menu.wide) (p.masks _ (.head _)) A.width.2).2.2
  have wv (k e) : (word 0 k).val (ofWeights w) e = w 0 k [0] := rfl
  simp only [rooms, Ints.atMost, List.forall_mem_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_one, Ex.val_ofNat, Ex.val_num, en, val_byFamily, wv, String.reduceAppend, show (ofWeights w).weights = w from rfl, own]
  refine ⟨fun _ _ => ⟨by nlinarith, by norm_num at a1 ⊢; nlinarith⟩, fun _ _ => ⟨by nlinarith, by norm_num at a2 ⊢; nlinarith⟩, fun e he => ?_, fun e _ => ?_, nofun⟩
  · obtain ⟨⟨u0, u1⟩, s⟩ := tok (e Menu.line) (line_lt.1 (he _))
    have v : (Ex.sum inputs (lines "head/lines" [inputs] * lines "head/lines" [inputs])).val (ofWeights w) e = ∑ c ∈ range (3 * 8192), w 0 "head/lines" [e Menu.line, c] ^ 2 := by
      rw [Ex.val_sum]; exact sum_congr (congrArg range (by simp)) fun c _ => by simp [lines, ofWeights, sq, Menu.line, inputs]
    have s0 : 0 ≤ ∑ c ∈ range (3 * 8192), w 0 "head/lines" [e Menu.line, c] ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [v]; generalize ∑ c ∈ range (3 * 8192), w 0 "head/lines" [e Menu.line, c] ^ 2 = S at s s0
    simp only [Ex.val_leaf, vals_cons, vals_nil, Ix.val_one, ofWeights]
    exact ⟨by linarith, by norm_num at a4 ⊢; nlinarith [mul_nonneg a4.1 u0]⟩
  · rw [Ex.val_free (e' := fun _ => 0) _ (by simp [(p.squares F A.mem).1])]
    have := mul_nonneg (mul_nonneg (mul_self_nonneg (w 0 "model/gain" [0])) a4.1) s0
    rw [sq] at lg; generalize w 0 "model/gain" [0] * w 0 "model/gain" [0] * w 0 "model/head_cap" [0] * _ = x at *
    norm_num [Menu.logit] at lg ⊢; omega
theorem zeros (A : Common fs W.weights F d n) {e} (he : Ok e) : ∀ a ∈ [byFamily fs (fun _ => 1) - 1, bytes.on - byFamily fs fun F => .upTo F.head.length fun j => .tie (var byte) (num j), 1 - wide.raw (.num 0), word 1 skips] ++ both fs ++ (masks fs).flatMap (·.rules) ++ (List.range layers).flatMap (layerOnce fs), a.val W e = 0 := by
  have own := A.own p; have mok := p.masks
  obtain ⟨-, emb, -, past, -⟩ := A.ends; obtain ⟨m0, -, skip⟩ := A.deep; obtain ⟨n0, wd⟩ := A.width
  have whole (G) (g : G ∈ fs) (i) (hi : i < layers) : G.on (i + 1) W.weights G.whole = G.on 0 W.weights "family" * if i < d then 1 else 0 := by
    rw [A.family g, show G.whole = G.lead (i + 1) from rfl, A.lead g hi]; by_cases c : G.name = F.name <;> simp [c]
  have bit (G) (g : G ∈ fs) (i) (hi : i < layers) (k) (mk : k ∈ G.whole :: G.parts.flatMap (·.2)) : G.on (i + 1) W.weights k = 0 ∨ G.on (i + 1) W.weights k = 1 := by
    rcases List.mem_cons.1 mk with rfl | mk
    · rw [whole G g i hi, A.family g]; split_ifs <;> simp
    · obtain ⟨a, x, y⟩ := List.mem_flatMap.1 mk; exact ((A.set G g).parts i hi a x).2 k y
  have all (x) (mx : x ∈ masks fs) : ∃ n, Gives W.weights x n := by
    rcases mem_masks.1 mx with rfl | rfl | ⟨j, hj, G, g, mx⟩; exacts [⟨_, wd⟩, ⟨_, A.bytes⟩, (A.set G g).masks j hj x mx]
  have WD := of_gives (m := Menu.wide) (mok _ (.head _)) wd; have BY := of_gives (m := Menu.bytes) (mok _ (.tail _ (.head _))) A.bytes
  have sw (F : Family) (i k) : (F.switch i k).val W e = F.on i W.weights k := rfl
  have sk (i) (hi : i < layers) : (word (i + 1) skips).val W e = if i < d then 0 else 1 := skip i hi
  have hu : e Menu.line < tokens := line_lt.1 (he _)
  have hc : e channel < 8192 := Nat.lt_succ_of_le (he _); have hb : e Menu.byte < 3 := Nat.lt_succ_of_le (he _)
  have hd : (lines "head/lines" [Menu.byte, channel]).val W e = W.weights 0 "head/lines" [e Menu.line, 8192 * e Menu.byte + e channel] := by simp [lines, World.weights]
  simp only [both, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.forall_mem_flatMap, List.mem_range, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨fun x mx => ?_, fun i hi k mk => ?_⟩, fun i hi G g q mq => ?_, ?_, ?_, ?_⟩, fun x mx => ?_⟩, fun i hi => ?_⟩
  · rw [Ex.val_sub, val_byFamily, own]; simp
  · rw [Ex.val_sub, val_byFamily, own, (BY.1 e he).1]; by_cases c : e Menu.byte < F.head.length <;> simp [Menu.bytes, c]
  · rw [Ex.val_sub, WD.2.1, if_pos n0]; simp
  · exact (sk 0 layers_le.1).trans (if_pos m0)
  · obtain ⟨n, h⟩ := all x mx; simp only [bitRule, Ex.val_sub, Ex.val_mul, ((of_gives (mok x mx) h).1 e he).1]; split <;> simp
  · suffices W.weights i k [0] = 0 ∨ W.weights i k [0] = 1 by
      simp only [World.weights] at this; rcases this with a | a <;> simp [bitRule, show e Menu.unit = 0 from Nat.le_zero.1 (he _), a]
    obtain _ | i := i
    · obtain ⟨G, g, rfl⟩ := List.mem_map.1 (by simpa only [switches, if_true] using mk : k ∈ fs.map _)
      have := A.family g; unfold Family.on at this; rw [this]; split <;> simp
    · rw [switches, if_neg (by omega)] at mk
      rcases List.mem_cons.1 mk with rfl | mk
      · rw [show W.weights _ skips _ = _ from skip i (by omega)]; split <;> simp
      · obtain ⟨G, g, mk⟩ := List.mem_flatMap.1 mk; obtain ⟨k', mk', rfl⟩ := List.mem_map.1 mk
        exact bit G g i (by omega) k' mk'
  · obtain ⟨a, ma, mq⟩ := List.mem_flatMap.1 mq; obtain ⟨k, mk, rfl⟩ := List.mem_map.1 mq
    obtain ⟨s, b⟩ := (A.set G g).parts i hi a ma
    simp only [Family.partOf, Ex.val_sub, Ex.val_mul, sw]
    rcases bit G g i hi a.1 (p.kinds G g _ (List.mem_append_left _ (List.mem_map_of_mem ma))) with x | x
    · rw [(sum_bits b).2.1 (s.symm.trans x) k mk]; simp
    · rw [x]; simp
  · rw [Ex.val_sub, Ex.val_mul, (WD.1 e he).1]; split; · simp
    have := (emb _ hu _ hc).2 (not_lt.1 ‹_›); simpa [lines, World.weights] using this
  · rw [Ex.val_sub, Ex.val_mul, (WD.1 e he).1, hd]; split; · simp
    rw [past _ hu _ hb _ hc (.inl (not_lt.1 ‹_›))]; simp
  · rw [Ex.val_sub, Ex.val_mul, (BY.1 e he).1, hd]; split; · simp
    rw [past _ hu _ hb _ hc (.inr (not_lt.1 ‹_›))]; simp
  · obtain ⟨n, h⟩ := all x mx; exact ((of_gives (mok x mx) h).1 e he).2
  simp only [layerOnce, List.forall_mem_cons, List.cons_append, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, List.mem_ite_nil_right, List.mem_singleton, and_imp, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_total,
    List.map_map, comp_def, sw, Ex.val_one]
  refine ⟨?_, ?_, fun G g => ?_⟩
  · rw [List.map_congr_left (g := fun F => F.on 0 W.weights "family" * (if i < d then 1 else 0)) fun G g => whole G g i hi]
    have := own fun _ => if i < d then 1 else 0; rw [Menu.own] at this; rw [this, sk i hi]; split <;> simp
  · rintro _ h rfl; simp only [Ex.val_mul, Ex.val_sub, Ex.val_one, sk i hi, sk (i + 1) h]; split_ifs <;> omega
  refine ⟨?_, fun a ma => sub_eq_zero.2 ((A.set G g).parts i hi a ma).1, fun q mq => ?_⟩
  · rw [whole G g i hi, A.family g]; split_ifs <;> simp
  rcases bit G g i hi _ (p.kinds G g _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map_of_mem mq⟩))) with x | x; · rw [x, zero_mul]
  have mm : q.2 ∈ masks fs := of_decide_eq_true (List.all_eq_true.1 ((of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true p.ok).2.2.2 _ g)).2.2.1 i hi) q mq)
  obtain ⟨k, h⟩ := all _ mm
  rw [(of_gives (mok _ mm) h).2.1, if_pos (h.live ▸ (A.set G g).needs i hi q mq x)]; simp
theorem backward (small : ∀ i k l, 2 * |w i k l| < prime) (A : Common fs w F d n) (reg : Depth.fixed → Regular w) : (common fs).Passes [] w := by
  have k := rooms_ok p Depth.fixed
  obtain ⟨W, B, same', R⟩ := more_rooms (D := []) (W := ofWeights w) (qs := fun _ => rooms fs ++ if Depth.fixed then posRooms else []) (n := 1) ⟨fun _ _ => small .., nofun⟩ nofun
    (fun _ _ => ⟨k.1, List.Subset.refl _, fun q m => ⟨(k.2 q m).1, fun x y z => by simp [(k.2 q m).2 x y] at z⟩⟩) fun _ _ => List.forall_mem_append.2 ⟨rooms_fit p A, by split_ifs with f; exacts [regular_fit (W := ofWeights w) (reg f), nofun]⟩
  obtain rfl : W.weights = w := funext₂ fun i k => same' ⟨.weight, i, k⟩ (by simp [Keyed])
  refine ⟨W, B, rfl, .all (List.forall_mem_cons.2 ⟨fun e he => ⟨fun a m => by rw [zeros p A he a m]; exact dvd_zero _, nofun, ?_⟩, List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun q m => R 0 one_pos q (List.mem_append_left _ m), List.forall_mem_singleton.2 ?_⟩⟩)⟩
  · obtain ⟨⟨num, -⟩, -, bits, -, -, tok, -⟩ := A.ends
    have hu : e Menu.line < tokens := line_lt.1 (he _)
    simp only [List.forall_mem_cons, List.forall_mem_map, vals_cons, vals_nil, Ix.val_one]
    refine ⟨?_, (tok _ hu).1, fun q mq => ?_⟩
    · have := bits [e Menu.line, e inputs] (.cons hu (.cons (by have : e inputs ≤ 3 * 8192 - 1 := he _; omega) .nil)); simp only [World.weights] at this; omega
    · rw [show e Menu.unit = 0 from Nat.le_zero.1 (he _)]; exact (num q (p.numbers ▸ mq)).imp_right Int.le_sub_one_of_lt
  by_cases f : Depth.fixed; · exact regular_to f (reg f) fun q m => R 0 one_pos q (List.mem_append_right _ (by rwa [if_pos f]))
  rw [positions, if_neg f]; exact fun _ _ => ⟨nofun, nofun, nofun⟩
omit p in
theorem ends_iff (flat : Depth.plus = false) : (model fs ⟨8, 1, 32, false⟩).Format w ↔ (body fs).Format w ∧ ∀ u < tokens, ((0 ≤ w 0 "head/unused" [u] ∧ w 0 "head/unused" [u] ≤ 1) ∧ (u = 0 → w 0 "head/unused" [u] = 0)) ∧
    (∀ c < 8192, w 0 "embedding/lines" [u, c] ∈ Set.Icc (-2 ^ 22 - 32896) (2 ^ 22 + 32639)) ∧ ∀ c < 3 * 8192, -2 ^ 14 ≤ w 0 "head/lines" [u, c] ∧ w 0 "head/lines" [u, c] ≤ 2 ^ 14 - 1 ∧ 0 ≤ w 0 "model/gain" [0] ∧ w 0 "model/gain" [0] ≤ 127 := by
  set M := Menu.model fs ⟨8, 1, 32, false⟩
  have ch : M.channels = 8192 := by show 8191 + 1 = 8192; norm_num
  have n : M.inputs = 3 * 8192 := by show 3 * 8192 - 1 + 1 = 3 * 8192; norm_num
  have c : M.cap w = 0 := if_neg (show ¬Depth.plus = true by simp [flat])
  unfold Ends.Model.Format; rw [ch, n, c]
  refine and_congr_right' (forall₂_congr fun u (hu : u < tokens) => and_congr ⟨fun x => ⟨x.1 rfl, fun y => x.2.1 rfl (.inl y)⟩, fun x => ⟨fun _ => x.1, fun _ y => x.2 (y.resolve_right hu.not_ge), fun y => (hu.not_ge (y rfl)).elim⟩⟩ (and_congr ?_ ?_))
  · exact forall₂_congr fun _ _ => show -((2 ^ 22 + 128 * 257 : ℕ) : ℤ) ≤ _ ∧ _ ≤ (2 ^ 22 + 127 * 257 : ℤ) ↔ _ ≤ _ ∧ _ ≤ _ by norm_num
  exact forall₂_congr fun _ _ => and_congr_right' (and_congr_right' (and_iff_left ⟨le_rfl, zero_le_one⟩))
theorem Common.chosen (A : Common fs w F d n) (h : (common fs).Passes [] w) : Chosen fs w F := by
  obtain ⟨G, C⟩ := Menu.chosen p.ok h
  exact (C.others F A.mem).resolve_right (by simp [A.family A.mem]) ▸ C
theorem format_of (small : ∀ i k l, 2 * |w i k l| < prime) (A : Common fs w F d n) (r : Depth.fixed → Regular w) (b : ∀ G ∈ fs, G.Tidy w → G.Format w) : (model fs ⟨8, 1, 32, false⟩).Format w := by
  have a := backward p small A r
  refine (ends_iff p.flat).2 ⟨⟨a, fun G g => b G g ((A.chosen p a).tidy G g)⟩, fun u hu => ?_⟩
  obtain ⟨⟨num, -⟩, emb, bits, -, u0, tok, -⟩ := A.ends
  refine ⟨⟨(tok u hu).1, (· ▸ u0)⟩, fun c hc => (emb u hu c hc).1, fun c hc => ?_⟩
  have x := bits [u, c] (.cons hu (.cons hc .nil)); have g : 0 ≤ w 0 "model/gain" [0] ∧ w 0 "model/gain" [0] < 2 ^ 7 := num ("gain", 7) (by simp)
  omega
/-- For the family that the weights choose. -/
theorem common_of (h : (model fs ⟨8, 1, 32, false⟩).Format w) (C : Chosen fs w F) : Common fs w F (depth w) (width w) ∧ (Depth.fixed → Tabled w → Regular w) := by
  obtain ⟨⟨a, -⟩, E⟩ := (ends_iff p.flat).1 h
  obtain ⟨G, A⟩ := forward p a ⟨(E 0 tokens_le.1).1.2 rfl, fun u hu => (E u hu).2.1⟩
  refine ⟨(C.others G A.mem).resolve_right (by simp [A.family A.mem]) ▸ A, fun f T => ?_⟩
  obtain ⟨W, ⟨s, -⟩, rfl, k⟩ := a
  exact Allow.ClassPositions.regular_of f s (k.of_all (.tail _ (List.mem_append_right _ (.head _)))) T
end Allow.ClassFormat
