-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachIntsSizes.lean: the rules on the rooms are those at a model's sizes, and what the further one-time rules give (after MenuIntsSizes and MenuIntsPass). -/
import KL.ReachInts
set_option linter.unusedSectionVars false
namespace KL.Reach
open Spec KL.Ints Nemotron
variable {s : Var → Var} {t : Cell}
theorem to_number (a n) : (t.number a n).to s = (t.to s).number a n := t.to_form ..
theorem to_sum (v) (a : Ex) : (Ex.sum v a).to s = .sum (s v) (a.to s) := rfl
theorem own_to {a b : Tab} (h : a.to s = b) : a.own.to s = b.own := congrArg Tab.own h
theorem to_plane (k) : (t.plane k).to s = (t.to s).plane k := rfl
theorem to_weighed (J) : (weighed J t).to s = weighed J (t.to s) := Ex.to_upTo ..
theorem to_atTop (J p) : (atTop J p t).to s = atTop J p (t.to s) := to_number ..
theorem to_tops (h : ∀ n, s ⟨n, 93⟩ = ⟨n, 93⟩) (J x p a b d) : (topsZero J x p t a b d).map (.to s) = topsZero J x p (t.to s) (a.to s) (b.to s) (d.to s) := by
  simp only [topsZero, List.map_cons, List.map_nil, Ex.to_sub, to_atTop, to_number, to_plane, Ex.to_upTo, Every.Device.oneOf, Ex.to, Ix.to, h]; rfl
theorem to_seen (h : ∀ n, s ⟨n, 93⟩ = ⟨n, 93⟩) (J x p a b d g) : (topsSeen J x p t a b d g).map (.to s) = topsSeen J x p (t.to s) (a.to s) (b.to s) (d.to s) (g.to s) := by
  simp only [topsSeen, List.map_cons, List.map_nil, Ex.to_sub, to_atTop, to_number, to_plane, Ex.to_upTo, Every.Device.oneOf, Ex.to, Ix.to, h]; rfl
theorem to_gathered [Deal] (h : s room.card = room.card ∧ s room.slot = room.slot) (up own f) : (gathered up own f).to s = gathered (up.to s) (own.to s) fun l => (f l).to s := by
  simp only [gathered, Ex.to_add, Ex.to_mul]; congr 2; unfold Ex.total
  induction List.range Deal.pieces <;> simp_all [Ex.to, given, asking, each, Ix.to]; rfl
end KL.Reach
namespace KL.Reach.Int
open Finset Function Spec KL.Ints Nemotron Sized
open Llama (Dial pA cA)
open Menu (Family layers wide Mask)
open Ten (Soft)
attribute [local instance] Reach.far
variable {c : Cells} [Deal] {i : ℕ} {W : World} {w : Tensors}
omit [Deal] in
theorem soft_to {A : Soft} (h : A = near c ∨ A = apart c) (s t) : (A.argument t).to s = A.argument (t.to s) ∧ (A.entry t).map (.to s) = A.entry (t.to s) ∧ (marks A t).to s = marks A (t.to s) ∧
    ∀ sto : String → Ex, (beside A t sto).map (.to s) = beside A (t.to s) fun k => (sto k).to s := by
  have k G := cells_to (s := s) c G t
  rcases h with rfl | rfl <;> exact ⟨(k _).1, (k _).2.2.2, rfl, fun _ => by simp only [beside, List.map_cons, List.map_nil, Ex.to_sub, Ex.to_mul]; exact congrArg₂ (fun a b => [_ - a, _ - b, _]) (k _).2.1 (k _).2.2.1⟩
theorem natural (Z : Shape) (i) : let s ms := (beneath ms 0).sized (Z.top Z.n)
    ((@tables c rooms i _).map (·.to (s (Sized.whole i))) = tables c i ∧ (@layer c rooms i _).to (s (Sized.whole i)) = layer c i) ∧ (@farTables c rooms i _).map (·.to (s farMasks)) = farTables c i ∧ (@farAll c rooms _ i).to (s farMasks) = farAll c i := by
  intro s
  have a := soft_to (c := c) (.inl rfl); have b := soft_to (c := c) (.inr rfl)
  have far (l) : (@farTable c rooms i l).to (s farMasks) = farTable c i l := by simp only [farTable, tab, Tab.to, Rules.to, List.map_cons, Ex.to_sub, b]; computes
  refine ⟨?_, by simp only [farTables, List.map_map, comp_def, far], ?_⟩; swap
  · simp only [farAll, Rules.to_all, List.map_map, comp_def, farRules, List.map_cons, fun l => own_to (far l)]
    simp only [segment, Rules.to, List.map_append, to_tops (s := s farMasks) fun _ => rfl, b, Ex.sums_cons, Ex.sums_nil, to_sum]; computes
  obtain _ | i := i; · constructor <;> computes
  have near' : (@nearTable c rooms (i + 1)).to (s (Sized.whole (i + 1))) = nearTable c (i + 1) := by simp only [nearTable, tab, Tab.to, Rules.to, List.map_cons, List.map_append, Ex.to_sub, a]; computes
  have out : (@outputTable rooms _ (i + 1)).to (s (Sized.whole (i + 1))) = outputTable (i + 1) := by simp only [outputTable, tab, Tab.to, Rules.to, List.map_cons, Ex.to_sub, Ex.to_add, Ex.to_mul, to_number]; computes
  have att : (@attends c rooms _ (i + 1)).to (s (Sized.whole (i + 1))) = attends c (i + 1) := by
    simp only [attends, Rules.to_all, List.map_cons, own_to near', own_to out]
    generalize (nearTable c _).own = x, (outputTable _).own = y
    simp only [nearRules, inPart, rowRules, joinedOf, Rules.to, List.map_append, List.map_cons, to_seen (s := s (Sized.whole (i + 1))) fun _ => rfl, a, Ex.sums_cons, Ex.sums_nil, Ex.to_sub, Ex.to_add, Ex.to_mul, to_sum,
      to_gathered (s := s (Sized.whole (i + 1))) ⟨rfl, rfl⟩, to_number, to_atTop, to_weighed]; computes
  simp only [tables, layer, i.succ_ne_zero, if_false, Rules.to_all, List.map_cons, near', out, att]
  generalize nearTable c _ = x, outputTable _ = y, attends c _ = z
  cases i <;> constructor <;> computes
omit [Deal] in
theorem natural_heat (Z : Shape) (i) : let s := (Sized.under (Sized.whole i) 0).sized (Z.top Z.n)
    (switched i (awake i) (@heatRooms rooms i)).to s = switched i (awake i) (heatRooms i) ∧ (@heatRooms rooms i).map (.to s) = heatRooms i := by cases i <;> constructor <;> computes
variable [Menu.Depth]
attribute [local irreducible] Mask.live
theorem tidy_old (T : (family c).Tidy w) : (@Sized.family _ (dial c) _).Tidy w := ⟨T.1, T.2, T.3, fun i hi q m => T.4 i hi q (List.mem_append_left [_] m), T.5, T.6, T.7⟩
theorem format_old (f : (family c).Format w) : (@Sized.family _ (dial c) _).Format w := let ⟨W, a, b, h⟩ := f; ⟨W, a, b, h.of_all (.head _)⟩
theorem far_is (T : (family c).Tidy w) (hi : i ≤ layers) (h0 : i ≠ 0) : w i "mask/ints/far" [0] = (if isFar (w i) then 1 else 0) ∧ (isFar (w i) → (family c).on i w "block" = 1) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h0
  have := T.parts i hi _ (.tail _ (.head _)); have a := this.2 _ (.head _); have b : w (i + 1) "mask/ints/far" [0] = 0 ∨ w (i + 1) "mask/ints/far" [0] = 1 := this.2 _ (.tail _ (.head _)); have l := T.lead _ hi
  have x : (family c).on (i + 1) w "block" = (family c).on (i + 1) w "near" + (family c).on (i + 1) w "far" := by simpa using this.1
  change _ = _ + w (i + 1) "mask/ints/far" [0] at x
  simp only [isFar, decide_eq_true_eq]; change _ = 0 ∨ (family c).on (i + 1) w "block" = 1 ∧ _ at l; change (family c).on (i + 1) w "block" = 0 ∨ _ at l
  exact ⟨by split_ifs <;> omega, by omega⟩
theorem far_lives (T : (family c).Tidy W.weights) (hi : i ≤ layers) (h0 : i ≠ 0) (up : (family c).on i W.weights "block" = 1) (g) : (beneath farMasks g).Lives ((shape i W.weights).top (shape i W.weights).n) W := fun q m =>
  @whole_lives _ (dial c) _ _ _ (tidy_old T) hi ((congrArg _ (if_neg h0)).trans up) g q (by
    simp only [beneath, Sized.under, farMasks, Sized.whole, if_neg h0, List.map_cons, List.mem_cons, List.map_nil] at m ⊢; tauto)
/-- What bounds the warm queries. -/
structure Hot [Z : Shape] (m w : Ints.Layer) : Prop where
  warm : ∀ j < 32, 0 ≤ m "words/warm" [j] ∧ m "words/warm" [j] ≤ 2764
  scale : word w "words/turns" = 0 → ∀ g < Z.g + 1, ∀ h < Z.h + 1, (∀ d < 64, w "words/q" [g, h, d] * 2764 * 7900001 < 32638 * 2 ^ 35) ∧ w "words/q_reach" [g, h] * 2764 < (w "words/q_length" [g, h] - 10) * 2 ^ 35
theorem hot (k : fits c) (T : (family c).Tidy w) (f : (family c).Format w) (hi : i ≤ layers) (up : (family c).on i w ((family c).lead i) = 1) (h0 : i ≠ 0) : @Hot (shape i w) (w 0) (w i) := by
  obtain ⟨W, hW, rfl, h⟩ := f
  obtain ⟨k0, -, k⟩ := of_decide_eq_true k; let _ := dial c
  have old := h.of_all (.head _); have T' := tidy_old T
  have at' (j) (hj : j ≤ layers) := And.intro (of_decide_eq_true (List.all_eq_true.1 k j (List.mem_range.2 (Nat.lt_succ_of_le hj)))).2 (h.of_all (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hj))))))
  have un (j hj) (up : (family c).on j W.weights ((family c).lead j) = 1) := unswitch ((natural_heat (shape j W.weights) j).1 ▸ Masks.hold (whole_lives T' hj up 1) (fun _ _ => rfl) (at' j hj).1.1 ((at' j hj).2.of_all (.tail _ (.head _)))) fun e => (val_awake e).trans up
  have L := (natural_heat (shape i W.weights) i).2 ▸ leaves (loosely (known_holds hW T' old hi (shown k0 hW T' old hi)) (whole_lives T' hi up 0) fun _ => by cases i <;> rfl) ((at' i hi).1.2 h0) ((natural_heat (shape i W.weights) i).2.symm ▸ un i hi up)
  generalize shape i W.weights = Z at L ⊢
  refine ⟨fun j hj => ?_, fun u g hg k hk => ?_⟩
  · have e := ok_zero.update (v := heat) (Nat.le_of_lt_succ hj); have r := (((at' 0 (Nat.zero_le _)).2.of_all (.head _)) _ e).within _ (.head _)
    have := room_nonneg (un 0 (Nat.zero_le _) ((T.lead i hi).resolve_left (by omega)).2 _ (.tail _ (.head _))) (by simp [atMost]) (by simp [atMost]) e
    simp [World.weights, abs_le, atMost] at r this ⊢; omega
  simp only [Ints.Leaves, heatRooms, h0, if_false, List.forall_mem_cons] at L
  have E := (ok_zero.update (v := gA) (Nat.le_of_lt_succ hg)).update (v := hA) (Nat.le_of_lt_succ hk)
  refine ⟨fun d hd => ?_, ?_⟩
  · have := L.1 _ (E.update (v := cA) (Nat.le_of_lt_succ hd)); simp [atMost, u] at this; omega
  · have := L.2.1 _ E; simp [atMost, u] at this; omega
end KL.Reach.Int
