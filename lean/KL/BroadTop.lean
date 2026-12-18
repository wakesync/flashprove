-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BroadTop.lean: the family wide pays its debts for soundness (after MenuIntsSizes). -/
import KL.BroadForced
import KL.BroadStream
import KL.BroadValid
import KL.BroadPass
namespace KL.Broad
open Finset Function Spec KL.Ints
open Nemotron hiding Row Layer cell line
open Sized (channel dense group source)
open Menu (layers)
variable {B : Batch} {i : ℕ} {W : World} {w : Tensors} {D : Data}
theorem closed [Shape] (h : (closing B i).Hold W) (x : ∀ e, Ok e → Bits (((outer i).stream B i).bits W e) 14 ∧ ((outer i).x B i).val W e = sixteenths (spell (((outer i).stream B i).bits W e) 0 14)) :
    ((outer i).outer B i (source i)).Hold W := fun e he => by
  refine ⟨fun a m => ?_, fun q m => ?_, (h e he).within⟩
  · obtain ⟨j, k⟩ := List.getElem?_of_mem m
    by_cases c : j = 12; swap; · exact (h e he).zero a (List.mem_eraseIdx_iff_getElem?.2 ⟨j, c, k⟩)
    obtain rfl : (outer i).x B i - (2 * ((outer i).stream B i).number 0 14 - pow2 14 - 7) = a := by subst c; cases i <;> exact Option.some.inj k
    simp [(x e he).2, sixteenths]
  · rw [← List.take_append_drop 3 (Rules.bits _)] at m
    exact (List.mem_append.1 m).elim ((h e he).bits q) fun m => List.mem_singleton.1 m ▸ (x e he).1
theorem turned_names [Shape] {key k} (h : k ≠ key ++ "/factors" ∧ k ≠ key ++ "/sum") : ⟨.cell, i, k⟩ ∉ (turnedOf B i key).names := by
  have : ⟨.cell, i, k⟩ ∉ ((cell i (key ++ "/factors") (tok B H)).number 0 20).names := fun m => h.1 (congrArg Nm.key (names_number m))
  simp [turnedOf, factorOf, turnOf, switch, wordOf, this, h.2]
theorem tables_one [Reach] [Z : Shape] (z : Z.ok) (F : i ≠ 0 → Facts (w 0) (w i)) : ∀ x ∈ tables B i, x.One D (· = w) := by
  letI := Sized.folded B
  refine List.forall_mem_cons.2 ⟨Norm.rest_one (of_decide_eq_true (outer_ok z i)).1 (by cases i <;> simp [source, outer, Aim.outer, Wide.outer]), fun x m => ?_⟩
  split_ifs at m with h0; · cases m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl
  · exact queries_one le_rfl (Llama.apart (by simp [queries, tab, cell, turned_names]))
  · exact keys_one le_rfl (Llama.apart (by simp [sumsOf, lineOf, keys, tab, cell, turned_names]))
  · exact scores_one (by simp [scoreOf, triangle, datum])
  · exact output_one
  · exact neurons_one (.inl rfl) (by simp [plainSum, lineOf, neurons, tab, cell]) fun w e he h => Ix.val_one dense ▸ h ▸ (F h0).times (he dense)
attribute [local irreducible] Menu.Mask.live
attribute [local instance] Menu.Depth.reach
/-- **In the class's slots.** -/
theorem forced [Menu.Depth] (hB : Menu.suits B) (c : fits B) (tm : tame) : family.Forced B := by
  have n := natural hB.2; have : Sized.Halved B := hB.folds
  refine ⟨fun W b _ h => ⟨W, b, rfl, h⟩, fun L i hi t m => ?_, fun L W u a s k d has based T f deep h S hu e he => ?_, fun W e _ i _ z => ⟨by simp [family, spilled, apply_ite (Ex.val W · e), (val_awake e).trans z], by simp [family, spilled, (val_awake e).trans z]⟩, headed c, steady c⟩
  · obtain ⟨q, k, m⟩ := List.mem_flatMap.1 m
    obtain ⟨t, m', rfl⟩ := List.mem_map.1 m; replace m := m'
    refine Masks.one ((kinds_fit c hi q k).2 t m).1 ((kinds_fit c hi q k).2 t m).2 fun w ⟨T, f⟩ => ?_
    replace n := n (shape i w) i; have F := facts c T f hi; have ok := shape_ok i w; let Z := shape i w
    rcases List.mem_cons.1 k with rfl | k
    · exact (T.lead i hi).imp (fun z W x e _ => (val_awake e).trans (x ▸ z)) fun z => ⟨Z.top Z.n, fun W x => by subst x; exact ⟨whole_lives T hi z.1 _, fun e _ => (val_awake e).trans z.1⟩,
        tables_one ok (F z.1).2 _ (n.1.1 ▸ List.mem_map_of_mem m)⟩
    split_ifs at k with h0; · cases k
    have kd := kind (W := ofWeights w) T hi h0
    rw [Menu.Family.lead, if_neg h0] at F
    rcases List.mem_cons.1 k with rfl | k
    · obtain rfl := List.mem_singleton.1 m
      exact kd.2.1.imp (fun z W x e _ => (val_switch ..).trans (x ▸ z)) fun z => ⟨Z.top 0, fun W x => by subst x; exact ⟨wide_lives T _, fun e _ => (val_switch ..).trans z⟩,
        n.2.1.symm ▸ Norm.inner_one (of_decide_eq_true (norms_ok ok.1 0).2).1 rfl nofun⟩
    rcases List.mem_cons.1 k with rfl | k; swap
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 k; cases m
    refine kd.2.2.1.imp (fun z W x e _ => (val_switch ..).trans (x ▸ z)) fun z => ⟨Z.top Z.r, fun W x => by subst x; exact ⟨part_lives T hi h0 z _, fun e _ => (val_switch ..).trans z⟩, ?_⟩
    suffices y : ∀ x ∈ [routedInner B i, lines B i, routedTable B i], x.One _ _ from y _ (n.2.2.1.1 ▸ List.mem_map_of_mem m)
    simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, nofun⟩
    · exact Tab.One.as (Norm.inner_one (of_decide_eq_true (norms_ok ok.1 0).2).1 rfl fun x m _ m' => by cases m; rw [names_form m']; simp [Llama.shares, cell]) (Equiv.injective _)
    · exact lines_one
    · exact routed_one fun _ e he h => h ▸ ((F (show family.on i (ofWeights w).weights "block" = 1 by omega)).2 h0).ranges (words "routed_times" [group] 7) listed _ (.cons (he group) .nil)
  intro o v t
  have hL : Lays B L W := ⟨based.mono (List.subset_append_right ..), hB.admits L⟩
  have hW : Based (Sized.tiles B ++ data B) W := based.mono (List.subset_append_left ..)
  obtain ⟨τ, hτ⟩ : ∃ τ, row B e = o + τ := Nat.exists_eq_add_of_le start_le
  have H : Here B a s (row B e) e := ⟨he.ok, he.card, he.slot, rfl⟩
  have := he.row; have := has.2.2
  have up (i) (hi : i ≤ d) := (deep.2 i (hi.trans deep.1)).trans (if_pos hi)
  have st (r) (hr : r ≤ τ) : B.start L a s (o + r) = o := start_between (t := row B e) (by omega) (by omega)
  have every (i) : i ≤ d → ∀ r ≤ τ, (@outer (shape i W.weights) i).Carried W i a s (o + r) (rows W.weights v i r) := by
    induction i with
    | zero =>
      refine fun hi r hr => (H.move (r := o + r) (by omega)).elim fun e H => ?_
      have F := (facts c T f (Nat.zero_le _) (up 0 hi)).1; let _ := shape 0 W.weights
      exact Norm.outer_forced (outer_ok (shape_ok ..) 0) hW F.1 F.2 H (closed ((opened_rules c n T (Nat.zero_le _) (up 0 hi) (h 0 (Nat.zero_le _))).1.of_all (.head _)) fun e he => (and_assoc.2 (streamed c T f S (Nat.zero_le _) 0 he)).1)
          fun c hc => (hu _ (by omega) c (Nat.le_of_lt_succ (hc.trans_le (shape_ok 0 _).1))).imp_right (·.trans (by decide))
    | succ i ih =>
      refine fun hi r hr => (H.move (r := o + r) (by omega)).elim fun e H => ?_
      have hi' := hi.trans deep.1; let _ := shape (i + 1) W.weights
      obtain ⟨G, F⟩ := facts c T f hi' (up _ hi); replace F := F i.succ_ne_zero
      obtain ⟨l, x⟩ := opened_rules c n T hi' (up _ hi) (h _ hi'); replace x := x i.succ_ne_zero
      have m := middle_forced hB.tiled hW hL F i.succ_ne_zero l x.2.2 H (st r hr) (fun e => (val_awake e).trans (up i (by omega)))
        (X := rows W.weights v i) (fun r m j hj k hk => (H.move (r := o + r) (by omega)).elim fun e H => by
          have H := (H.update three (i := j) (Nat.le_of_lt_succ hj)).update channel (Nat.le_of_lt_succ hk)
          have := (streamed c T f S (i := i) (by omega) (i + 1) H.ok).2.2
          values [Norm.stream, show (outer i).channel = channel from rfl, H.tok, update_other (show three.name ≠ channel.name by simp)] at this
          simp only [input, (ih (by omega) r (by omega)).code k hk]; exact this) (ih (by omega) r hr)
      rw [layer, if_neg i.succ_ne_zero] at l
      exact Norm.outer_forced (outer_ok F.ok _) hW G.1 G.2 H (closed (l.of_all (.head _)) fun e he => (and_assoc.2 (streamed c T f S hi' _ he)).1)
        (block_forced hW F (sound c tm hi' T f (up _ hi) i.succ_ne_zero).brief (l.of_all (by simp)) (l.of_all (by simp)) (l.of_all (by simp)) x.2.2 x.1 H
          (fun u => routed_forced (hW.mono (List.subset_append_right ..)) F u (l.of_all (by simp)) (x.2.1 u) H fun c k => (m c k).2.imp_right (·.trans (by norm_num))) m)
  intro i hi
  have l := hτ ▸ every i hi τ le_rfl
  rw [show t = τ by omega]
  have late : (family.laterEx B i).val W e = family.later W.weights v i τ ∧ 0 ≤ family.later W.weights v i τ ∧ family.later W.weights v i τ < 64 := by
    refine ⟨?_, l.capped.2.1, l.capped.2.2.trans_lt (by norm_num)⟩; values [family, spilled, (val_awake e).trans (up i hi), one_mul, Norm.capped, Norm.scale, H.tok]; exact l.capped.1
  refine ⟨fun p => Eq.trans ?_ (l.code _ (p.trans_le (Nat.le_succ_of_pred_le le_rfl))).symm, ?_, late⟩
  · congr 1; ext; simp [Cell.bits, Menu.stream, planes, H.card, H.slot]
  · simp only [family] at late ⊢; split; exacts [late, ⟨rfl, le_rfl, by norm_num⟩]
end KL.Broad
