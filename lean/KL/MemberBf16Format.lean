-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberBf16Format.lean: lawful numbers lie in bf16's format. -/
import KL.MemberBf16Free
import KL.MemberBf16Parts
import KL.PinTotal
namespace KL.Bf16
open Finset Spec
variable {X : Bf16.Whole} {N n k used row}
theorem Whole.Lawful.world (L : X.Lawful N n k used row) (r : X.Ready) : ∃ V : World, ((∀ q ∈ X.sets, q.Holds V.weights) ∧ Based X.onceData V ∧ X.once.Hold V) ∧ (∀ j, V ⟨.cell, 0, "width/live"⟩ [0, j] = if j < n then 1 else 0) ∧
    (∀ i key, ¬X.given key → V.weights i key = limbs (N i key)) ∧ ∀ sets, X.Shows N row sets V.weights := by
  obtain ⟨b, F⟩ := r.some
  obtain ⟨⟨S, W, D, e, hot, R⟩, -⟩ := (L.free r F).fixedAt (X := X.lax) rfl r.few.2.1 r.pieced L.rows
  have own (i key) (h : ¬X.given key) : W.weights i key = limbs (N i key) := e ▸ funext fun l => (if_neg fun c => h (.inr ⟨c.1.1, c.2⟩)).trans (congrFun (begun_own h i) l)
  have is (i key) (h : key ∉ ["far", "heat", "turn_q", "turn_k"]) := numbers_limbs (own i key (own_keys h)) (L.finite _ _)
  have norm {i key} (m : (i, key) ∈ X.Z.norms) := is i key (by rcases Frame.mem_norms.1 m with ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩ <;> simp)
  obtain ⟨⟨a, c⟩, d, f, g⟩ := L.pinned
  have P : X.Meets W.weights (k - 1) n row := by
    refine ⟨fun y => ?_, fun y i hi _ u _ _ _ _ => by simp (disch := simp) only [is] at u ⊢; exact L.routers y i hi u _, fun y => ?_, a, fun y => norm Frame.first_mem ▸ c y, fun y v lt => ?_, fun y => ?_, fun i hi => ?_, fun i hi => (g i hi).2⟩
    · obtain ⟨⟨u, v⟩, h⟩ := L.groups y
      refine ⟨by omega, Nat.sub_add_cancel u ▸ fun i hi j lt => ?_⟩; simp (disch := simp) only [is]; rw [Nat.add_sub_cancel, Nat.sub_add_cancel u]
      exact (h i hi j lt).imp_right fun z => ⟨fun _ _ _ _ => z.1 .., fun _ _ _ => z.2 _⟩
    · obtain ⟨u, v⟩ := L.narrow y; have := (u _ Frame.first_mem).1 ▸ (L.norms _ Frame.first_mem).2.1
      refine ⟨⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩, fun i key m => ?_, fun i _ d le _ => ?_, fun _ _ d le _ => by simp (disch := simp) only [is]; exact (v d le).1 _⟩
      · rw [norm (Frame.mem_norms.2 m), is _ "last/numbers" (by simp)]; exact u _ (Frame.mem_norms.2 m)
      · simp (disch := simp) only [is]; have := (v d le).2 i; exact ⟨fun _ _ _ _ => this.1 .., fun _ _ _ => ⟨(this.2 _).1, fun _ _ => (this.2 _).2 _⟩, fun _ _ => (this.2 _).1⟩
    · simp (disch := simp) only [is]; rw [(L.tokens.2 v).1]; exact if_congr (by have := d y; omega) rfl rfl
    · have := f y; exact ⟨by rw [Nat.sub_add_cancel this.2.1]; exact this.1, by omega⟩
    · simp (disch := simp) only [is]; have := (g i hi).1; tauto
  have p := r.ok; unfold Frame.ok at p
  obtain ⟨V, ⟨B, v, H⟩, live⟩ := P.passes (by have := r.few; omega) p.2.1 r.few.1 (e ▸ S) D R hot
  exact ⟨V, ⟨v ▸ e ▸ S, B, H⟩, live, v ▸ own, fun _ => v ▸ ⟨fun q _ h l _ => congrFun (numbers_limbs (own _ _ h) (L.finite _ _)) l, fun i _ h => e ▸ patched_laid (X := X) r.pieced h (L.rows h.1 i)⟩⟩
/-- **The exact and the far function's frames.** -/
theorem Whole.Lawful.format (L : X.Lawful N n k used row) (r : X.Ready) : ∃ w, (∀ i key l, 2 * |w i key l| < prime) ∧ X.Format w ∧ X.Shows N row X.sets w :=
  let ⟨V, ⟨S, B, H⟩, _, _, h⟩ := L.world r; ⟨_, fun _ _ _ => B.small .., ⟨S, V, B, rfl, H⟩, h _⟩
/-- **The frame with all kinds.** -/
theorem Mix.Sizes.Lawful.format {S : Mix.Sizes} {top} (M : S.Lawful X.Z N n top) (L : X.Lawful N n k used row) (r : X.Ready) (ok : S.experts.ok) :
    ∃ w, (∀ i key l, 2 * |w i key l| < prime) ∧ (S.core X.Z).Format X w ∧ X.Shows N row (X.sets ++ (S.core X.Z).sets) w := by
  obtain ⟨W, ⟨U, D, R⟩, live, own, h⟩ := L.world r
  replace own i key c := own i key (Whole.own_keys c); have f := L.finite
  obtain ⟨fill, p⟩ := (Fills.layers (Q := fun i V => i < X.Z.layers → V.weights = W.weights → (S.scan.once i).Hold V) fun i =>
    if c : i < X.Z.layers then (M.scanned f own c).2.imp fun _ a _ => a else .none fun _ a => absurd a c).world (D := X.onceData) fun q m a => by simpa [a.1] using Whole.once_kind q m
  obtain ⟨B, p, same, -⟩ := p W D
  have e : (fill W).weights = W.weights := funext₂ fun i k => same ⟨.weight, i, k⟩ (nomatch ·.1)
  have c (n) (k : Keyed frameKeys n) : fill W n = W n := same n fun a => by have x := k.2; have y := a.2; generalize n.key = s at x y; revert s; simp only [Scan.part]; decide +kernel
  have t := Mix.Whole.frame_reads X; simp only [Rules.reads, decide_eq_true_eq, List.all_eq_true] at t
  refine ⟨_, fun _ _ _ => D.small .., ⟨List.forall_mem_append.2 ⟨U, List.forall_mem_cons.2 ⟨holds_bit (own _ _ (by simp)) (f _ _) fun _ => M.bits.1 _, List.forall_mem_flatMap.2 fun i m => ?_⟩⟩, _, B, e,
    .all (List.forall_mem_cons.2 ⟨fun x he => ⟨fun a m => Ex.reads_eq D B e c a (t.1 a m) he ▸ (R x he).zero a m, by simp [show ((S.core X.Z).kept X).bits = [] from t.2.1], fun q m => seen_eq D B e c (t.2.2 q m) he ▸ (R x he).within q m⟩, List.forall_mem_singleton.2 (.all
      (List.forall_mem_cons.2 ⟨.all (List.forall_mem_cons.2 ⟨.all (List.forall_mem_flatMap.2 fun i m => ?_), List.forall_mem_singleton.2 (M.homed f own e)⟩), List.forall_mem_singleton.2 (M.kinds f own e)⟩))⟩)⟩, h _⟩
  all_goals have hi : i < X.Z.layers := List.mem_range.1 m
  · exact List.forall_mem_cons.2 ⟨holds_bit (own _ _ (by simp)) (f _ _) fun _ => M.bits.2 .., List.forall_mem_flatMap.2 (List.forall_mem_cons.2 ⟨(M.scanned f own hi).1, List.forall_mem_singleton.2 (M.picked f own hi ok).1⟩)⟩
  · exact List.forall_mem_cons.2 ⟨M.narrowed f own e (c ⟨.cell, 0, "width/live"⟩ ⟨rfl, by decide +kernel⟩ ▸ live), List.forall_mem_cons.2 ⟨p i hi e, List.forall_mem_singleton.2 ((M.picked f own hi ok).2 _ e)⟩⟩
/-- **A frame with fewer kinds** asks less. -/
theorem Mix.Sizes.thin {S : Mix.Sizes} {w} (F : (S.core X.Z).Format X w) : (S.laid X.Z).Format X w ∧ (S.laid X.Z).present X ++ (S.laid X.Z).sets ⊆ X.sets ++ (S.core X.Z).sets := by
  unfold Sizes.laid; split; · exact ⟨F, .refl _⟩
  have parts (i) : ((S.tight X.Z).at i).parts ⊆ (S.plan X.Z).parts := by unfold Tight.at Tight.plan Plan.parts; split_ifs <;> simp [Sizes.tight, Sizes.plan]
  have sets : (S.tight X.Z).core.sets ⊆ (S.plan X.Z).core.sets := Tight.all_layers fun i hi q m => List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, (List.mem_append.1 m).elim (fun m => List.mem_cons.2 (.inl (List.mem_singleton.1 (List.mem_ite_nil_right.1 m).2)))
    fun m => let ⟨P, a, b⟩ := List.mem_flatMap.1 m; .tail _ (List.mem_flatMap.2 ⟨P, parts i a, b⟩)⟩
  have sub : ((S.sparse X.Z).pinned (X.Z.kindRules S.chosen)).present X ++ (S.sparse X.Z).sets ⊆ X.sets ++ (S.core X.Z).sets := List.append_subset.2 ⟨fun q m => List.mem_append_left _ (Core.present_iff.1 m).1, fun q m => List.mem_append_right _ (by
    unfold Sizes.sparse at m; split at m; exacts [.tail _ (sets m), (List.mem_cons.1 m).elim (· ▸ .head _) (.tail _ <| sets ·)])⟩
  obtain ⟨U, W, D, rfl, R⟩ := F; have c := R.of_all (.tail _ (.head _)); have b := c.of_all (.head _); have a := b.of_all (.head _)
  have t : (S.tight X.Z).core.once.Hold W := .all (Tight.all_layers fun i hi => List.forall_mem_cons.2 ⟨fun e o => ⟨fun x m => (a.of_all (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, .head _⟩) e o).zero x (by
      unfold Plan.narrowed at m ⊢; exact List.mem_ite_nil_right.2 ((List.mem_ite_nil_right.1 m).imp_right fun m => List.map_subset _ (fun _ m => let ⟨P, a, b⟩ := List.mem_flatMap.1 m; List.mem_flatMap.2 ⟨P, parts i a, b⟩) m)), nofun, nofun⟩,
    List.forall_mem_map.2 fun P m => a.of_all (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, .tail _ (List.mem_map.2 ⟨P, parts i m, rfl⟩)⟩)⟩)
  refine ⟨⟨fun q m => U q (sub m), W, D, rfl, .all (List.forall_mem_cons.2 ⟨Core.kept_iff.2 (R.of_all (.head _)).without, List.forall_mem_singleton.2 (.all (List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 (c.of_all (.tail _ (.head _)))⟩))⟩)⟩, sub⟩
  unfold Sizes.sparse; split; · exact t
  exact .all (List.forall_mem_cons.2 ⟨t, List.forall_mem_singleton.2 fun e o => ⟨List.forall_mem_flatMap.2 fun H m x k => (b.of_all (.tail _ (.head _)) e o).zero x (List.mem_flatMap.2 ⟨H, (List.mem_filter.1 m).1, k⟩), nofun, nofun⟩⟩)
end KL.Bf16
