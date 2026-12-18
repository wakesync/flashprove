-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest side of riders' stages and of the end. -/
import Direct.HonestFold
import Direct.StageEnd
import Direct.HonestStagePage
import Direct.BinaryEndHonest
import Direct.IndexEndHonest
import Direct.IndexSignsHonest
import Direct.QueriesCloseHonest
import Direct.HonestLast
import Direct.HonestReduce
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset Spot'
variable [Setting] {A : Aim} {a : Spot'} {g : Aside} {r : Hid → F}
variable (st : a.Stands g r)
include st
/-- A lemma on O, whatever the states above it are. -/
theorem Spot'.Stands.serves {β} {m : StateT Oracles.V V β} {facts} (h : Serves A m a.o a.s a.L 0 0 facts) :
    hp A m (a.o, a.s) a.L fun _ p L => a.Till g (a.below p.1 p.2 L) g r :=
  h.use st.1.sure fun _ _ _ _ w _ => st.went w (fun _ _ _ => rfl) fun _ _ _ _ _ _ => rfl
theorem Spot'.Stands.closeIndex (closed : a.w.1.onU = none) (b : Binary.empty.V a.w.2.b ∧ a.w.2.b.masks = [] ∧ a.w.2.b.held = []) :
    hp A closeIndex.V a.w.2.2.2 a.L fun _ p L => p.1.deferred = #[] ∧ a.Till g ⟨(a.w.1, a.w.2.b, a.w.2.d, p), L, a.ν⟩ g r := by
  let _ := A.judge
  refine hp_mono (hp_closeIndex st.1.sure st.1.i.1 (fun h D μ m => ⟨st.1.i.2 h D μ m, fun some => ?_⟩) fun q m =>
    let ⟨has, y, u, lt⟩ := st.1.signs q m; ⟨⟨_, fun _ _ e => by unfold Mind.signs; rw [e.leaves], has⟩, y, u, (Nat.le_add_right ..).trans_lt lt⟩) ?_
  · obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 some
    rw [IndexState.V.σ, e]; exact signs_square (st.1.i.1.signs q e).2.2.1 (st.1.signs q e).1 m
  rintro _ ⟨_, _, s⟩ L ⟨rfl, q, -, o, w, -, sure, after, rfl⟩
  obtain ⟨p, base⟩ := st.1.toBase.below (light := False) w.sure w.after w.frame nofun
  obtain ⟨y, k, -⟩ := st.1.past p base
  have := y.onU; rw [show (a.below o s L).w.1.onU = none from closed] at this
  refine ⟨rfl, { k with later h D μ m := later_trans (k.later h D μ m) (after.allows h D μ m).2 }, { y with
    sure, b := (Binary.V.Sure.of_empty b.1 b.2.1 b.2.2).imp_right fun e _ _ _ _ _ => e _ _, i := ⟨by constructor <;> simp, y.i.2⟩
    signs := by simp, onU := closed ▸ this }, fun h D μ m v => ?_⟩
  have x := w.holds h D μ m.1 v (g.onU h + r h + a.w.2.d.owed μ) (by convert st.2 h D μ (p.means m) (p.valid m v) using 1; simp only [owing]; ring)
  exact ⟨(congrArg _ (by simp [owing, IndexState.V.owed, Low.i, Low.d])).trans x.1, { x.2 with }⟩
variable (h : a.Idle g)
include h
attribute [local irreducible] beginRootC.V Stage.rootC.V Stage.fold.V Stage.query.V in
theorem hp_ridersAlone {last} : Treads A (ridersAlone.V last) a g (fun _ => r) fun _ a' g' => a'.Idle g' := by
  let _ := A.judge; unfold ridersAlone.V
  refine hp_bind (hp_get (hp_bind (hp_lift (hp_lift (hp_lift (hp_lift (hp_lift (hp_wp (wp_require fun _ => hp_then (hp_beginStage st h (List.forall_mem_nil _) (List.forall_mem_nil _)) ?_)))))))))
  rintro x _ _ ⟨_, _, k₁, s₁, begun, rows, -⟩
  refine hp_then (hp_beginRootC s₁) ?_
  rintro _ _ _ ⟨_, _, k₂, s₂, same, e⟩
  refine hp_then (hp_rootC s₂ (begun.on k₂ same.1)) ?_
  rintro _ _ _ ⟨_, _, k₃, s₃, rooted, has⟩
  refine hp_then (hp_fold s₃ rooted fun id z m => ?_) ?_
  · rw [Stage.V.opens, k₃.base, k₂.base, k₁.base]
    exact (has id z m).elim (fun m => rows id z (m.imp fun _ m => e ▸ m)) (.inr ∘ .inl)
  rintro _ _ _ ⟨_, _, k₄, s₄, rolled, -⟩
  refine hp_then (hp_stageQuery s₄ rolled) ?_
  rintro _ _ _ ⟨_, _, k₅, s₅, idle, -⟩
  exact hp_pure ⟨_, _, k₁.trans (k₂.trans (k₃.trans (k₄.trans k₅))), s₅, idle⟩
attribute [local irreducible] offsetsByAddress.V closeAddressed.V in
/-- If S is empty afterwards, I, B and S owe nothing. -/
theorem hp_endStagesWith {first G} (test : @Testing _ A.judge first G) (old : ∀ h D μ, a.L.Allows h D μ → a.L.valid h → G μ) :
    hp A (endStages.V first) a.w a.L fun _ w L => ∃ ν g', let a' : Spot' := ⟨w, L, ν⟩
    a.On g a' g' ∧ (Stages.empty.V w.1 → a'.Stands g' r ∧ a'.owing g' = 0) := by
  let _ := A.judge
  refine hp_then (hp_ridersAlone st h) fun _ _ _ ⟨ν, g₁, k₁, s₁, _⟩ => hp_bind (hp_lift (hp_mono (serves_endBinary test
    (fun h D μ u v => old h D μ (k₁.grown.allows u) (k₁.grown.le.good h ⟨u.path, v⟩).2) _ s₁.1.sure s₁.1.b.1) ?_))
  rintro _ _ _ ⟨b, Ω, _, _, rfl, goes, ⟨e₁, e₂, e₃, -, e₄⟩, holds⟩
  have k₂ := s₁.goes (ν := ν) goes (fun _ _ _ => rfl) (fun _ m => .inl (e₄ ▸ m)) fun h D μ m v => holds h D μ m.1 v trivial
  refine hp_bind (hp_lift (hp_lift (hp_lift (hp_lift (hp_mono (k₂.2.serves serves_newSheet) fun values _ _ k₃ =>
    hp_bind (hp_then (hp_reduceAll k₃.2) fun _ ⟨S, _, d, i, o, s⟩ L ⟨ν, g₄, k₄, s₄, _, _, e⟩ => hp_pure ?_))))))
  obtain rfl : _ = b := e
  have k₅ := s₄.above (r' := r + g₄.onU) (S := { S with onU := none, addressed := [] }) (onU := 0) (s₄.1.plain.imp_left fun p => { p with addressed := List.forall_mem_nil _, only := List.forall_mem_nil _ })
    s₄.1.rows ⟨s₄.1.i.1, rfl, rfl⟩ rfl fun _ _ _ _ _ => by simp only [Pi.add_apply, Pi.zero_apply]; ring
  refine hp_bind (hp_get (hp_bind (hp_lift (hp_lift (hp_state.2 (hp_state.2 ?_))))))
  rw [closeQueries_eq]
  refine hp_bind ((Deferred.serves_closeTerms s₄.1.d.1).use s₄.1.sure fun q o₆ s₆ L₆ w ⟨e, _⟩ => hp_pure ?_)
  refine hp_bind (hp_lift (hp_lift (hp_of (Deferred.wp_offsetsByAddress s₄.1.d.1.queries e s₄.1.plain.1.pages) ?_))); rintro l _ ⟨rfl, due, fits⟩
  have k₆ := k₅.2.below (r' := fun h => (r + g₄.onU) h + (l.map (·.worth)).sum) (d := { d with deferred := #[] }) (ν := ν) w.sure w.after w.frame (fun _ _ _ => rfl)
    ⟨s₄.1.d.1.closed.1, fun q m => (s₄.1.d.2 q m).imp_right (w.after.fixed _)⟩ rfl (fun _ => ⟨_, rfl⟩) (fun _ => id) fun h D μ m _ v z x => by
      rw [add_right_comm, ← add_assoc, due]
      exact w.holds h D μ m.1 v _ (by convert x using 1; simp [QueryState.V.owed, s₄.1.d.1.closed.2]; ring)
  refine hp_bind (hp_lift (hp_lift (hp_lift (hp_mono (k₆.2.closeIndex rfl ⟨e₁, e₂, e₃⟩) fun _ ⟨i', _, _⟩ _ ⟨gone, k₇⟩ => ?_))))
  refine hp_bind (hp_get (hp_bind (hp_get (hp_bind (hp_lift (hp_lift (hp_lift (hp_lift ((serves_closeAddressed (List.forall_mem_append.2
    ⟨s₄.1.plain.1.addressed, (fits · · |>.2)⟩)).use k₇.2.1.sure fun _ _ _ _ w _ => ?_)))))))))
  replace k₇ := k₇.trans (k₇.2.went (r' := r + g₄.onU - fun _ => S.owed) w (fun _ _ _ => rfl) fun _ _ _ _ _ _ => by simp [Stages.V.owed]; ring)
  refine hp_bind (hp_modifyGet (hp_bind (hp_lift (hp_lift (hp_lift (hp_lift (hp_mono (k₇.2.serves serves_reducePlain) fun _ _ _ k₈ =>
    hp_lift (hp_lift (hp_lift (hp_lift (hp_mono (k₈.2.serves serves_endOpening) fun _ _ _ k₉ => ?_)))))))))))
  have k := (k₁.trans (k₂.trans k₃).1).trans (k₄.trans (k₅.trans (k₆.trans (k₇.trans (k₈.trans k₉)))).1)
  refine ⟨ν, _, { k with }, fun empty => ?_⟩
  have closed : S.onU = .none := Option.isNone_iff_eq_none.1 (of_decide_eq_true empty).2.2.2.1
  have zero : g₄.onU = fun _ => S.owed := by have := s₄.1.onU; rwa [closed] at this
  have := k₉.2; rw [zero, add_sub_cancel_right] at this
  exact ⟨closed ▸ this, by funext h D μ; simp [owing, IndexState.V.owed, Low.i, show i'.deferred = _ from gone]⟩
theorem hp_endStages : hp A (endStages.V (pure ())) a.w a.L fun _ w L => ∃ ν g', let a' : Spot' := ⟨w, L, ν⟩
    a.On g a' g' ∧ (Stages.empty.V w.1 → a'.Stands g' r ∧ a'.owing g' = 0) := hp_endStagesWith st h (@testing_pure _ A.judge) fun _ _ _ _ _ => trivial
end Readable.Direct
