-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Whatever the words are, the descent leaves the layers under it in order. -/
import Direct.Floor
import Direct.StageReduce
import Direct.BatchDraw
import Direct.Serving
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open List
attribute [local instance] strictWalk
variable [Setting] {α β : Type} {γ₀ : Ghost} {w₀ w : All} {d : Descent.V} {l : List α}
/-- A step of P that only adds to the claim. -/
def Mild (m : V β) : Prop := ∀ s, s.Fine → wp m s fun _ s' => ∃ δ, Gains s s' δ
namespace Mild
theorem pure {b : β} : Mild (pure b) := fun _ f => wp_pure ⟨_, .refl f⟩
theorem bind {m : V α} {f : α → V β} (h : Mild m) (g : ∀ a, Mild (f a)) : Mild (m >>= f) := fun s a =>
  wp_then (h s a) fun x _ ⟨_, p⟩ => wp_mono (g x _ p.fine) fun _ _ ⟨_, q⟩ => ⟨_, p.trans q⟩
theorem made {m : V β} {Q} (h : Makes m Q) : Mild m := fun _ f => (h _).wp fun _ _ le _ => ⟨_, f.more le⟩
theorem fail : Mild (V.fail : V β) := made (Q := ⊤) .fail
theorem ite {c} [Decidable c] {m m' : V β} (h : Mild m) (g : Mild m') : Mild (if c then m else m') := by split <;> assumption
theorem elim {x : Option α} {m : V β} {f} (h : Mild m) (g : ∀ a, Mild (f a)) : Mild (x.elim m f) := by cases x; exacts [h, g _]
theorem classOnly {m : V β} (h : Mild m) : Mild (V.classOnly m) := ite h fail
theorem mapM {f : α → V β} (h : ∀ a, Mild (f a)) : Mild (l.mapM f) := by
  induction l with
  | nil => exact pure
  | cons a l ih => rw [mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => pure
theorem foldlM {f : β → α → V β} {b} (h : ∀ b a, Mild (f b a)) : Mild (l.foldlM f b) := by
  induction l generalizing b with
  | nil => exact pure
  | cons a l ih => exact (h b a).bind fun _ => ih
theorem known {c} : Mild (V.addKnown c) := fun _ f => wp_mono (wp_addKnown f) fun _ _ g => ⟨_, g⟩
theorem ghost {f} : Mild (V.ghost f) := fun _ f => wp_ghost ⟨_, .refl f⟩
theorem foretell {a b} : Mild (V.foretell a b) := fun _ f => wp_foretell fun _ => ⟨_, .refl f⟩
theorem endToss : Mild V.endToss := fun _ f _ _ a => a _ _ ⟨_, (Gains.refl f).to_at ..⟩
theorem eqCoins {n k} : Mild (eqCoins.V n k) := fun _ f => wp_eqCoins_all fun _ _ _ => ⟨_, (Gains.refl f).to_at ..⟩
theorem coins : Mild (V.coins 1 (degreeRisk 1)) := fun _ f =>
  wp_batch_one (fun _ : Unit => 0) 0 fun _ _ _ _ _ _ => ⟨_, (Gains.refl f).to_at ..⟩
end Mild
macro "mild" : tactic => `(tactic| repeat' (with_reducible_and_instances first
  | exact Mild.pure | exact Mild.fail | exact Mild.made .require | exact Mild.made makes_fresh | exact Mild.made makes_choice
  | exact Mild.made makes_choicesOf | exact Mild.made .given | exact Mild.known | exact Mild.ghost | exact Mild.foretell
  | exact Mild.endToss | exact Mild.eqCoins | exact Mild.coins | apply_assumption -exfalso -symm only [*]
  | refine Mild.bind ?_ fun _ => ?_ | refine Mild.ite ?_ ?_ | refine Mild.elim ?_ fun _ => ?_ | refine Mild.classOnly ?_
  | refine Mild.mapM fun _ => ?_ | refine Mild.foldlM fun _ _ => ?_ | dsimp only [LiftSem.lift, ThrowSem.fail, id]))
theorem mild_numbered a : Mild (Atom.numbered.V a) := by unfold Atom.numbered.V Atom.tagged.V V.newTag; mild
theorem mild_knownOn A e n : Mild (knownOn.V A e n) := mild_numbered _
theorem mild_vectorOn A e : Mild (vectorOn.V A e) := mild_numbered _
theorem mild_evaluable fs : Mild (evaluable.V fs) := .made .require
theorem mild_dense a b : Mild (dense.V a b) := .made .given
theorem mild_publicSum a b c : Mild (publicSum.V a b c) := by
  have := mild_numbered; have := mild_evaluable; unfold publicSum.V V.define; mild
theorem mild_again t n : Mild (TermOf.again.V t n) := by unfold TermOf.again.V; mild
theorem mild_switched t n : Mild (TermOf.switched.V t n) := by unfold TermOf.switched.V switchedBy.V; mild
/-- A step of O that keeps it in order. -/
def Idles (m : OV β) : Prop := ∀ μ o s, o.Fine μ s → wp m (o, s) fun _ p => ∃ μ', o.Later μ s μ' p.1 p.2 ∧ p.1.Fine μ' p.2
theorem Idles.of {m : OV β} (h : ∀ μ o s, ∃ a b c e, Spec m μ o s a b c e) : Idles m := fun μ o s f =>
  let ⟨_, _, _, _, k⟩ := h μ o s; k.use 0 f fun _ _ _ _ a b _ _ => ⟨_, a, b⟩
theorem idles_take q part {a b : ArrV} {n m} (ha : a.shape = [cardCount, n]) (hb : b.shape = [m]) x : Idles (takeRows.V q part a b x) := by
  have k y part x : Idles (Kept.claim.V y part a b x) := .of fun _ _ _ => ⟨_, _, _, _, spec_claimKept (by simp [ha]) (by simp [hb])⟩
  obtain ⟨y, shapes⟩ | words | _ := q; rotate_right; · exact fun _ _ _ _ => wp_lift wp_fail
  · change Idles (if _ then _ else _); split; · exact k _ _ _
    have t part x : Idles (Kept.take.V y shapes part a b x) := fun _ _ _ f => wp_bind (wp_lift (wp_require fun _ =>
      wp_bind (wp_get (wp_bind (wp_lift (wp_require fun _ => k y _ _ _ _ _ f))))))
    split; · exact t _ _
    exact fun _ _ _ f => wp_bind (wp_lift (wp_mono (mild_dense _ _ _ f.state.1) fun _ _ ⟨_, g⟩ => wp_mono (t _ _ _ _ _ (fine_gains f g).1)
      fun _ _ ⟨_, u, v⟩ => ⟨_, later_trans (fine_gains f g).2 u, v⟩))
  · exact .of fun μ _ _ => ⟨_, _, _, _, Exact.spec μ fun [_] => exact_takeWords ha hb⟩
variable (γ₀ w₀)
/-- All is in order since (γ₀, w₀), and no table was copied. -/
def Intact (w : All) : Prop := (∃ γ, γ₀.Later w₀ γ w ∧ γ.Fine w) ∧ w.2.d.links = []
structure Wild (d : Descent.V) (w : All) : Prop where
  (intact : Intact γ₀ w₀ w) (shared : ∀ x ∈ d.shared, x.2.2.2.entry = id)
  tiles : ∀ c, ∀ q ∈ d.commitments c, ∀ T ∈ Registered.tree.V q, ∀ x, Idles (Tree.claim.V T x)
  ways : d.ways = pure
def Calm (m : FV β) (P : β → Prop := fun _ => True) : Prop :=
  ∀ d w, Wild γ₀ w₀ d w → Goes m d w fun b d' w' => (d.Near d' ∧ Wild γ₀ w₀ d' w') ∧ P b
variable {γ₀ w₀}
theorem Wild.ground (h : Wild γ₀ w₀ d w) {r} : Ground γ₀ w₀ True [] w r := h.intact.1.imp fun _ q => ⟨q.1, q.2, fun _ => trivial, nofun⟩
namespace Calm
variable {P : β → Prop}
theorem pure {b : β} (h : P b := by trivial) : Calm γ₀ w₀ (pure b) P := fun _ _ s => .pure ⟨⟨.refl, s⟩, h⟩
theorem «then» {m : FV α} {f : α → FV β} {Q} (h : Calm γ₀ w₀ m Q) (g : ∀ a, Q a → Calm γ₀ w₀ (f a) P) : Calm γ₀ w₀ (m >>= f) P :=
  fun d w s => (h d w s).then fun a _ _ p => (g a p.2 _ _ p.1.2).mono fun _ _ _ q => ⟨⟨p.1.1.trans q.1.1, q.1.2⟩, q.2⟩
theorem bind {m : FV α} {f : α → FV β} (h : Calm γ₀ w₀ m) (g : ∀ a, Calm γ₀ w₀ (f a) P) : Calm γ₀ w₀ (m >>= f) P := h.then fun a _ => g a
theorem map {m : FV α} {f : α → β} (h : Calm γ₀ w₀ m) : Calm γ₀ w₀ (f <$> m) := fun d w s => .map (h d w s)
theorem fail : Calm γ₀ w₀ (StateT.lift (fromP V.fail)) P := fun _ _ _ => .fail
theorem failed {f : α → FV β} : Calm γ₀ w₀ (StateT.lift (fromP V.fail) >>= f) P := fun _ _ _ => .bind .fail
theorem get : Calm γ₀ w₀ StateT.get := fun _ _ s => .get ⟨⟨.refl, s⟩, trivial⟩
theorem ways : Calm γ₀ w₀ StateT.get fun d => ∀ ts, Mild (d.ways ts) := fun _ _ s => .get ⟨⟨.refl, s⟩, fun _ => s.ways ▸ .pure⟩
/-- Terms and vectors change. -/
theorem modifyGet {f : Descent.V → β × Descent.V} (h : ∀ d, d.Near (f d).2 ∧ (f d).2.shared ⊆ d.shared ∧ (f d).2.commitments = d.commitments) :
    Calm γ₀ w₀ (StateT.modifyGet f) := fun d _ s =>
  .modifyGet ⟨⟨(h d).1, s.intact, fun x m => s.shared x ((h d).2.1 m), (h d).2.2 ▸ s.tiles,
    let ⟨_, _, _, _, e⟩ := (h d).1; (congrArg (·.ways) e :).trans s.ways⟩, trivial⟩
theorem ite {c} [Decidable c] {m m' : FV β} (h : Calm γ₀ w₀ m P) (g : Calm γ₀ w₀ m' P) : Calm γ₀ w₀ (if c then m else m') P := by
  split <;> assumption
theorem lift {m : SV β} (h : ∀ w, Intact γ₀ w₀ w → wp m w fun b w' => Intact γ₀ w₀ w' ∧ P b) : Calm γ₀ w₀ (StateT.lift m) P :=
  fun _ w s => .lift (wp_mono (h w s.intact) fun _ _ q => ⟨⟨.refl, { s with intact := q.1 }⟩, q.2⟩)
theorem idle {m : OV β} (h : Idles m) : Calm γ₀ w₀ (StateT.lift (fromO m)) := lift fun _ ⟨⟨_, l, f⟩, e⟩ =>
  wp_fromO (wp_mono (h _ _ _ f.low.o) fun _ _ ⟨_, u, v⟩ =>
    have k := f.low.below u u.keeps v f.low.d.1 rfl rfl; have k := f.onLow k.1 rfl k.2.1; ⟨⟨⟨_, l.trans k.1, k.2⟩, e⟩, trivial⟩)
theorem mild {m : V β} (h : Mild m) : Calm γ₀ w₀ (StateT.lift (fromP m)) := idle fun _ _ _ f =>
  wp_lift (wp_mono (h _ f.state.1) fun _ _ ⟨_, g⟩ => ⟨_, (fine_gains f g).2, (fine_gains f g).1⟩)
theorem mapM {f : α → FV β} (h : ∀ a, Calm γ₀ w₀ (f a)) : Calm γ₀ w₀ (l.mapM f) := by
  induction l with
  | nil => exact pure
  | cons a l ih => rw [mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => pure
theorem forM {f : α → FV PUnit} (h : ∀ a, Calm γ₀ w₀ (f a)) : Calm γ₀ w₀ (l.forM f) := by
  induction l with
  | nil => exact pure
  | cons a l ih => exact (h a).bind fun _ => ih
theorem foldlM {f : β → α → FV β} {b} (h : ∀ b a, Calm γ₀ w₀ (f b a)) : Calm γ₀ w₀ (l.foldlM f b) := by
  induction l generalizing b with
  | nil => exact pure
  | cons a l ih => exact (h b a).bind fun _ => ih
theorem forIn {f : α → β → FV (ForInStep β)} {b} (h : ∀ a b, Calm γ₀ w₀ (f a b)) : Calm γ₀ w₀ (forIn l b f) := by
  induction l generalizing b with
  | nil => exact pure
  | cons a l ih => rw [forIn_cons]; exact (h a b).bind fun x => by cases x; exacts [pure, ih]
theorem list {m : FV β} {f} (h : Calm γ₀ w₀ m) (g : ∀ a l x, Calm γ₀ w₀ (f a l x)) : Calm γ₀ w₀ (List.rec m f l) := by cases l; exacts [h, g _ _ _]
theorem nat {m : FV β} {f n} (h : Calm γ₀ w₀ m) (g : ∀ a x, Calm γ₀ w₀ (f a x)) : Calm γ₀ w₀ (Nat.rec m f n) := by cases n; exacts [h, g _ _]
theorem none {m : FV β} {f : α → _} (h : Calm γ₀ w₀ m) : Calm γ₀ w₀ (Option.elim .none m f) := h
theorem known {a : α} {f : α → FV β} (h : Calm γ₀ w₀ (f a)) : Calm γ₀ w₀ (StateT.lift (fromP (Pure.pure a)) >>= f) := h
theorem elim {x : Option α} {m : FV β} {f} (h : Calm γ₀ w₀ m) (g : ∀ a, Calm γ₀ w₀ (f a)) : Calm γ₀ w₀ (x.elim m f) := by cases x; exacts [h, g _]
theorem defer {x} : Calm γ₀ w₀ (StateT.lift (fromD (deferTerm.V x))) := lift fun w s => wp_fromD <| by
  unfold deferTerm.V; refine wp_bind (wp_lift (wp_lift (wp_lift (wp_require fun _ => ?_))))
  generalize partition (fun f : FactorV => f.1.hasLink) _ = p
  obtain ⟨_ | ⟨⟨a, _ | _⟩, _ | _⟩, _⟩ := p <;> try exact wp_lift (wp_lift (wp_lift wp_fail))
  refine wp_bind (wp_modifyGet ?_); rw [show w.2.2.1.links = [] from s.2]; exact wp_lift (wp_lift (wp_lift wp_fail))
theorem rows {t p q} : Calm γ₀ w₀ (StateT.lift (rowValues.V t p q)) (·.entry = id) := lift fun w ⟨⟨_, l, f⟩, e⟩ goal k a => by
  have := wp_rowValues (t := t) (onPlace := p) (onLane := q) f goal (fun z v => if v.2.d = w.2.d then k z v else .fail)
    fun z v ⟨_, s, u, _⟩ => by
      split; exacts [a _ _ ⟨⟨⟨_, l.trans (s 0).later, (s 0).fine⟩, ‹_ = _› ▸ e⟩, u⟩, Judge.fail]
  have frame k : Layer.run (rowValues.V t p q) k w = Layer.run (rowValues.V t p q) (fun z v => k z (v.1, v.2.b, w.2.d, v.2.2.2)) w := rfl
  rw [frame] at this ⊢; simpa only [Low.d, if_true] using this
end Calm
macro "calm" ts:(colGt ident)* : tactic => `(tactic| repeat' (with_reducible_and_instances first
  | refine Calm.known ?_ | fail $[| refine Calm.then (by apply $ts) fun _ _ => ?_]* $[| apply $ts]*
  | refine Calm.bind ?_ fun _ => ?_ | exact Calm.pure trivial | exact Calm.fail | exact Calm.get | exact Calm.defer
  | (refine Calm.modifyGet fun _ => ?_; with_unfolding_all exact ⟨⟨_, _, _, _, rfl⟩, by simp, rfl⟩)
  | (refine Calm.mild ?_; first | apply mild_knownOn | apply mild_vectorOn | apply mild_evaluable | apply mild_dense | apply mild_publicSum
                                | apply mild_again | apply mild_switched | mild)
  | refine Calm.map ?_ | refine Calm.ite ?_ ?_ | refine Calm.mapM fun _ => ?_ | refine Calm.forM fun _ => ?_
  | refine Calm.foldlM fun _ _ => ?_ | refine Calm.forIn fun _ _ => ?_ | refine Calm.list ?_ fun _ _ _ => ?_
  | refine Calm.nat ?_ fun _ _ => ?_ | refine Calm.none ?_ | refine Calm.elim ?_ fun _ => ?_ | dsimp only [LiftSem.lift, ThrowSem.fail, id]))
theorem calm_addTerms ts : Calm γ₀ w₀ (addTerms.V ts) := by unfold addTerms.V unevaluated.V; calm
theorem calm_takeTerms ts : Calm γ₀ w₀ (takeTerms.V ts) := by unfold takeTerms.V; calm
theorem calm_batchIn a picks key : Calm γ₀ w₀ (batchIn.V a picks key) := by
  unfold batchIn.V newDraw.V; calm calm_addTerms
theorem calm_addAlike ts more : Calm γ₀ w₀ (addAlike.V ts more) := by unfold addAlike.V summedUp.V; calm
theorem calm_parted t g : Calm γ₀ w₀ (TermOf.parted.V t g) := by unfold TermOf.parted.V unevaluated.V; calm
theorem calm_shared t p q : Calm γ₀ w₀ (sharedRowValues.V t p q) (·.entry = id) := fun d w s => by
  unfold sharedRowValues.V; refine .bind (.get ?_); cases e : List.find? _ d.shared
  · exact (Calm.rows d w s).then fun z _ _ ⟨⟨n, s⟩, u⟩ => .modifyGet ⟨⟨n.like ⟨_, _, _, _, rfl⟩,
      { s with shared := forall_mem_cons.2 ⟨u, s.shared⟩ }⟩, u⟩
  · exact .pure ⟨⟨.refl, s⟩, s.shared _ (mem_of_find?_eq_some e)⟩
theorem calm_claimForm x t n a b : Calm γ₀ w₀ (claimForm.V x t n a b) := by
  unfold claimForm.V; calm calm_parted calm_shared
  exact fun _ f => wp_mono (wp_claim f (by simp only [*, id]; linear)) fun _ _ g => ⟨_, g.1⟩
theorem calm_claimRows c part {a b : ArrV} {n m} (ha : a.shape = [cardCount, n]) (hb : b.shape = [m]) x :
    Calm γ₀ w₀ (claimRows.V c part a b x) := .bind .get fun d => by
  cases d.commitments[c]?; exacts [.fail, .idle (idles_take _ _ ha hb _)]
theorem calm_handOn x : Calm γ₀ w₀ (handOn.V x) := by
  unfold handOn.V; refine .bind (.mild (.made .require)) fun _ => ?_
  cases x.factors.head!.1.kind <;> dsimp only
  case weight c _ _ _ =>
    refine fun d w s => .bind (.get ?_); cases e : d.commitments[c]?.bind Registered.tree.V
    · refine (?_ : Calm γ₀ w₀ _) d w s; rw [Option.elim]; calm calm_parted; exact calm_claimRows _ _ rfl rfl _
    · obtain ⟨q, a, b⟩ := Option.bind_eq_some_iff.1 e; exact Calm.idle (s.tiles c q a _ b x) d w s
  all_goals calm calm_claimForm calm_addTerms
theorem calm_planMove t plan : Calm γ₀ w₀ (planMove.V t plan) := by
  have := mild_again; unfold planMove.V; calm
theorem calm_moveAll ms : Calm γ₀ w₀ (moveAll.V ms) := by
  have move ss : Calm γ₀ w₀ (StateT.lift (fromO (move.V ss none false 1))) := .idle (.of fun _ _ _ => ⟨_, _, _, _, spec_floorMove (y := 0) (θ := 0)⟩)
  unfold moveAll.V age.V newDraw.V V.operands; calm move calm_addTerms
/-- **The descent**, for any constraints and words. -/
theorem calm_descend rules : Calm γ₀ w₀ (descend.V rules [] #[] pure) := by
  have wholes cuts : Calm γ₀ w₀ (batchInWholes.V [] cuts) := fun _ _ _ => .bind (.liftPure (.bind (.require fun e => by simp_all)))
  unfold descend.V followChosen.V follow.V followLine.V
  calm wholes Calm.ways calm_addTerms calm_takeTerms calm_batchIn calm_addAlike calm_handOn calm_planMove calm_moveAll
end Readable.Direct
