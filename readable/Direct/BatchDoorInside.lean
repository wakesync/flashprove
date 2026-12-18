-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- At all settings, the rules of the function in integers read own arrays inside their shapes. -/
import Direct.BatchDoorTotal
namespace Readable.Roll
open KL KL.Spec KL.Ends Lean Meta Elab Tactic
variable {T : Ends.Terms} {own : Shapes} {α β : Type} {P : β → Prop}
structure All (P : β → Prop) (l : List β) : Prop where all : ∀ z ∈ l, P z
structure Near (T own) (x : Spec.Ex) : Prop where near : exInside T own x
structure Nears (T own) (R : Rules) : Prop where near : ownInside T own R
theorem All.nil : All P [] := ⟨nofun⟩
theorem All.cons {a l} (h : P a) (g : All P l) : All P (a :: l) := ⟨List.forall_mem_cons.2 ⟨h, g.1⟩⟩
theorem All.append {k l} (h : All P k) (g : All P l) : All P (k ++ l) := ⟨List.forall_mem_append.2 ⟨h.1, g.1⟩⟩
theorem All.map {f : α → β} {l : List α} (h : ∀ a, P (f a)) : All P (l.map f) := ⟨List.forall_mem_map.2 fun a _ => h a⟩
theorem both_options {f : α → β} {o : Option α} {x} (g : P x) (h : ∀ a, P (f a)) : P (o.elim x f) := by cases o; exacts [g, h _]
namespace Near
variable {a b : Spec.Ex}
theorem num {c} : Near T own (.num c) := ⟨rfl⟩
theorem tie {x y} : Near T own (.tie x y) := ⟨rfl⟩
theorem leaf {n ixs} (h : n.kind ≠ .own) : Near T own (.leaf n ixs) := ⟨decide_eq_true (absurd · h)⟩
theorem add (h : Near T own a) (g : Near T own b) : Near T own (a + b) := ⟨Bool.and_eq_true_iff.2 ⟨h.1, g.1⟩⟩
theorem mul (h : Near T own a) (g : Near T own b) : Near T own (a * b) := ⟨Bool.and_eq_true_iff.2 ⟨h.1, g.1⟩⟩
theorem sub (h : Near T own a) (g : Near T own b) : Near T own (a - b) := h.add (num.mul g)
theorem summed {v} (h : Near T own a) : Near T own (.sum v a) := ⟨h.1⟩
theorem sums {vs} (h : Near T own a) : Near T own (a.sums vs) := by induction vs; exacts [h, summed ‹_›]
theorem total : ∀ {l}, All (Near T own) l → Near T own (.total l)
  | [], _ => num
  | _ :: _, h => add (h.1 _ (.head _)) (total ⟨fun z m => h.1 z (.tail _ m)⟩)
theorem form {t : Spec.Cell} (h : t.table.kind ≠ .own) {cs first} : Near T own (t.form first cs) := by
  induction cs generalizing first; exacts [num, (num.mul (leaf h)).add (by apply_assumption)]
end Near
theorem Nears.mk' {z b w} (x : All (Near T own) z) (y : All (·.1.table.kind ≠ .own) b) (u : All (·.1.kind ≠ .own) w) : Nears T own ⟨z, b, w⟩ :=
  ⟨by simpa only [ownInside, Bool.and_eq_true, List.all_eq_true, List.forall_mem_append, List.forall_mem_map, decide_eq_true_eq] using
    ⟨fun a m => (x.1 a m).1, y.1, u.1⟩⟩
theorem Nears.all {l} (h : All (Nears T own) l) : Nears T own (.all l) := by
  have k R m := (h.1 R m).1
  simp only [ownInside, Bool.and_eq_true, List.all_eq_true, List.forall_mem_append, List.forall_mem_map, decide_eq_true_eq] at k
  exact .mk' ⟨List.forall_mem_flatMap.2 fun R m a u => ⟨(k R m).1 a u⟩⟩ ⟨List.forall_mem_flatMap.2 fun R m => (k R m).2.1⟩
    ⟨List.forall_mem_flatMap.2 fun R m => (k R m).2.2⟩
theorem Nears.append {a b} (h : Nears T own a) (g : Nears T own b) : Nears T own (a ++ b) := by
  simpa only [Rules.all, List.flatMap_cons, List.flatMap_nil, List.append_nil] using! Nears.all (.cons h (.cons g .nil))
theorem both_cases {c} [Decidable c] {a b} (h : c → P a) (g : ¬c → P b) : P (ite c a b) := iteInduction h g
/-- One step, by the head of the goal's last argument. -/
elab "nearer" more:ident* : tactic => withMainContext do
  let g ← getMainGoal; let goal := (← instantiateMVars (← g.getType)).headBeta; let P := goal.appFn!; let x := goal.appArg!.headBeta
  let head := x.getAppFn.constName?.getD .anonymous
  let by' (c : Lean.Name) := do replaceMainGoal (← g.apply (← mkConstWithFreshMVarLevels c))
  if let some c := [(``ite, ``both_cases), (``Option.elim, ``both_options)].lookup head then
    return ← replaceMainGoal (← g.apply (← mkAppOptM c ((if c == ``both_cases then #[] else #[some (x.getArg! 0)]) ++ #[none, some P])))
  if let some c := more.find? (head.isStr && ·.getId.getString! == "near_" ++ head.getString!) then return ← by' (← resolveGlobalConstNoOverload c)
  if let some c := [(``List.nil, ``All.nil), (``List.cons, ``All.cons), (``List.map, ``All.map), (``HAdd.hAdd, ``Near.add), (``HMul.hMul, ``Near.mul),
      (``HAppend.hAppend, if P.isAppOf ``All then ``All.append else ``Nears.append), (``HSub.hSub, ``Near.sub), (``Spec.Ex.sum, ``Near.summed),
      (``Spec.Ex.num, ``Near.num), (``OfNat.ofNat, ``Near.num), (``Spec.Ex.tie, ``Near.tie), (``Spec.Ex.leaf, ``Near.leaf), (``Spec.Ex.sums, ``Near.sums),
      (``Spec.Ex.total, ``Near.total), (``Spec.Cell.form, ``Near.form), (``Rules.all, ``Nears.all), (``Rules.mk, ``Nears.mk')].lookup head then return ← by' c
  if head == ``Model.own then throwError "an own array"
  let y ← whnfCore x
  let some y ← if y != x then pure (some y) else unfoldDefinition? x | throwError "nothing to unfold"
  replaceMainGoal [← g.replaceTargetDefEq (mkApp P y)]
macro "near" more:ident* : tactic => `(tactic| repeat' first
  | (show _ ≠ _; first | exact Kind.noConfusion | (apply_assumption -exfalso; done)) | (intro _; try contradiction)
  | (with_reducible apply_assumption -exfalso; done) | nearer $more* | split)
variable {t : Spec.Cell} (h : t.table.kind ≠ .own)
include h
theorem near_stepRules {n l first} : All (Near T own) (Ten.stepRules t n first l) := by
  induction l generalizing first <;> unfold Ten.stepRules <;> near
theorem near_stepValue {n l first} : Near T own (Ten.stepValue t n first l) := by
  induction l generalizing first <;> unfold Ten.stepValue <;> near
omit h
theorem near_block [Ten.Dims] {L B i} : Nears T own (Ten.block L B i) := by
  unfold Ten.block Ten.innerTable Ten.Norm.inner; cases L.router <;> simp only [Option.map, Option.elim] <;> near near_stepRules near_stepValue
theorem near_layer {S B i r} : Nears T own (@Ten.layer S B i r) := by near near_block
theorem near_marks {S B k} : Near T own ((tenLimits S).marks B k) := by unfold tenLimits; dsimp only; split <;> near
theorem near_promised {S B} : Nears T own ((Ten.honest S).promised B) := by near
section
variable {S : Ends.Model} (out : S.body.outName.kind ≠ .own) (probed : ∀ i, (S.body.probedName i).kind ≠ .own)
  (capped : ∀ i, Near T own (S.body.cappedEx S.toBatch i)) (marks : ∀ k, Near T own (S.limits.marks S.toBatch k))
theorem near_excess : Near T own S.excess := by near
include out
theorem near_verdictRules : Nears T own S.verdictRules := by near near_excess
include probed capped marks in
theorem near_guardRules : Nears T own S.guardRules := by near near_verdictRules
/-- The shapes of the own arrays. -/
def ownShape (S : Ends.Model) (k : String) : List ℕ :=
  if k ∈ ["number", "reveal"] then [(if S.packed then S.spans else 1) * (S.cards * S.slots) - 1] else if k ∈ ["G", "K", "verdict"] then []
    else if k = "D" then [S.rows - 1, S.lines - 1] else [S.rows - 1]
def Cut (S : Ends.Model) (own : Shapes) : Prop :=
  ∀ k ∈ S.toTerms.keys, ∃ q ∈ own, S.toTerms.keys.getD ((own.map (·.1)).idxOf q.1) "" = k ∧ q.2 = ownShape S k
include probed capped marks in
set_option maxHeartbeats 1600000 in
theorem near_rules (body : Nears S.toTerms own (S.body.rules S.toBatch)) (cold : S.heats = 0) (cut : Cut S own) (e : T = S.toTerms)
    (some : 0 < S.cards ∧ 0 < S.slots ∧ 0 < S.spans) : Nears T own S.rules := by
  subst e; (near near_guardRules)
  all_goals
    refine ⟨decide_eq_true fun _ => (cut _ (by unfold Terms.keys; split <;> first | decide +kernel | contradiction)).imp fun q => .imp_right (.imp_right fun e => ?_)⟩
    simp [e, ownShape, topOf, KL.volume, KL.tops, Nat.sub_add_cancel, Nat.succ_le_iff, mul_comm, mul_left_comm, *]
end
theorem ten_inside {S B q} : let D := (Model.ofTen S).at B q; 0 < B.cards ∧ 0 < B.slots ∧ 0 < B.spans → D.heats = 0 → Cut D own →
    ownInside D.toTerms own (D.branch.rules ++ (Ten.honest S).promised B) := fun ok cold cut => by
  refine (Nears.append (near_rules Kind.noConfusion (fun _ => Kind.noConfusion) (fun _ => ?_) (fun _ => ?_) ?_ cold cut rfl ok) near_promised).1
  · near
  · exact near_marks
  · near near_layer
set_option maxHeartbeats 1600000 in
theorem every_inside {S P n B q} : let D := (Model.ofEvery S P n).at B q; 0 < B.cards ∧ 0 < B.slots ∧ 0 < B.spans → D.heats = 0 → Cut D own →
    ownInside D.toTerms own (D.branch.rules ++ (Every.honest S P).promised B) := fun ok cold cut => by
  refine (Nears.append (near_rules Kind.noConfusion (fun _ => Kind.noConfusion) (fun _ => ?_) (fun _ => ?_) ?_ cold cut rfl ok) ?_).1
  · near
  · show Near _ _ ((spreadLimits S P).marks ..); unfold spreadLimits; split; (near); exact near_marks
  · near near_block
  · near
end Readable.Roll
