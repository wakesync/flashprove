-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The copies of the gauge of advice. -/
import Run.ChainCopies
import Gauge.Advice.Chain
namespace Readable.Kernel.Advice
open Lean Meta Elab Term Command Advised
instance (priority := high + 3) {β γ δ : Type} [Frozen (β → γ) δ] : Control (β → γ) := .whole _
scoped instance {α} [Control.Plain α] : Control.Plain (TermOf α) := {}
run_cmd for (n, i) in (← getEnv).constants.map₁.toList do
  if (`Readable.Advised).isPrefixOf n ∧ i.isInductive ∧ i.type == .sort 1 ∧ n != ``Advised.Chain.Start.V then elabCommand (← `(instance : Control.Plain $(mkIdent n) := {}))
-- Tables have no faster copies.
run_cmd for n in [``Advised.values, ``Advised.onZeros, ``Advised.onZero, ``Advised.onBoth, ``Advised.onPlaces, ``Advised.onPoint, ``Advised.onBlock] do
  elabCommand (← `(theorem $(mkIdent (`_root_ ++ n ++ `opened)) : True := trivial))
noncomputable section
open List
def plainly (s : Summand.V) : Summand := { s with known := s.known.map (·.1, fun _ => 0) }
def weightG (name : String) : StateT Relation.V V Atom.V := do (sought (·.name) name 6 (← StateT.get).weights).getDM (StateT.lift V.fail)
def hasG (s : Summand.V) := (plainly s).has
def degreesG (n : ℕ) (l : List Summand.V) := degrees n (l.map plainly)
def sizingG := delta% @sizedBy.V ⟨default⟩
def sizedG (fs : List FactorV) (v : Axis) : Axis := sizingG (fs.filter fun f => !f.1.masks.all (·.isEmpty)) v
run_meta copies [``weightG, ``hasG, ``degreesG, ``sizedG]
def _root_.Readable.Advised.weight.V.quick (_ : Setting) := weightG.quick
theorem _root_.Readable.Advised.weight.V.quick_eq : @weight.V = weight.V.quick := funext fun _ => .trans (by unfold weightG; simp only [sought_eq]; rfl) weightG.quick_eq
def _root_.Readable.Advised.Summand.has.V.quick (_ : Setting) := hasG.quick
theorem _root_.Readable.Advised.Summand.has.V.quick_eq : @Summand.has.V = Summand.has.V.quick := funext fun _ => hasG.quick_eq
def _root_.Readable.Advised.degrees.V.quick (_ : Setting) := degreesG.quick
theorem _root_.Readable.Advised.degrees.V.quick_eq : @degrees.V = degrees.V.quick := funext fun _ => .trans (by
  have a s : (plainly s).degreeAt = Summand.degreeAt.V s := by unfold Summand.degreeAt Summand.operands plainly; simp only [map_map]; rfl
  have b s : (plainly s).lastDegree = Summand.lastDegree.V s := by unfold Summand.lastDegree; rw [a]; unfold plainly; simp only [countP_map]; rfl
  funext n l c; simp only [degreesG, degrees, flatMap_map, map_map, any_map, Function.comp_def, a, b]; rfl) degreesG.quick_eq
def _root_.Readable.Advised.sizedBy.V.quick (_ : Setting) := sizedG.quick
theorem _root_.Readable.Advised.sizedBy.V.quick_eq : @sizedBy.V = sizedBy.V.quick := funext fun _ => .trans (by
  funext l v; unfold sizedG sizingG sizedBy.V; dsimp only; congr 3; induction l with | nil => rfl | cons f l ih =>
    rw [filter_cons, flatMap_cons, ih]; cases h : f.1.masks.all (·.isEmpty); · rfl
    refine append_left_eq_self.2 (ite_eq_left_iff.2 fun _ => ?_); cases e : (f.2.zip f.1.masks).lookup v with | none => rfl | some m =>
      obtain ⟨_, _, e, -⟩ := lookup_eq_some_iff.1 e
      exact isEmpty_iff.1 (all_eq_true.1 h m (of_mem_zip (e ▸ mem_append_right _ (.head _))).2)) sizedG.quick_eq
section
variable [Setting] (t : Grid.V) (f g : Form) (c d : ℚ)
def formG (l : Coefs) (other : Tensor.V) : Tensor.V := if ascends t.table.width l 0 then let axes := Grid.axes.V t
  ⟨axes, [⟨1, [({ (default : Atom.V) with id := t.table.id, name := t.table.name, axes, kind := .form t ⟨l.filter (·.2 ≠ 0), c⟩, reads := [t.table.id], masks := t.masks }, axes)]⟩]⟩ else other
def slowlyG := Grid.form.V
theorem formG_by {l coef} (h : ascends t.table.width l 0 → coef = total l) : Grid.form.V t coef c = formG t c l (slowlyG t coef c) := by
  unfold formG; split; swap; rfl
  rw [h ‹_›, Grid.form.V, range_eq_range', listed _ _ _ (zero_add _) ‹_›]; rfl
theorem formG_same : Grid.form.V t f.coef c = formG t c f.coefs (slowlyG t f.coef c) := formG_by _ _ fun h => funext fun _ => coef_eq h
theorem formG_add : Grid.form.V t (fun p => f.coef p + g.coef p) c = let s := slowlyG t (fun p => f.coef p + g.coef p) c
    cond (ascends t.table.width f.coefs 0 && ascends t.table.width g.coefs 0) (formG t c (merged f.coefs g.coefs) s) s := by
  cases h : _ && _; rfl
  exact formG_by _ _ fun _ => funext fun p => by rw [Bool.and_eq_true] at h; rw [total_merged, ← coef_eq h.1, ← coef_eq h.2]; rfl
theorem formG_mul : Grid.form.V t (fun p => d * f.coef p) c = formG t c (f.coefs.map fun q => (q.1, d * q.2)) (slowlyG t (fun p => d * f.coef p) c) :=
  formG_by _ _ fun h => funext fun p => by
    rw [← coef_eq h, Form.coef]; clear h; induction f.coefs with | nil => simp | cons q l ih => rw [map_cons, lookup_cons, lookup_cons]; cases p == q.1 <;> simp [ih]
end
/-- The copy of c starts from its value, rewritten. -/
def hasten (c : Name) : MetaM Unit := do
  let d ← getConstInfoDefn c; let me := Lean.mkConst c; let fast := c ++ `fast
  if (← getEnv).contains (c ++ `opened) then throwError "{c} has a copy"
  let rules ← [``formG_same, ``formG_add, ``formG_mul].foldlM (·.addConst · (post := false)) ({} : SimpTheorems)
  let (r, _) ← simp (← Core.betaReduce (← deltaExpand d.value (· == ``numbers.V))) (← Simp.mkContext { Simp.neutralConfig with failIfUnchanged := false } #[rules])
  addDecl (.defnDecl { d with name := fast, value := r.expr, all := [fast] }); copies [fast]
  addDecl (.defnDecl { d with name := c ++ `quick, value := mkConst (fast ++ `quick), hints := .abbrev, all := [c ++ `quick] })
  let value := mkApp6 (mkConst ``Eq.trans [1]) d.type me (mkConst fast) (mkConst (c ++ `quick)) (← r.getProof) (mkConst (fast ++ `quick_eq))
  addDecl (.thmDecl { name := c ++ `quick_eq, levelParams := [], type := ← mkEq me (mkConst (c ++ `quick)), value })
set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in run_meta do
  let users := (← getEnv).constants.map₁.toList.filterMap fun | (n, .defnInfo d) => if d.value.getUsedConstants.contains ``numbers.V then some (n, d.hints.getHeightEx) else none | _ => none
  ([``Tensor.add.V, ``Tensor.mul.V] ++ (users.mergeSort (·.2 ≤ ·.2)).map (·.1)).forM hasten
end
set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
run_meta copies [``Advised.Bfloat.plainText.V, ``Advised.Mixed.batchText.V]
end Readable.Kernel.Advice
