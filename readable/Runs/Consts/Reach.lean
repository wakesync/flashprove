-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Swift
/- Long lists in pieces, and rules that read weights within a layout's axes. -/
open Lean Elab Meta KL KL.Bridge KL.Spec KL.Ends
namespace Consts
theorem piece {α : Type} {l : List α} {p : α → Bool} (a k b : ℕ) (e : Nat.beq (a + k) b = true) (h : ((l.drop a).take k).all p = true) (t : (l.drop b).all p = true) : (l.drop a).all p = true := by
  cases Nat.eq_of_beq_eq_true e; rw [← List.take_append_drop k (l.drop a), List.all_append, h, List.drop_drop, t]; rfl
def yes (b : Expr) : MetaM Expr := do
  let name ← mkAuxDeclName `_piece; let t ← mkEq b (mkConst ``true)
  addDecl (.thmDecl { name, levelParams := [], type := t, value := reflBoolTrue }); pure (mkConst name)
/-- l.all p = true, in n pieces of k entries and the rest. -/
elab "pieces " n:num k:num : tactic => Tactic.withMainContext do
  let g ← Tactic.getMainGoal
  let some (_, b, _) := (← instantiateMVars (← g.getType)).eq? | throwError "l.all p = true"
  let_expr List.all α l p := b | throwError "l.all p = true"
  let (n, k) := (n.getNat, k.getNat); let drop a := mkApp3 (mkConst ``List.drop [0]) α (mkRawNatLit a) l; let all x := mkApp3 (mkConst ``List.all [0]) α x p
  let mut pf ← yes (all (drop (n * k)))
  for j in (List.range n).reverse do
    pf := mkAppN (mkConst ``piece) #[α, l, p, mkRawNatLit (j * k), mkRawNatLit k, mkRawNatLit (j * k + k), reflBoolTrue,
      ← yes (all (mkApp3 (mkConst ``List.take [0]) α (mkRawNatLit k) (drop (j * k)))), pf]
  g.assign (← mkExpectedTypeHint pf (← g.getType))

/-- By layer, the names of weights with the tops of their axes. -/
abbrev Axes := List (ℕ × List (String × List ℕ))
def Axes.of (laid : List Entry) : Axes := let all := freed laid; (all.map (·.n.layer)).eraseDups.map fun i => (i, (all.filter (·.n.layer = i)).map fun x => (x.n.key, tops x.axes))
variable (A : Axes)
def Axes.Lie (laid : List Entry) : Prop := ∀ q ∈ A, ∀ y ∈ q.2, ∃ x ∈ freed laid, x.n = ⟨.weight, q.1, y.1⟩ ∧ tops x.axes = y.2
def Axes.holds (i : ℕ) (key : String) (l : List ℕ) : Bool := (A.lookup i).any fun own => (own.lookup key).any fun s => List.Forall₂ (· ≤ ·) l s
def Axes.on (n : Nm) (ixs : List Spec.Ix) : Bool := n.kind != .weight || A.holds n.layer n.key (ixs.map Spec.Ix.top)
def Axes.inside : Ex → Bool
  | .leaf n ixs => A.on n ixs
  | .add a b | .mul a b => Axes.inside a && Axes.inside b
  | .sum _ a => Axes.inside a
  | _ => true
variable {A} {laid : List Entry}
theorem looked {α β} [BEq α] [LawfulBEq α] {l : List (α × β)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := let ⟨_, _, e, _⟩ := List.lookup_eq_some_iff.1 h; e ▸ List.mem_append_right _ (.head _)
theorem Axes.held (h : A.Lie laid) {i key l} (c : A.holds i key l) : ∃ x ∈ freed laid, x.n = ⟨.weight, i, key⟩ ∧ List.Forall₂ (· ≤ ·) l (tops x.axes) := by
  simp only [holds, Option.any_eq_true, decide_eq_true_eq] at c; obtain ⟨o, a, s, b, c⟩ := c
  obtain ⟨x, m, n, e⟩ := h _ (looked a) _ (looked b); exact ⟨x, m, n, e ▸ c⟩
theorem Axes.on_ok (h : A.Lie laid) {n ixs} (c : A.on n ixs) : onAxes (freed laid) n ixs := decide_eq_true <| or_iff_not_imp_left.2 fun k => by
  obtain ⟨_, _, _⟩ := n; cases not_not.1 k; exact held h c
theorem Axes.inside_ok (h : A.Lie laid) : ∀ {a}, A.inside a → insideEx (freed laid) a
  | .leaf .., c => on_ok h c
  | .add .., c | .mul .., c => Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 c).imp (inside_ok h) (inside_ok h))
  | .sum _ a, c => inside_ok h (a := a) c
  | .num _, _ | .tie .., _ => rfl
structure Axes.Reach (A : Axes) (R : Rules) (sets : List Among) : Prop where
  zero : R.zero.all A.inside = true
  bits : R.bits.all (·.1.table.kind ≠ .weight) = true
  within : R.within.all (fun q => A.on q.1 q.2.1) = true
  sets : sets.all (fun q => A.on ⟨.weight, q.layer, q.key⟩ (q.ixs ++ [.num 3])) = true
theorem Axes.Reach.within_axes {R sets} (c : A.Reach R sets) (h : A.Lie laid) : withinAxes laid R sets := decide_eq_true
  ⟨List.all_eq_true.2 fun _ m => inside_ok h (List.all_eq_true.1 c.1 _ m), c.2, List.all_eq_true.2 fun _ m => on_ok h (List.all_eq_true.1 c.3 _ m), List.all_eq_true.2 fun _ m => on_ok h (List.all_eq_true.1 c.4 _ m)⟩
/-- The test, for a layout in any order. -/
def Axes.lie (A : Axes) (laid : List Entry) : Bool := A.all fun q => let own := (freed laid).filter (·.n.layer == q.1); q.2.all fun y => own.any fun x => x.n.key == y.1 && tops x.axes == y.2
theorem Axes.lie_ok (c : A.lie laid) : A.Lie laid := fun q m y k => by
  obtain ⟨x, a, b⟩ := List.any_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 c q m) y k); obtain ⟨a, l⟩ := List.mem_filter.1 a
  simp only [Bool.and_eq_true, beq_iff_eq] at b l; exact ⟨x, a, by rw [← l, ← b.1, ← (of_decide_eq_true (List.mem_filter.1 a).2).1], b.2⟩

/-- Public data of the one-time rules. -/
def Small (D : Data) : Prop := ∀ q ∈ D, q.1.kind = .data ∧ allIn q.2.1 fun l => |q.2.2 l| ≤ 2 ^ 126
theorem allIn_of {f : List ℕ → Bool} (h : ∀ l, f l) : ∀ s, allIn s f
  | [] => h _ | _ :: s => List.all_eq_true.2 fun _ _ => allIn_of (fun _ => h _) s
theorem Small.of {D : Data} (c : D.all (fun q => q.1.kind == .data && allIn q.2.1 fun l => |q.2.2 l| ≤ 2 ^ 126) = true) : Small D := fun q m => by simpa using List.all_eq_true.1 c q m
theorem Small.append {D D'} (a : Small D) (b : Small D') : Small (D ++ D') := List.forall_mem_append.2 ⟨a, b⟩
theorem ends_small (S : Ends.Model) : Small S.onceData := by
  simp only [Small, Ends.Model.onceData, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨trivial, allIn_of (fun _ => ?_) _⟩, ⟨trivial, allIn_of (fun _ => ?_) _⟩, ⟨trivial, allIn_of (fun _ => ?_) _⟩, trivial, allIn_of (fun _ => by simp) _⟩ <;> split_ifs <;> simp

/-- Maps from lists: the last entry of a key counts. -/
theorem ofList_get {α β} [BEq α] [LawfulBEq α] [Hashable α] (l : List (α × β)) (k) : (Std.HashMap.ofList l)[k]? = l.reverse.lookup k := by
  have (m : Std.HashMap α β) : (m.insertMany l)[k]? = (l.reverse.lookup k).or m[k]? := by
    induction l generalizing m with
    | nil => simp
    | cons q l ih => obtain ⟨a, b⟩ := q; rw [Std.HashMap.insertMany_cons, ih, List.reverse_cons, List.lookup_append, Std.HashMap.getElem?_insert, Option.or_assoc, List.lookup_cons, BEq.comm]; cases k == a <;> simp
  rw [Std.HashMap.ofList_eq_insertMany_empty, this]; simp
def twins (laid : List Entry) : Names := let all := ((freed laid).flatMap fun x => [x.n, «twin» x.n]); let key (n : Nm) := (n.kind == .data, n.layer, n.key)
  ⟨⟨all⟩, fun n => ((all.map key).zipIdx.reverse.lookup (key n)).getD 0⟩
@[swift] theorem twins_eq : @Bridge.twins = @twins := by funext laid; simp only [Bridge.twins, twins, Std.HashMap.getD_eq_getD_getElem?, ofList_get]
end Consts
