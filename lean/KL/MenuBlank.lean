-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuBlank.lean: matrices of zeros in a given shape have the menu's format, by a check of values. -/
import KL.MenuTotal
import KL.MenuShapes
import KL.ModelBlankOk
import KL.SpecFew
import KL.NarrowBody
namespace KL.Menu
open Finset Spec Ends
/-- A constant, or on the first axis x at n entries of each period, from start on. -/
structure Laid where
  (name : Nm) (shape : List ℕ) (x : ℤ) (n period start : ℕ)
namespace Laid
variable (q : Laid)
def top : ℕ := q.shape.headD 0
def axes : List Var := q.shape.mapIdx fun i n => ⟨n, i⟩
def value : Ex := let a : Var := ⟨q.top / q.period, 1⟩; let u : Var := ⟨q.n - 1, 2⟩; if q.n = 0 then .num q.x else .num q.x * .sums [a, u] (.tie (var ⟨q.top, 0⟩) ⟨q.start, [(q.period, a), (1, u)]⟩)
def level : Level := if q.n = 0 then (q.x, []) else (0, (List.range (if q.top < q.period then q.start + q.n else q.top + 1)).map fun j => if q.start ≤ j % q.period ∧ j % q.period < q.start + q.n then q.x else 0)
def ok : Bool := q.name.kind = .weight ∧ q.axes.Nodup ∧ |q.x| ≤ 2 ^ 100 ∧ (q.n ≠ 0 → q.shape = q.top :: q.shape.tail ∧ q.start + q.n ≤ q.period)
variable {q} {W : World}
theorem val_value (h : q.n ≠ 0 ∧ q.start + q.n ≤ q.period) (e) : let j := e ⟨q.top, 0⟩; q.value.val W e = if j / q.period ≤ q.top / q.period ∧ q.start ≤ j % q.period ∧ j % q.period < q.start + q.n then q.x else 0 := by
  have p : 0 < q.period := by omega
  have k {j a u} (m : u < q.n - 1 + 1) : j = q.start + (q.period * a + u) ↔ j / q.period = a ∧ q.start ≤ j % q.period ∧ j % q.period - q.start = u := by
    rw [show (_ ≤ _ ∧ _) ↔ j % q.period = q.start + u by omega, Nat.div_mod_unique p]; omega
  simp [-sum_boole, value, h.1, Aff.val, var]
  rw [sum_congr rfl fun _ _ => sum_congr rfl fun _ m => if_congr (k (mem_range.1 m)) rfl rfl]
  simp [-sum_boole, ite_and, Nat.le_sub_one_iff_lt (Nat.pos_of_ne_zero h.1)]
  split_ifs <;> first | rfl | omega
theorem lies {b} (k : q.ok) (h : Lies b W) (m : (q.name, q.axes, q.value) ∈ b) (l) (hl : List.Forall₂ (· ≤ ·) l (tops q.axes)) : W q.name l = q.level.at [l.headD 0] := by
  obtain ⟨-, u, s, z⟩ := of_decide_eq_true k
  obtain ⟨e, he, rfl⟩ := exists_env u hl
  by_cases n : q.n = 0; · exact (h.at m (by simpa [value, n] using s) he).trans (by simp [value, level, n, Level.at])
  have v := val_value (W := W) ⟨n, (z n).2⟩; have : e ⟨q.top, 0⟩ ≤ q.top := he _
  rw [h.at m (fun e => by rw [v]; split_ifs; exacts [s, by simp]) he, v, axes, (z n).1]
  simp only [level, n, if_false, Level.at, List.mapIdx_cons, List.map, List.headD_cons, List.getLastD_cons, List.getLastD_nil, List.getD_eq_getElem?_getD, List.getElem?_map, Nat.div_le_div_right this, true_and]
  by_cases c : e ⟨q.top, 0⟩ < if q.top < q.period then q.start + q.n else q.top + 1; · simp [c]
  rw [List.getElem?_eq_none (by simpa using c), if_neg (by split_ifs at c; exacts [by rw [Nat.mod_eq_of_lt (by omega)]; omega, by omega])]; rfl
end Laid
def leaves (kind : Kind) : Ex → List (Nm × List Ix) → List (Nm × List Ix)
  | .leaf n ixs, l => if n.kind = kind then (n, ixs) :: l else l
  | .add a b, l | .mul a b, l => leaves kind a (leaves kind b l) | .sum _ a, l => leaves kind a l | _, l => l
def tag (n : Nm) : ℕ × String := (n.layer, n.key)
abbrev Table (α : Type) := Std.HashMap (ℕ × String) α
variable (R : Rules) (l : Array (Nm × List ℕ × Level)) (at' : Table ℕ)
def levelOf (n : Nm) : Option (List ℕ × Level) := (l[at'.getD (tag n) 0]?.filter (·.1 = n)).map (·.2)
def lastOf (n : Nm) : Option (List ℕ × Level) := (levelOf l at' n).filter fun x => x.2.2 = [] ∨ x.1.length = 1
def core : Ex → Ex | .mul (.leaf ..) a | .mul (.mul (.leaf ..) (.leaf ..)) a | .mul (.num 1) a => core a | a => a
def advice (A : Table Level) (n : Nm) : Level := A.getD (tag n) (if n.key ∈ ["q/root", "k/root", "wide/q/root", "wide/k/root"] then 2 ^ 40 else 0, [])
/-- Untrusted: what a rule lacks goes into its limbs. -/
@[noinline] def lacks : Table Level := .ofList (R.zero.filterMap fun a => (leaves .cell a []).getLast?.bind fun (n, ixs) => let f := Ex.flat (lastOf l at') (advice {})
  match [a, core a].findSome? (f ⟨0, 99⟩ 0), ixs.getLast? with
  | some x, _ => if x = 0 then none else some (tag n, x, []) | _, some (.on [v]) => some (tag n, 0, (List.range (min v.top 99 + 1)).map fun k => (f v k (core a)).getD 0) | _, _ => none)
@[noinline] def flatWith (A : Table Level) : Bool := R.flat (lastOf l at') (advice A)
@[noinline] def flatly : Bool := flatWith R l at' (lacks R l at')
variable [Depth] (fs : List Family) (s : Shape) (X : Narrow.More)
omit [Depth] in
/-- In a long class the scale of heads' outputs has a floor. -/
def floored : List (String × ℤ) := [("ints/family", ""), ("wide/family", "wide/")].flatMap fun (family, h) => if family ∈ s.on 0 then (h ++ "words/o", 2 ^ 41) :: [h ++ "ints/peak", "first " ++ h ++ "words/peak"].map (·, 8192) else []
/-- Untrusted: the weights that the rules read. -/
def laidBy (R : Rules) : Array Laid :=
  let least : Table ℤ := .ofList (R.within.map fun q => (tag q.1, max q.2.2.1 0))
  let runs : Table ℕ := .ofList ((masks fs).flatMap fun m => [((m.layer, m.key), s.count m / m.grain), (tag m.name, s.count m)])
  let shapes := ((R.zero ++ R.within.map fun q => Ex.leaf q.1 q.2.1).foldr (leaves .weight) []).foldl (fun (h : Table (Nm × List ℕ)) q => let t := q.2.map Ix.top; h.alter (tag q.1) fun x => some (q.1, x.elim t (·.2.zipWith max t))) {}
  let none : Table Unit := .ofList (R.zero.filterMap fun | .add (.leaf n _) (.num 0) => some (tag n, ()) | _ => .none)
  shapes.toArray.map fun (k, n, t) => if none.contains k then ⟨n, t, 0, 0, 1, 0⟩ else let run (c period : ℕ) : Laid := ⟨n, t, min c 1, c, period, 0⟩; let words := (if Depth.reach.long then floored s else []) ++ s.words k.1
    if k.2 = "live/experts" then run (runs.getD (0, "mask/expert0*") 0) 64 else if let some x := words.lookup ("from " ++ k.2) then ⟨n, t, 1, t.headD 0 / 256 + 1, t.headD 0 + 1, x.toNat⟩ else match runs[k]?, words.lookup ("first " ++ k.2) with
      | some c, _ => run c (t.headD 0 + 1) | _, some x => ⟨n, t, x, 1, 8, 0⟩ | _, _ => ⟨n, t, if k.2.startsWith "mask/" ∧ s.isOn k.1 k.2 then 1 else (words.lookup k.2).getD (least.getD k 0), 0, 1, 0⟩
def laid : Array Laid := laidBy fs s ((body fs).narrowed X).once
def blank (s : Shape := .least) (X : Narrow.More := {}) : Blank := (laid fs s X).toList.map fun q => (q.name, q.axes, q.value)
@[noinline] def shaped : Bool := (∀ m ∈ masks fs, levelOf l at' m.name = some ([m.axis.top], 0, .replicate (s.count m) 1)) ∧
  ∀ i ≤ layers, ∀ k ∈ switches fs i, levelOf l at' ⟨.weight, i, k⟩ = some ([0], if s.isOn i k then 1 else 0, [])
def along (shape : List ℕ) : List Var := shape.mapIdx fun i n => ⟨n, i⟩
theorem along_at {shape l} {f : List ℕ → ℤ} (h : every (fun e => |f ((along shape).map e)| ≤ 1) (along shape) 0) (hl : List.Forall₂ (· ≤ ·) l shape) : |f l| ≤ 1 := by
  have n : (along shape).Nodup := .of_map (·.name) (by simpa [along, List.mapIdx_eq_zipIdx_map, Function.comp_def, List.range_eq_range'.symm] using List.nodup_range)
  obtain ⟨e, he, rfl⟩ := exists_env n (show List.Forall₂ _ l (tops (along shape)) by simpa [along, tops, List.mapIdx_eq_zipIdx_map, Function.comp_def] using hl)
  obtain ⟨x, p, q⟩ := every_at he n h; rw [List.map_congr_left (g := x) fun v m => by rw [q, if_pos m]]; exact of_decide_eq_true p
def plain (s : Shape := .least) (X : Narrow.More := {}) : Bool := let D := ((body fs).narrowed X).onceData; let R := ((body fs).narrowed X).once; let all := laid fs s X
  let l := all.map fun q => (q.name, tops q.axes, q.level); let at' := .ofList (all.toList.zipIdx.map fun q => (tag q.1.name, q.2))
  ((∀ q ∈ all, q.ok) ∧ shaped l at' fs s ∧ flatly (R.eased (levelOf l at') (·.key ∈ ["wide/words/last", "wide/words/rule"])) l at') ∧ (∀ q ∈ D, q.1.kind = .data ∧ (D.find? (·.1 = q.1)).map (·.2.1) = some q.2.1) ∧ (D.map (·.1)).Nodup ∧ ∀ q ∈ X.data, every (fun e => |q.2.2 ((along q.2.1).map e)| ≤ 1) (along q.2.1) 0
theorem blank_format {fs s X W} (P : ∀ W, Based (body fs).onceData W → (body fs).once.Hold W → (body fs).Format W.weights) (c : plain fs s X) (le : ∀ q ∈ (body fs).onceData, ∀ l, List.Forall₂ (· ≤ ·) l q.2.1 → |q.2.2 l| ≤ 1) (h : Lies (blank fs s X) W) : ((body fs).narrowed X).Format W.weights ∧ s.Has fs W.weights := by
  obtain ⟨⟨ok, a, c⟩, k, one, le'⟩ := of_decide_eq_true c
  obtain ⟨V, b, e⟩ := based_of h.1 k one (List.forall_mem_append.2 ⟨le, fun q m _ => along_at (le' q m)⟩)
  have K {at'} (n x) (f : levelOf ((laid fs s X).map fun q => (q.name, tops q.axes, q.level)) at' n = some x) (l) (hl : List.Forall₂ (· ≤ ·) l x.1) : V n l = x.2.at [l.headD 0] := by
    obtain ⟨_, g, rfl⟩ := Option.map_eq_some_iff.1 f
    obtain ⟨g, u⟩ := Option.filter_eq_some_iff.1 g
    obtain ⟨q, m, rfl⟩ := Array.mem_map.1 (Array.mem_of_getElem? g); obtain rfl := of_decide_eq_true u
    rw [← Laid.lies (ok q m) h (List.mem_map_of_mem (Array.mem_toList_iff.2 m)) l hl]
    have := (of_decide_eq_true (ok q m)).1; dsimp only; generalize q.name = n at this; cases n; cases this; exact congrFun (congrFun₂ e ..) l
  obtain ⟨U, b, y, H⟩ := Rules.flat_passes (fun n x f l hl => by
    obtain ⟨f, z⟩ := Option.filter_eq_some_iff.1 f
    rw [K n x f l hl]; obtain z | z := of_decide_eq_true z; · simp [Level.at, z]
    obtain ⟨_, rfl⟩ := List.length_eq_one_iff.1 (hl.length_eq.trans z); rfl) b (fun q m => by simp [k q m]) c
  replace H := Rules.of_eased (fun ⟨_, _, _⟩ x f k l hl => by cases k; exact (congrFun (congrFun₂ y ..) l).trans (K _ x f l hl)) H
  replace a := of_decide_eq_true a
  exact e ▸ ⟨y ▸ Body.narrowed_format P U b H, fun m x j hj => (K _ _ (a.1 m x) _ (.cons hj .nil)).trans (by simp [Level.at, List.getElem?_replicate]; split_ifs <;> rfl), fun i hi k x => K _ _ (a.2 i hi k x) _ (.cons le_rfl .nil)⟩
end KL.Menu
