-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A play leads to its last script. -/
import Direct.Tree
import KL.PublicOps
noncomputable section
namespace Readable.Direct
open KL Function
def _root_.Readable.Toss.counts (t : Toss) : List ℕ := t.runs.toList.map (·.1)
namespace Script
variable (inputs : List Var × List KL.Term) (c : Script)
def indexed (n length rows : ℕ) : List Step := let i : Var := ⟨n - 1, 0⟩; let r : Var := ⟨rows - 1, 1⟩; let c : Var := ⟨length - 1, 2⟩
  [.define indexWord [i, r] [Public.encoding dom c i r, one (leaf indexErrors [i, r])], .define indexAns [⟨1, 0⟩, r] [Public.encoding indexZ c ⟨1, 0⟩ r]]
def front : List Step := match c.indexSteps.toList.getLast? with
  | some (.define _ [column, row] _) => c.indexSteps.toList ++ indexed c.positions (column.top + 1) (row.top + 1)
  | _ => []
/-- All steps: the index with its word and answers, and the circuit's inputs at their place. -/
def lines : List Step := c.front ++ match c.delegated with
  | none => c.steps.toList
  | some (n, X) => c.steps.toList.take n ++ .define X.inputs.head! inputs.1 inputs.2 :: c.steps.toList.drop n
def Placed : Prop := ∀ q ∈ c.delegated, q.1 ≤ c.steps.size
theorem lines_emit {c : Script} (h : c.Placed) (x) : (c.emit x).lines inputs = c.lines inputs ++ [x] := by
  unfold lines; rw [show (c.emit x).front = c.front from rfl, show (c.emit x).delegated = c.delegated from rfl]
  rcases e : c.delegated with _ | ⟨n, X⟩
  · simp [emit]
  · have : n ≤ c.steps.toList.length := h _ e
    simp only [emit, Array.toList_push, List.take_append_of_le_length this, List.drop_append_of_le_length this, List.append_assoc, List.cons_append]
theorem hot_emit (x) : (c.emit x).hot = match x with | .draw => true | .send .. | .commit .. => false | _ => c.hot := Array.foldl_push ..
theorem cold {c : Script} (h : ∀ x ∈ c.steps, x matches .define ..) : c.hot = false := by
  refine Array.foldl_induction (fun _ b => b = false) rfl fun i b e => ?_
  have := h c.steps[i] (by simp); revert this; cases c.steps[i] <;> simp [e]
structure Later (c d : Script) : Prop where
  placed : d.Placed
  lines : ∀ inputs, c.lines inputs <+: d.lines inputs
  size : c.tosses.size ≤ d.tosses.size
  toss : ∀ t < c.tosses.size, c.tosses[t]!.counts <+: d.tosses[t]!.counts ∧ c.tosses[t]!.risks.toList <+: d.tosses[t]!.risks.toList ∧
    ∀ q ∈ c.tosses[t]!.made, q ∈ d.tosses[t]!.made
  checks : ∀ x ∈ c.checks, x ∈ d.checks
  notes : ∀ x ∈ c.notes, x ∈ d.notes
  foretold : ∀ k, ∀ x ∈ c.foretold k, x ∈ d.foretold k
  data : ∀ x ∈ c.data, x ∈ d.data
  drawn : ∀ x ∈ c.drawn, x ∈ d.drawn
  kinds : c.indexSteps ≠ #[] → d.indexSteps = c.indexSteps ∧ d.kinds = c.kinds
  delegated : ∀ q ∈ c.delegated, q ∈ d.delegated ∧ c.steps.toList <+: d.steps.toList
variable {c} {d e : Script}
theorem Later.refl (h : c.Placed) : c.Later c :=
  ⟨h, fun _ => List.prefix_rfl, le_rfl, fun _ _ => ⟨List.prefix_rfl, List.prefix_rfl, fun _ => id⟩, fun _ => id, fun _ => id, fun _ _ => id, fun _ => id, fun _ => id,
    fun _ => ⟨rfl, rfl⟩, fun _ m => ⟨m, List.prefix_rfl⟩⟩
theorem Later.trans (h : c.Later d) (g : d.Later e) : c.Later e :=
  ⟨g.1, fun i => (h.2 i).trans (g.2 i), h.3.trans g.3, fun t m => have a := h.4 t m; have b := g.4 t (m.trans_le h.3)
    ⟨a.1.trans b.1, a.2.1.trans b.2.1, fun q u => b.2.2 q (a.2.2 q u)⟩, fun x m => g.5 x (h.5 x m), fun x m => g.6 x (h.6 x m),
    fun k x m => g.7 k x (h.7 k x m), fun x m => g.8 x (h.8 x m), fun x m => g.9 x (h.9 x m),
    fun m => have a := h.10 m; have b := g.10 (a.1 ▸ m); ⟨b.1.trans a.1, b.2.trans a.2⟩,
    fun q m => have a := h.11 q m; have b := g.11 q a.1; ⟨b.1, a.2.trans b.2⟩⟩
theorem Later.emit (h : c.Placed) (x) : c.Later (c.emit x) :=
  { refl h with
    placed q m := (h q m).trans (by simp [Script.emit]), lines i := lines_emit i h x ▸ List.prefix_append ..
    delegated q m := ⟨m, by simp [Script.emit]⟩ }
theorem get_modify (a : Array Toss) (f i t) : (a.modify i f)[t]! = if t = i ∧ t < a.size then f a[t]! else a[t]! := by
  by_cases h : t < a.size <;> simp [h, Array.getElem_modify, eq_comm]
theorem Later.modify (h : c.Placed) (i) {f : Toss → Toss}
    (g : ∀ t, t.counts <+: (f t).counts ∧ t.risks.toList <+: (f t).risks.toList ∧ ∀ q ∈ t.made, q ∈ (f t).made) :
    c.Later { c with tosses := c.tosses.modify i f } :=
  { refl h with size := by simp, toss t m := by rw [get_modify]; split; exacts [g _, (refl h).toss t m] }
theorem lines_index {n length rows body kinds} (a : c.indexSteps = #[]) (b : c.delegated = none) :
    let x := Step.define indexRows [⟨length - 1, 0⟩, ⟨rows - 1, 1⟩] body
    Script.lines inputs { c with steps := #[], indexSteps := c.steps.push x, kinds, positions := n } = c.lines inputs ++ x :: indexed n length rows := by
  simp [lines, front, a, b, indexed]
theorem lines_handOver {X} (b : c.delegated = none) : Script.lines inputs { c.named with delegated := some (c.steps.size, X), record.ahead := c.record.said } =
    c.lines inputs ++ [.define X.inputs.head! inputs.1 inputs.2] := by
  unfold lines; rw [b]; simp [named, front, List.take_of_length_le, List.drop_of_length_le]
end Script
open Script in
theorem Plays.later [Setting] {last result c ω t} (h : Plays last result c ω t) (placed : c.Placed) : c.Later last := by
  have go {c d : Script} (ih : d.Placed → d.Later last) (a : c.Later d) : c.Later last := a.trans (ih a.1)
  have push {α} {a : Array α} {y} x (m : x ∈ a) : x ∈ a.push y := Array.mem_push_of_mem _ m
  induction h with
  | accept => exact .refl placed
  | any _ _ ih | tag _ _ ih | tie _ _ ih | hint _ ih | know _ _ ih => exact ih placed
  | listed _ _ ih => exact ih 0 placed
  | reveal _ _ _ ih => exact go (ih 0) { Later.refl placed with placed }
  | send _ _ _ ih | commit _ _ ih | query _ _ _ _ _ _ _ _ ih | pick _ _ _ _ ih => exact go (ih 0) { Later.emit placed _ with size := le_rfl }
  | define _ _ _ ih | ghost _ _ _ _ ih => exact go ih { Later.emit placed _ with size := le_rfl }
  | note _ ih => exact go ih { Later.refl placed with notes := push }
  | foretell new _ ih =>
    refine go ih { Later.refl placed with foretold k x m := ?_ }
    dsimp only; rw [update_of_ne]; exacts [m, by rintro rfl; simp [new] at m]
  | own _ _ _ ih | check _ _ _ ih => exact go ih { Later.refl placed with checks := push }
  | draw _ _ ih =>
    refine go ih { Later.emit placed .draw with size := by simp, toss t m := ?_ }
    simp [m, Nat.lt_succ_of_lt m, Array.getElem_push_lt]
  | @strings _ _ n use risk _ _ _ _ _ _ _ ih => exact go (ih 0) { Later.modify placed _ (f := fun y => { y with runs := y.runs.push (n, use), risks := y.risks.push risk }) fun t => by simp [Toss.counts] with placed }
  | @made c _ _ k how _ _ _ _ _ _ _ ih => exact go ih { Later.modify placed k.1 (f := fun t => { t with made := t.made.push (c.next, k.2, how) })
      fun t => ⟨List.prefix_rfl, List.prefix_rfl, push⟩ with placed }
  | feed _ _ ih | vouch _ _ ih | mark _ _ ih => exact go ih { Later.refl placed with placed }
  | list _ _ ih => exact go ih { Later.refl placed with data := push }
  | drawn _ _ ih => exact go (ih 0) { Later.refl placed with drawn := push }
  | index a _ _ _ _ _ ih =>
    exact go (ih 0 0) { Later.refl placed with
      placed := by simp [Placed, a], lines i := ⟨_, (lines_index i a.2.1 a.2.2.2.2).symm⟩
      kinds m := absurd a.2.1 m, delegated := by simp [a] }
  | handOver a _ _ _ _ _ _ ih =>
    exact go (ih 0) { Later.refl placed with
      placed := by rintro _ ⟨⟩; rfl
      lines i := ⟨_, (lines_handOver i a).symm⟩, delegated := by simp [a] }
open Script in
theorem Acted.later [Setting] {last result c ω t} (h : Acted last result c ω t) (placed : c.Placed) : c.Later last := by
  have go {c d : Script} (ih : d.Placed → d.Later last) (a : c.Later d) : c.Later last := a.trans (ih a.1)
  have push {α} {a : Array α} {y} x (m : x ∈ a) : x ∈ a.push y := Array.mem_push_of_mem _ m
  induction h with
  | accept => exact .refl placed
  | any _ _ ih | tag _ _ ih | tie _ _ ih | hint _ ih | know _ _ ih | advise _ _ ih => exact ih placed
  | listed _ _ ih => exact ih 0 placed
  | reveal _ _ _ ih => exact go (ih 0) { Later.refl placed with placed }
  | send _ _ _ ih | commit _ _ ih | query _ _ _ _ _ _ _ _ ih | pick _ _ _ _ ih => exact go (ih 0) { Later.emit placed _ with size := le_rfl }
  | define _ _ _ ih | ghost _ _ _ _ ih => exact go ih { Later.emit placed _ with size := le_rfl }
  | note _ ih => exact go ih { Later.refl placed with notes := push }
  | foretell new _ ih =>
    refine go ih { Later.refl placed with foretold k x m := ?_ }
    dsimp only; rw [update_of_ne]; exacts [m, by rintro rfl; simp [new] at m]
  | own _ _ _ ih | check _ _ _ ih => exact go ih { Later.refl placed with checks := push }
  | draw _ _ ih =>
    refine go ih { Later.emit placed .draw with size := by simp, toss t m := ?_ }
    simp [m, Nat.lt_succ_of_lt m, Array.getElem_push_lt]
  | @strings _ _ n use risk _ _ _ _ _ _ _ ih => exact go (ih 0) { Later.modify placed _ (f := fun y => { y with runs := y.runs.push (n, use), risks := y.risks.push risk }) fun t => by simp [Toss.counts] with placed }
  | @made c _ _ k how _ _ _ _ _ _ _ ih => exact go ih { Later.modify placed k.1 (f := fun t => { t with made := t.made.push (c.next, k.2, how) })
      fun t => ⟨List.prefix_rfl, List.prefix_rfl, push⟩ with placed }
  | feed _ _ ih | vouch _ _ ih | mark _ _ ih => exact go ih { Later.refl placed with placed }
  | list _ _ ih => exact go ih { Later.refl placed with data := push }
  | drawn _ _ ih => exact go (ih 0) { Later.refl placed with drawn := push }
  | index a _ _ _ _ _ ih =>
    exact go (ih 0 0) { Later.refl placed with
      placed := by simp [Placed, a], lines i := ⟨_, (lines_index i a.2.1 a.2.2.2.2).symm⟩
      kinds m := absurd a.2.1 m, delegated := by simp [a] }
  | handOver a _ _ _ _ _ _ ih =>
    exact go (ih 0) { Later.refl placed with
      placed := by rintro _ ⟨⟩; rfl
      lines i := ⟨_, (lines_handOver i a).symm⟩, delegated := by simp [a] }
end Readable.Direct
