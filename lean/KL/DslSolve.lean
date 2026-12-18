-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslSolve.lean: a search that decides matching. -/
import KL.DslMember
namespace KL.Dsl
open Value

/-- Values of the variables that were read so far. -/
abbrev Assignment : Type := List (String × Value)

def Agrees (σ : String → Value) (α : Assignment) : Prop := ∀ v a, α.lookup v = some a → σ v = a

/-- A place in the member, as numbers of fields and items with a name for each, and what the class wants there. -/
structure Mismatch where
  place : List (Nat × String)
  wanted : Value
  found : Value

/-- The later of two mismatches in the member's text; the first if they stand at one place. -/
def Mismatch.later : Option Mismatch → Option Mismatch → Option Mismatch
  | some a, some b => if a.place.map (·.1) < b.place.map (·.1) then some b else some a
  | some a, none => some a
  | none, b => b

/-- All ways to match so far, and the place where the search came furthest without a match. -/
structure Outcome where
  found : List Assignment
  miss : Option Mismatch := none

namespace Outcome
def or (a b : Outcome) : Outcome := ⟨(a.found ++ b.found).eraseDups, Mismatch.later a.miss b.miss⟩
def all (found : List Assignment) (next : Assignment → Outcome) : Outcome :=
  match found with
  | [] => ⟨[], none⟩
  | α :: rest => (next α).or (all rest next)
def andThen (a : Outcome) (next : Assignment → Outcome) : Outcome :=
  let b := all a.found next
  ⟨b.found, Mismatch.later a.miss b.miss⟩
def test (yes : Bool) (miss : Mismatch) (α : Assignment) : Outcome := if yes then ⟨[α], none⟩ else ⟨[], some miss⟩
def set (v : String) (a : Value) (miss : Mismatch) (α : Assignment) : Outcome :=
  match α.lookup v with
  | some b => test (a == b) miss α
  | none => ⟨[(v, a) :: α], none⟩
/-- Each item in turn. -/
def each {ι : Type} (one : ι → Assignment → Outcome) : List ι → Assignment → Outcome
  | [], α => ⟨[α], none⟩
  | item :: items, α => (one item α).andThen (each one items)
end Outcome
open Outcome

def within (low high step : Nat) : Value → Bool | .int (.ofNat n) => low ≤ n ∧ n ≤ high ∧ step ∣ n | _ => false
def solveSize (place : List (Nat × String)) (v : String) (low high step : Nat) (member : Value) (α : Assignment) : Outcome :=
  let miss := ⟨place, .size v low high step, member⟩; (set v member miss α).andThen (test (within low high step member) miss)
/-- The fields, if it is this constructor. -/
def opened (name : String) (next : List (String × Value) → Outcome) (miss : Mismatch) : Value → Outcome
  | .node name' own => if name' = name then next own else ⟨[], some miss⟩
  | _ => ⟨[], some miss⟩

mutual
def solve (place : List (Nat × String)) : (pattern member : Value) → Assignment → Outcome
  | .atom a, member, α => test (member == .atom a) ⟨place, .atom a, member⟩ α
  | .node name fields, member, α => opened name (solveFields place 0 fields · α) ⟨place, .node name fields, member⟩ member.bare
  | .list items, member, α => match member with
    | .list own => solveItems place 0 items own α
    | _ => ⟨[], some ⟨place, .list items, member⟩⟩
  | .byLayer entries, member, α => test (member == .byLayer entries) ⟨place, .byLayer entries, member⟩ α
  | .choice first second, member, α => (solve place first member α).or (solve place second member α)
  | .size v low high step, member, α => solveSize place v low high step member α
  | .upTo low high step, member, α => test (within low high step member) ⟨place, .upTo low high step, member⟩ α
  | .secret, member, α => test member.bare.numeric ⟨place, .secret, member⟩ α
  | .once v body, member, α => let miss := ⟨place, .once v body, member⟩
    ((set v member miss α).andThen (test member.shared miss)).andThen (solve place body member.bare)
  | .automaton id states, member, α => test (member == .automaton id states) ⟨place, .automaton id states, member⟩ α
  | .times v low high step layer, member, _ => ⟨[], some ⟨place, .times v low high step layer, member⟩⟩
termination_by structural pattern => pattern
def solveItems (place : List (Nat × String)) (i : Nat) : List Value → List Value → Assignment → Outcome
  | [], own, α => test own.isEmpty ⟨place ++ [(i, toString i)], .list [], .list own⟩ α
  | item :: items, own, α => match own with
    | first :: rest => (solve (place ++ [(i, toString i)]) item first α).andThen (solveItems place (i + 1) items rest)
    | [] => ⟨[], some ⟨place ++ [(i, toString i)], item, .list []⟩⟩
termination_by structural items => items
def solveFields (place : List (Nat × String)) (i : Nat) : List (String × Value) → List (String × Value) → Assignment → Outcome
  | [], own, α => test own.isEmpty ⟨place, .node "" [], .node "" own⟩ α
  | (key, value) :: fields, own, α => match own with
    | (key', first) :: rest =>
      if key' = key then
        (solve (place ++ [(i, key)]) value first α).andThen (solveFields place (i + 1) fields rest)
      else ⟨[], some ⟨place ++ [(i, key)], .word key, .word key'⟩⟩
    | [] => ⟨[], some ⟨place ++ [(i, key)], value, .list []⟩⟩
termination_by structural fields => fields
end

def solveRows (place : List (Nat × String)) (patterns own : List Value) (α : Assignment) : Outcome :=
  (test (patterns.length = own.length) ⟨place, .list patterns, .list own⟩ α).andThen
    (each (fun x => solve (place ++ [(x.2, toString x.2)]) (x.1.1.inLayer x.2) (x.1.2.inLayer x.2)) (patterns.zip own).zipIdx)
def solveStacks (place : List (Nat × String)) (own : List Value) : Value → Assignment → Outcome
  | .choice first second, α => (solveStacks place own first α).or (solveStacks place own second α)
  | .list items, α => solveRows place items own α
  | .times v low high step layer, α => (solveSize place v low high step (.int own.length) α).andThen (solveRows place (.replicate own.length layer) own)
  | other, _ => ⟨[], some ⟨place, other, .list own⟩⟩
def Model.search (member family : Model) : Outcome :=
  each (fun x => if x.1.1 = "layers" then solveStacks [(x.2, x.1.1)] member.layers.items x.1.2 else
    each (fun i => solve [(x.2, x.1.1)] (x.1.2.inLayer i) ((member.field x.1.1).inLayer i)) (.range (member.depth + 1))) family.fields.zipIdx []

/-! ## The search finds exactly the matches -/

/-- Some way of the outcome agrees with `σ`. -/
def Outcome.Has (o : Outcome) (σ : String → Value) : Prop := ∃ β ∈ o.found, Agrees σ β

variable {σ : String → Value}
namespace Outcome
@[simp] theorem has_nil (m : Option Mismatch) : ¬ Has ⟨[], m⟩ σ := by simp [Has]
@[simp] theorem has_one (m : Option Mismatch) (α : Assignment) : Has ⟨[α], m⟩ σ ↔ Agrees σ α := by simp [Has]
@[simp] theorem has_or (a b : Outcome) : (a.or b).Has σ ↔ a.Has σ ∨ b.Has σ := by
  simp [Has, or, List.mem_eraseDups, or_and_right, exists_or]
@[simp] theorem has_test (yes : Bool) (m : Mismatch) (α : Assignment) : (test yes m α).Has σ ↔ Agrees σ α ∧ yes = true := by
  cases yes <;> simp [test]
@[simp] theorem has_set (v : String) (a : Value) (m : Mismatch) (α : Assignment) : (set v a m α).Has σ ↔ Agrees σ α ∧ σ v = a := by
  unfold set
  split
  · next b found =>
    simp only [has_test, beq_iff_eq]
    exact and_congr_right fun h => by rw [h v b found]; exact eq_comm
  · next missing =>
    simp only [has_one, Agrees, List.lookup_cons]
    constructor
    · intro h
      refine ⟨fun w b found => h w b ?_, h v a (by simp)⟩
      have : (w == v) = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl; simp [missing] at found
      simp [this, found]
    · rintro ⟨h, e⟩ w b found
      by_cases same : w = v
      · subst same; simp at found; rw [e, found]
      · have : (w == v) = false := by simpa
        simp only [this] at found; exact h w b found
theorem has_all (found : List Assignment) (next : Assignment → Outcome) : (all found next).Has σ ↔ ∃ α ∈ found, (next α).Has σ := by
  induction found <;> simp [all, *]
theorem has_andThen {a : Outcome} {next : Assignment → Outcome} {P : Prop} (h : ∀ α, (next α).Has σ ↔ Agrees σ α ∧ P) :
    (a.andThen next).Has σ ↔ a.Has σ ∧ P := by
  have : (a.andThen next).Has σ ↔ (all a.found next).Has σ := Iff.rfl
  simp only [this, has_all, h]
  simp only [Has]
  exact ⟨fun ⟨α, m, x, p⟩ => ⟨⟨α, m, x⟩, p⟩, fun ⟨⟨α, m, x⟩, p⟩ => ⟨α, m, x, p⟩⟩
theorem has_each {ι : Type} {one : ι → Assignment → Outcome} {P : ι → Prop} (h : ∀ item α, (one item α).Has σ ↔ Agrees σ α ∧ P item)
    (items : List ι) (α : Assignment) : (each one items α).Has σ ↔ Agrees σ α ∧ ∀ item ∈ items, P item := by
  induction items generalizing α with
  | nil => simp [each]
  | cons item items ih => rw [each, has_andThen ih, h]; simp [and_assoc]
end Outcome

theorem within_iff {low high step member} : within low high step member = true ↔ ∃ n : Nat, member = .int n ∧ low ≤ n ∧ n ≤ high ∧ step ∣ n := by
  unfold within; split
  · simp [Int.natCast_inj]
  · next other => simpa using fun n e => (other _ e).elim
theorem has_solveSize {place v low high step member α} : (solveSize place v low high step member α).Has σ ↔ Agrees σ α ∧ (size v low high step).Fixes σ member := by
  rw [solveSize, has_andThen (has_test _ _), has_set, within_iff, Fixes, and_assoc, eq_comm]
theorem has_opened {name next miss form} : (opened name next miss form).Has σ ↔ ∃ own, form = .node name own ∧ (next own).Has σ := by
  unfold opened; split
  · split <;> simp [*]
  · next other => simpa using fun own e => (other _ _ e).elim

mutual
theorem has_solve (place : List (Nat × String)) : (pattern member : Value) → (α : Assignment) →
    ((solve place pattern member α).Has σ ↔ Agrees σ α ∧ Matches σ pattern member)
  | .atom _, member, α | .byLayer _, member, α | .secret, member, α | .automaton .., member, α | .times .., member, α => by simp [solve, Matches]
  | .node name fields, member, α => by
    have k := has_solveFields place 0 fields
    simp [Matches, solve, has_opened, k, and_left_comm]
  | .list items, member, α => by
    rw [Matches]; unfold solve
    split
    · rw [has_solveItems]; simp
    · next other => simpa using fun _ own e => (other _ e).elim
  | .choice first second, member, α => by
    rw [solve, Matches, has_or, has_solve, has_solve, and_or_left]
  | .size .., member, α => has_solveSize
  | .upTo .., member, α => by rw [solve, has_test, within_iff]; rfl
  | .once v body, member, α => by
    rw [solve, Matches, has_andThen (has_solve place body _), has_andThen (has_test _ _), has_set]; simp only [and_assoc]
termination_by structural pattern => pattern
theorem has_solveItems (place : List (Nat × String)) (i : Nat) : (items own : List Value) → (α : Assignment) →
    ((solveItems place i items own α).Has σ ↔ Agrees σ α ∧ ItemsMatch σ items own)
  | [], own, α => by simp [solveItems, ItemsMatch]
  | item :: items, [], α => by simp [solveItems, ItemsMatch]
  | item :: items, first :: rest, α => by
    rw [solveItems, ItemsMatch, has_andThen (has_solveItems place (i + 1) items rest), has_solve]
    simp [and_assoc]
termination_by structural items => items
theorem has_solveFields (place : List (Nat × String)) (i : Nat) : (fields own : List (String × Value)) → (α : Assignment) →
    ((solveFields place i fields own α).Has σ ↔ Agrees σ α ∧ FieldsMatch σ fields own)
  | [], own, α => by simp [solveFields, FieldsMatch]
  | (key, value) :: fields, [], α => by simp [solveFields, FieldsMatch]
  | (key, value) :: fields, (key', first) :: rest, α => by
    rw [solveFields, FieldsMatch]
    split
    · next e =>
      subst e
      rw [has_andThen (has_solveFields place (i + 1) fields rest), has_solve]; simp [and_assoc]
    · next e => simp [e]
termination_by structural fields => fields
end

theorem has_solveRows {place patterns own} (α) : (solveRows place patterns own α).Has σ ↔ Agrees σ α ∧ Rows σ patterns own := by
  rw [solveRows, has_andThen (has_each (fun _ => has_solve _ _ _) _), has_test, Rows, decide_eq_true_eq, and_assoc]
theorem has_solveStacks {place own} : (pattern : Value) → ∀ α, (solveStacks place own pattern α).Has σ ↔ Agrees σ α ∧ Stacks σ own pattern
  | .choice a b, α => by rw [solveStacks, Stacks, has_or, has_solveStacks a, has_solveStacks b, and_or_left]
  | .list _, α => has_solveRows α
  | .times .., α => by rw [solveStacks, Stacks, has_andThen has_solveRows, has_solveSize, and_assoc]
  | .atom _, _ | .node .., _ | .byLayer _, _ | .size .., _ | .upTo .., _ | .secret, _ | .once .., _ | .automaton .., _ => by simp [solveStacks, Stacks]
theorem Model.has_search (member family : Model) : (member.search family).Has σ ↔ ∀ x ∈ family.fields, member.Meets σ x := by
  rw [search, has_each (P := fun x => member.Meets σ x.1) fun x α => by unfold Meets; split; exact has_solveStacks ..; exact has_each (fun _ => has_solve _ _ _) ..]
  refine (and_iff_right nofun).trans ⟨fun h x m => ?_, fun h x m => h _ (List.fst_mem_of_mem_zipIdx m)⟩
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m
  exact h (_, i) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem lt))

end KL.Dsl
