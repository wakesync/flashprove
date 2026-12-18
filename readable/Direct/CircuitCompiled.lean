-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A circuit is compiled from the text's definitions, and checked against them. -/
import Direct.CircuitCheck
import Protocol.Program
namespace Readable
open KL KL.Tape HashCore.F128
/-- The inputs' definitions, then all others. Arrays among the inputs need none, and opened columns are read off their new layout. -/
def Circuit.needs (x : Circuit) (steps : List Step) : List Claim :=
  let all := steps.filterMap fun | .define id vs ts => if ∀ t ∈ ts, t.free ⊆ vs then some (id, vs, ts) else none | _ => none
  let inputs := x.inputs.filterMap fun i => all.find? (·.1 = i); let fed := Std.HashSet.ofList (inputs.flatMap (ids ·.2.2))
  inputs.map (fun q => equal (leaf q.1 q.2.1) q.2.2) ++ all.filterMap fun q => if q.1 ∉ fed then equal (leaf q.1 q.2.1) q.2.2 else match q.2 with
    | ([⟨0, _⟩, b, c], [⟨1, [], [(.leaf y, l)]⟩]) => if l = [var c, var b] then equal (leaf y [c, b]) [one (.leaf q.1, [num 0, var b, var c])] else none
    | _ => none
/-- What KL/TapeMake makes of them. -/
def Circuit.compiled (x : Circuit) (steps : List Step) (data : Listed) : Option Tape.Made := let needs := x.needs steps
  let inputs := match needs.head?.bind (·.terms.getLast?) with | some ⟨_, _, (_, [_, a]) :: _⟩ => a.most + 1 | _ => 0
  (graph (Listed.leaves data.constants) x.grid needs x.outputs x.handed 1).bind fun q => lay (x.tape .empty) inputs q.1 q.2.2
def Circuit.compiles (x : Circuit) (steps : List Step) (data : Listed) (file : ByteArray) : Bool :=
  (x.compiled steps data).any fun m => m.addresses = file && x.passes file (Listed.leaves data.constants) (x.needs steps) 1 #[m.table]
/-- The steps up to the definition of the circuit's inputs. -/
def Program.handed (P : Program) (x : Circuit) : List Step :=
  P.steps.take (P.steps.findIdx (fun | .define id .. => id = x.inputs[0]! | _ => false) + 1)
/-- **The check**: the file of this number is the compiler's, and its gates spell the definitions. -/
def Program.compiles (files : ℕ → ByteArray) (P : Program) : Bool := P.circuit.all fun x => x.compiles (P.handed x) P.data (files x.file)
theorem Text.expandChecked_ok {x : Text} {choices passes P} (h : x.expandChecked choices passes = .ok P) :
    x.expand choices = .ok P ∧ passes P ∨ x.direct.expand choices = .ok P := by
  unfold expandChecked at h; cases e : x.expand choices <;> rw [e] at h; · cases h
  replace h : ite .. = _ := h; split at h; exacts [by cases h; exact .inl ⟨rfl, ‹_›⟩, .inr h]
theorem Text.expandChecked_passes {x : Text} {choices passes P} (h : x.expandChecked choices (fun _ => true) = .ok P) (yes : passes P) :
    x.expandChecked choices passes = .ok P := by
  unfold expandChecked at h ⊢; cases e : x.expand choices <;> rw [e] at h <;> cases h; exact if_pos yes

theorem Circuit.needs_met {x : Circuit} {steps} {τ : Leaves (ZMod p128)} {ρ} (h : Defined τ ρ steps) : ∀ c ∈ x.needs steps, Met τ ρ c := by
  have k (q : ℕ × List Var × List KL.Term) (m : q ∈ steps.filterMap fun | .define id vs ts => if ∀ t ∈ ts, t.free ⊆ vs then some (id, vs, ts) else none | _ => none)
      e (he : Ok e) : τ q.1 (q.2.1.map e) = sumT τ e q.2.2 ρ := by
    obtain ⟨s, a, b⟩ := List.mem_filterMap.1 m
    cases s <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at b
    obtain ⟨b, rfl⟩ := b; rw [h _ _ _ a]; exact bodyVal_env b he
  have met {f ts} (u : ∀ e, Ok e → Term.val τ ρ e (one f) = sumT τ e ts ρ) : Met τ ρ (equal f ts) := fun e he => by simp [equal, cube, ← u e he]
  have plain q m := met (f := leaf q.1 q.2.1) fun e he => .trans (by simp [Term.val, one, leaf, Head.val, Function.comp_def]) (k q m e he)
  refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun q m => ?_, fun c m => ?_⟩
  · obtain ⟨_, -, u⟩ := List.mem_filterMap.1 m; exact plain q (List.mem_of_find?_eq_some u)
  obtain ⟨q, a, b⟩ := List.mem_filterMap.1 m
  split at b; · cases b; exact plain q a
  split at b; swap; · cases b
  rename_i n _ _ _ _ u; obtain ⟨rfl, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 b
  refine met fun e he => ?_
  have := k q a e he; have z : e ⟨0, n⟩ = 0 := Nat.le_zero.1 (he _)
  rw [u] at this; simpa [Term.val, one, leaf, Head.val, z] using this.symm
/-- **Such a file obeys the law** in every run. -/
theorem Circuit.law_of_compiles {x : Circuit} {steps data file files layout} {τ : Leaves (ZMod p128)} {ρ} (h : x.compiles steps data file)
    (listed : ∀ q ∈ data, τ q.1 = fun l => Int.cast ((datumOf files layout q.2.2).val (tops q.2.1) l)) (computed : Defined τ ρ steps) :
    x.Law (x.addressIn file) (fun r => (x.inputs.map (τ · [r])).sum) (τ x.outputs) :=
  let ⟨_, _, h⟩ := (Option.any_eq_true ..).1 h; law_of_passes (Bool.and_eq_true_iff.1 h).2 (Listed.leaves_ok listed) (needs_met computed)
end Readable
