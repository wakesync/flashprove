-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GainedCut.lean: cuts and norms of a token, where their rules hold or their cells are honest. -/
import KL.HybridSite
import KL.SuperBounds
import KL.SuperPower
import KL.SuperFillSilu
import KL.SuperCut
import KL.LlamaFill
set_option linter.unusedSectionVars false
namespace KL.Gained
open Finset Function Spec
open Nemotron hiding Cut Row none_of
open Super hiding Site whole
open Ints (Zero zero_cons zero_append dvd_eq Here Laid Keeps planes)
open Llama (Tables Stores)
variable {W : World} {e : Env} {B : Batch} {l a s t : ℕ} {key scope : String} {x : Ex} {A f g : ℤ} {m w : Layer} {fs : List Var}
def Holds (B : Batch) (W : World) (a s t : ℕ) (R : Rules) : Prop := ∀ e, Here B a s t e → R.At W e
/-- The cells of one token are these. -/
def Honest (W : World) (l a s t : ℕ) (T : Tables) (U : Stores) : Prop := (∀ q ∈ T, ∀ x, Laid W ⟨.cell, l, q.1⟩ (a :: s :: t :: x) (q.2 x)) ∧ ∀ q ∈ U, ∀ x, Keeps W l q.1 (a :: s :: t :: x) (q.2 x)
theorem holds_all {L} : Holds B W a s t (.all L) ↔ ∀ R ∈ L, Holds B W a s t R := ⟨fun h _ m e H => (h e H).of_all m, fun h e H => .all fun R m => h R m e H⟩
macro "parts" "[" l:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [holds_all, Honest, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, $l,*] $[$loc]?)
variable (H : Here B a s t e)
include H
theorem bits_at : (entry B l key fs).bits W e = planes W ⟨.cell, l, key⟩ (a :: s :: t :: fs.map e) := H.tok fs ▸ rfl
variable {X Y : ℕ → ℤ}
section
variable (m scope f g X Y) (bits : ℕ)
def cutStores : Stores := [(scope ++ "row", fun c => f * X (c.headD 0) + g * Y (c.headD 0))]
end
/-- The root's planes have the step and the marker. -/
def Steps (W : World) (n : Nm) (a s t : ℕ) (r : Row) : Prop := spell (planes W n [a, s, t]) 0 29 = r.step ∧ planes W n [a, s, t] 28 = r.marker
end KL.Gained
