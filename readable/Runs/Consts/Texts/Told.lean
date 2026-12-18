-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The further settings of keys that tell less, or that have a classifier. -/
import Consts.Texts.Copies
namespace Texts
open KL KL.Klv KL.Bridge KL.Says
def told (classes : Bool) (steps : Filed) : Further := let bits := ["bit_0", "bit_1", "bit_2", "bit_3", "bit_4", "bit_5", "bit_6", "bit_7"]
  { thresholds := [none], counts := [none], policy := none, fixes := {}, expressions := [], tokens := "", steps, tells := true, classes
    shown := bif classes then bits else [], last := bif classes then "bit_8" else "piece", top := bif classes then 8 else 7
    names := (bif classes then bits else ["probe_0", "unclear", "saturated", "pattern_0_prompt", "pattern_0_output", "pattern_1_prompt", "pattern_1_output"]).zipIdx }
def filed (L : Layout) : Filed := let l := L.only .guard; ⟨.empty, 0, (rawSizes l).2 / 128, [], [], true, 2, (rawSizes l).2 / rawLength l⟩
/-- The lists and texts of further settings, for a test of equality. -/
def tells (X : Further) (classes : Bool) : Bool := let Y := told classes X.steps
  (X.voice = Y.voice ∧ X.reads = [] ∧ X.thresholds = [none] ∧ X.counts = [none] ∧ X.first = none) ∧ X.expressions = [] ∧ X.tells ∧ X.steps.5 = [] ∧ X.steps.6 ∧ X.steps.7 = 2
#lift tells
theorem told_eq {T Z : Papers} {L : Setup} {text c} (one : L.laid.length = 1) (a : Like T Z) (h : tells (.ofText Z (unlaid L.lineup) text "") c) : Further.ofText T L text "" = told c (filed L.toLayout) := by
  have k (X : Further) (h : tells X c) (e : X.fixes = {} ∧ X.tokens = "") : X = told c X.steps := by
    obtain ⟨⟨v, r⟩, s, t, -⟩ := of_decide_eq_true h; obtain ⟨⟨_, _, _, _⟩, _⟩ := X; simp only [Further.voice, Prod.mk.injEq] at v
    dsimp only at r s t e v; obtain ⟨rfl, rfl, rfl, rfl⟩ := r; obtain ⟨rfl, rfl, rfl, rfl⟩ := v; obtain ⟨rfl, rfl⟩ := e; subst s t; rfl
  replace h : tells (.ofText Z L text "") c := laid (P := fun L => tells (.ofText Z (unlaid L.lineup) text "") c → tells (.ofText Z L text "") c) one (fun _ _ _ h => h) h
  obtain ⟨-, -, -, u, v, w⟩ := of_decide_eq_true h; have z := a.unspelt.2; unfold spelling at z
  rw [a.ofText, k _ h ⟨rfl, rfl⟩]; congr 1; simp only [Further.ofText, Further.ofWith] at u v w ⊢; erw [z, w, u, v]; rfl
open Lean Elab Tactic in
/-- A closed term is in a closed list. -/
elab "among" : tactic => do
  for i in [0:64] do
    try evalTactic (← `(tactic| refine List.mem_of_getElem? (i := $(quote i)) ?_; kern)); return catch _ => pure ()
  throwError "not in the list"
end Texts
