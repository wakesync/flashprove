-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalPass.lean: one pass over a text gives the run on all its beginnings. -/
import KL.EvalCore
set_option linter.unusedSectionVars false
namespace KL.Eval
/-- A position reads no later one, and not the length. -/
def Causal {α β} (f : Vec α → Vec β) : Prop := ∀ x y : Vec α, ∀ t, (∀ i ≤ t, x i = y i) → f x t = f y t
structure Scheme.Causal (S : Scheme) : Prop where
  embed : ∀ E, Eval.Causal (S.embed E)
  norm : ∀ E b, Eval.Causal (S.norm E b)
  block : ∀ E b, Eval.Causal (S.apply E b)
  finalNorm : ∀ E d, Eval.Causal (S.finalNorm E d)
theorem Causal.upTo {α β} {f : Vec α → Vec β} (h : Causal f) {x y : Vec α} {t} (e : ∀ i ≤ t, x i = y i) : ∀ i ≤ t, f x i = f y i := fun i l => h x y i fun j m => e j (m.trans l)
theorem scan_congr {α} {n m} {x : α} {f g : ℕ → α → α} {t} (h : ∀ i < t, f i = g i) : scan n x f t = scan m x g t := by
  induction t with | zero => rfl | succ t ih => rw [scan_succ, scan_succ, ih fun i l => h i (by omega), h t (by omega)]
/-- The head on one thread, since positions have theirs. -/
class Serial (S : Scheme) where
  logits : S.Ends → S.Input → Vec ℤ
  same : logits = S.logits
instance (priority := low) (S) : Serial S := ⟨S.logits, rfl⟩
open Lean Elab Term Meta in
/-- The definition, with vec for rows. -/
elab "serial% " x:term : term => do return (← whnf (← elabTerm x none)).replace fun | .const ``rows l => some (.const ``vec l) | .const `KL.Eval.maskedLogits l => some (.const `KL.Eval.maskedInTurn l) | _ => none
/-- By tap and position; and the logits by position. -/
structure Pass (S : Scheme) where
  text : List ℕ
  taps : Mat (S.Input × Bool)
  logits : Mat ℤ
namespace Network
variable {S : Scheme} (N : Network S) (greatest : ℕ)
def tapped (i : ℕ) (s : Vec (S.Stream × Bool)) : Vec (S.Input × Bool) := let rows := vec s.size fun t => (s t).1
  match N.layers[i]?.bind (·.head?) with
  | some b => let x := S.norm N.ends b rows; vec s.size fun t => (x t, (s t).2)
  | none => let y := S.finalNorm N.ends (greatest ≤ N.layers.length) rows; vec s.size fun t => ((y t).1, (s t).2 || (y t).2)
def pass [Serial S] (text : List ℕ) : Pass S := let n := N.layers.length
  let s := scan (n + 1) (N.streams text 0) fun i s => (N.layers.getD i []).foldl N.step s
  let taps := lazy (n + 1) fun i => N.tapped greatest i (s i)
  ⟨text, taps, lazy text.length fun t => Serial.logits N.ends (taps n t).1⟩
def found (passes : List (Pass S)) (text : List ℕ) : Option (Pass S) := passes.find? fun p => text ≠ [] ∧ text <+: p.text
/-- The run, which looks in these passes first. -/
def runOn (passes : List (Pass S)) : Run := let n := N.layers.length
  { N.run greatest with
    logits text := match found passes text with | some p => p.logits (text.length - 1) | none => (N.run greatest).logits text
    activation text i := match found passes text with | some p => S.activation (p.taps i (text.length - 1)).1 | none => (N.run greatest).activation text i
    saturated text := match found passes text with | some p => (p.taps n (text.length - 1)).2 | none => (N.run greatest).saturated text }
variable {N greatest} [Serial S] (C : S.Causal)
theorem pass_taps (text i) : (N.pass greatest text).taps i = N.tapped greatest i (N.streams text i) := by
  refine congrArg (N.tapped greatest i) ?_
  induction i with
  | zero => rfl
  | succ i ih => rw [scan_succ, ih]; simp only [streams]; rw [List.take_add_one, List.flatten_append, List.foldl_append, List.getD_eq_getElem?_getD]; cases N.layers[i]? <;> simp
theorem tap_eq (text i) : N.tap greatest text i = N.tapped greatest i (N.streams text i) (text.length - 1) := by unfold tap tapped; cases N.layers[i]?.bind (·.head?) <;> rfl
include C
theorem step_causal (b) : Causal (N.step · b) := fun x y t h => by
  have := C.block N.ends b _ _ t ((C.norm N.ends b).upTo (x := vec x.size fun t => (x t).1) (y := vec y.size fun t => (y t).1) fun i l => congrArg Prod.fst (h i l))
  simp only [step, vec_get, this, h t le_rfl]
theorem steps_causal (l : List S.Block) : Causal (l.foldl N.step) := by
  induction l with | nil => exact fun _ _ t h => h t le_rfl | cons b l ih => exact fun x y t h => ih _ _ t ((step_causal C b).upTo h)
theorem tapped_causal (i) : Causal (N.tapped greatest i) := fun x y t h => by
  have e : ∀ i ≤ t, (vec x.size fun t => (x t).1) i = (vec y.size fun t => (y t).1) i := fun i l => congrArg Prod.fst (h i l)
  unfold tapped; split <;> simp only [vec_get, h t le_rfl]; exacts [by rw [C.norm _ _ _ _ t e], by rw [C.finalNorm _ _ _ _ t e]]
theorem pass_tap {text all : List ℕ} (some : text ≠ []) (h : text <+: all) (i) : (N.pass greatest all).taps i (text.length - 1) = N.tap greatest text i := by
  rw [pass_taps, tap_eq]; obtain ⟨more, rfl⟩ := h; have := List.length_pos_iff.2 some
  refine tapped_causal C i _ _ _ ((steps_causal C _).upTo fun j l => congrArg (·, false) (C.embed _ _ _ j fun k m => ?_))
  exact List.getD_append _ _ _ _ (by omega)
/-- **Passes change nothing**, in a causal scheme. -/
theorem runOn_eq (texts : List (List ℕ)) : N.runOn greatest (texts.map (N.pass greatest)) = N.run greatest := by
  have k {text p} (e : found (texts.map (N.pass greatest)) text = some p) : ∃ all, p = N.pass greatest all ∧ ∀ i, (N.pass greatest all).taps i (text.length - 1) = N.tap greatest text i := by
    obtain ⟨all, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e); have := List.find?_some e; replace this := of_decide_eq_true this
    exact ⟨all, rfl, pass_tap C this.1 this.2⟩
  unfold runOn; dsimp only; congr 1
  · funext text; split; swap; · rfl
    obtain ⟨all, rfl, e⟩ := k ‹_›; exact (congrFun₂ Serial.same ..).trans (congrArg (S.logits N.ends ·.1) (e _))
  · funext text i; split; swap; · rfl
    obtain ⟨all, rfl, e⟩ := k ‹_›; rw [e]
  · funext text; split; swap; · rfl
    obtain ⟨all, rfl, e⟩ := k ‹_›; rw [e]
end Network
end KL.Eval
