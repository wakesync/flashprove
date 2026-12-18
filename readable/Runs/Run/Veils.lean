-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The test of covers goes through the points once. -/
import Run.Walk
import Run.Copies
import Protocol.ForProofs.Veils
noncomputable section
namespace Readable.Kernel
open KL List
variable (x : Shown) (rows : ℕ)
def along : List (Step × ℕ × Covered) → List (ℕ × ℕ × Made) → Bool
  | [], _ => true
  | q :: l, [] => { x with points := [] }.fits rows q && along l []
  | q :: l, p :: r => { x with points := [p] }.fits rows q && bif p.1.beq q.2.1 then along l r else along l (p :: r)
def falls : List (ℕ × ℕ × Made) → ℕ → Bool | [], _ => true | p :: l, n => p.1 % 2 ^ 32 < n && falls l (p.1 % 2 ^ 32)
theorem falls_ok : ∀ {l n}, falls l n → ∀ p ∈ l, p.1 % 2 ^ 32 < n ∧ l.lookup p.1 = some p.2
  | [], _, _ => nofun
  | q :: l, _, h => by
    simp only [falls, Bool.and_eq_true, decide_eq_true_eq] at h
    exact forall_mem_cons.2 ⟨⟨h.1, lookup_cons_self⟩, fun p m => have := falls_ok h.2 p m; ⟨this.1.trans h.1, by rw [lookup_cons, beq_false_of_ne fun e => this.1.ne (congrArg (· % _) e), this.2]⟩⟩
variable {x rows}
theorem fits_of {l q} (k : ∀ i v, l.lookup i = some v → x.points.lookup i = some v) (h : { x with points := l }.fits rows q) : x.fits rows q := by
  obtain ⟨s, i, c⟩ := q; cases s <;> cases c <;> first | exact h | simp only [Shown.fits, Shown.message, decide_eq_true_eq] at h ⊢
  · exact h.imp_right (.imp_right (.imp_right (.imp fun _ => .imp_left (k _ _))))
  · refine h.imp_right (.imp_right (.imp_right fun a => ?_)); split_ifs at a ⊢; exacts [a, a.imp_right (k _ _)]
theorem along_ok : ∀ {l r}, (∀ p ∈ r, x.points.lookup p.1 = some p.2) → along x rows l r → l.all (x.fits rows)
  | [], _, _, _ => rfl
  | _ :: _, [], k, h => Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 h).imp (fits_of fun _ _ e => by cases e) (along_ok k))
  | q :: _, p :: _, k, h => Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 h).imp (fits_of fun i v e => by
      rw [lookup_cons] at e; split at e <;> cases e; exact eq_of_beq ‹_› ▸ k p (.head _)) <| by
      cases p.1.beq q.2.1; exacts [along_ok k, along_ok fun _ m => k _ (.tail _ m)])
theorem all_fit (l) : l.all (x.fits rows) = ((falls x.points (2 ^ 32) && along x rows l x.points.reverse) || l.all (x.fits rows)) := by
  cases h : _ && _; · rfl
  exact along_ok (fun p m => (falls_ok (Bool.and_eq_true_iff.1 h).1 p (mem_reverse.1 m)).2) (Bool.and_eq_true_iff.1 h).2
def veiled (P : Program) (tie : List (ℕ × ℕ × ℕ)) (copyRows places : ℕ) : Bool :=
  let said := P.record.said.reverse; let covers := P.record.covers.reverse; let spoken := said.filter (·.speaks)
  let x := shownBy said covers P.record.points P.revealed; let l := spoken.zip covers
  let primes := (covers.filterMap fun | (_, .late q) => some q | _ => none).dedup
  (spoken.length = covers.length ∧ covers.length ≤ 2 ^ 22 ∧ primes.length ≤ 2 ^ 12) ∧
  ((falls x.points (2 ^ 32) && along x copyRows l x.points.reverse) || l.all (x.fits copyRows)) ∧ (∀ q ∈ x.opened, width q.1 = 16) ∧
  x.answers.filter (·.2.1 = copy) = tie ∧ ((x.opened.filter (·.2.1 = KL.given)).map (·.2.2)).sum ≤ places ∧
  P.record.ahead.all fun | .send id _ | .query id .. => id ∉ P.revealed | _ => true
/-- Skips long runs without stack. -/
def picked {α β : Type} (f : α → Option β) (l : List α) := (l.partition (f · |>.isSome)).1.filterMap f
theorem picked_eq {α β : Type} : @List.filterMap α β = picked := by funext f l; induction l <;> simp_all [picked, List.filterMap_cons, List.filter_cons]; grind
open Lean Meta in run_meta do
  let value := (← getConstInfoDefn ``shownBy).value.replace fun e => if e.isConstOf ``List.filterMap then mkConst ``picked else none
  discard (Walk.define `Readable.Kernel.shownFlat value); copies [`Readable.Kernel.shownFlat]
noncomputable def _root_.Readable.shownBy.quick := shownFlat.quick
theorem _root_.Readable.shownBy.quick_eq : shownBy = shownBy.quick := .trans (by unfold shownBy shownFlat; simp only [picked_eq]) shownFlat.quick_eq
set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
run_meta copies [``veiled]
end Readable.Kernel
open Readable
def Readable.Program.hides.quick : type_of% Program.hides := Kernel.veiled.quick
theorem Readable.Program.hides.quick_eq : Program.hides = hides.quick := .trans (by funext; simp only [Kernel.veiled, ← Kernel.all_fit]; rfl) Kernel.veiled.quick_eq
end
