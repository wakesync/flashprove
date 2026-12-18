-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Roots of many tables: searches by number, and sorting by size. -/
import Run.Fits
namespace Readable.Kernel
open Lean Meta List
noncomputable section
def odd (a d : ℕ) : Bool := (a >>> d % 2).beq 1
def side (d : ℕ) (b : Bool) : List Hashed → List Hashed := filter fun q => cond b (odd q.id d) !odd q.id d
def near (a d : ℕ) : List Hashed → List Hashed := Nat.rec id (fun d r l => cond (odd a d) (r (side d true l)) (r (side d false l))) d
theorem count_near (t : Hashed) (d l) : (near t.id d l).count t = l.count t := by
  induction d generalizing l with | zero => rfl | succ d ih =>
    show (cond _ (near ..) (near ..)).count t = _
    cases e : odd t.id d <;> simp only [cond, ih, side] <;> exact count_filter (by simp [e])
def times (t : Hashed) (l : List Hashed) : ℕ := (near t.id 7 l).count t
theorem count_times (t : Hashed) (l : List Hashed) : l.count t = times t l := (count_near ..).symm
theorem mem_times (t : Hashed) (l : List Hashed) [Decidable (t ∈ l)] : decide (t ∈ l) = Nat.blt 0 (times t l) := by
  rw [Bool.eq_iff_iff, ← count_times]; simp [Nat.blt_eq]
variable {α : Type} (key : α → ℕ)
def falling (l : List α) : ℕ → List α := Nat.rec [] fun n r => l.filter (key · = n) ++ r
theorem falling_cons (a l n) : (∀ x ∈ falling key l n, key x < n) ∧ falling key (a :: l) n =
    if key a < n then (falling key l n).orderedInsert (fun b c => decide (key b ≥ key c) = true) a else falling key l n := by
  induction n with | zero => exact ⟨nofun, rfl⟩ | succ n ih =>
    have all : ∀ x ∈ l.filter (key · = n) ++ falling key l n, key x < n + 1 := fun x m => by
      rcases mem_append.1 m with m | m; exacts [(of_decide_eq_true (mem_filter.1 m).2).le.trans_lt n.lt_succ_self, (ih.1 x m).trans n.lt_succ_self]
    refine ⟨all, show _ ++ falling key _ n = ite _ (orderedInsert _ a (_ ++ falling key l n)) (_ ++ falling key l n) from ?_⟩
    rw [ih.2, filter_cons]; rcases lt_trichotomy (key a) n with h | h | h
    · have : ∀ x ∈ l.filter (key · = n), key a < key x := fun x m => (of_decide_eq_true (mem_filter.1 m).2).symm ▸ h
      rw [if_neg (by simp; omega), if_pos h, if_pos (by omega)]; clear all; revert this
      induction l.filter (key · = n) with | nil => exact fun _ => rfl | cons x p k =>
        intro b; rw [cons_append, cons_append, orderedInsert_cons, if_neg (by simpa using b x (.head _)), k fun y m => b y (.tail _ m)]
    · rw [if_pos (by simpa), if_neg (by omega), if_pos (by omega), cons_append]; revert all
      cases l.filter (key · = n) ++ falling key l n with | nil => exact fun _ => rfl | cons x p =>
        intro b; rw [orderedInsert_cons, if_pos (by have := b x (.head _); simp; omega)]
    · rw [if_neg (by simp; omega), if_neg (by omega), if_neg (by omega)]
theorem falling_eq (n) (l : List α) (h : ∀ x ∈ l, key x < n) : l.sortBy (fun b c => key b ≥ key c) = falling key l n := by
  induction l with
  | nil => clear h; induction n with | zero => rfl | succ _ ih => exact ih
  | cons a l ih => rw [(falling_cons ..).2, if_pos (h a (.head _)), ← ih fun x m => h x (.tail _ m)]; rfl
def bySize (l : List WordBlock) : List WordBlock :=
  if ∀ b ∈ l, b.size + b.width < 19 then falling (fun b => b.size + b.width) l 19 else l.sortBy fun b c => b.size + b.width ≥ c.size + c.width
theorem bySize_eq (l : List WordBlock) : l.sortBy (fun b c => b.size + b.width ≥ c.size + c.width) = bySize l := by
  unfold bySize; split; exacts [falling_eq _ _ _ ‹_›, rfl]
end
-- c.wide is c with these forms.
set_option Elab.async false in set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
run_meta do
  let mut rules ← [``mem_times, ``count_times, ``bySize_eq, ``Quick.all_test, ``Bool.decide_and].foldlM (·.addConst · (post := false)) ({} : SimpTheorems)
  let last := [``Chain.weighBlocks, ``Chain.repeatTrees, ``Chain.switch, ``Chain.waitingRoot]
  for c in [``wordStream, ``layOut, ``RootLayout.fits, ``commitRoot, ``commitWithFolded, ``foldRoots, ``hashTables] ++ last do
    let d ← getConstInfoDefn c; let wide := c ++ `wide
    let (r, _) ← simp d.value (← Simp.mkContext { Simp.neutralConfig with beta := true } #[rules] (← getSimpCongrTheorems))
    addDecl (.defnDecl { d with name := wide, value := r.expr, all := [wide] })
    addDecl (.thmDecl { name := wide ++ `eq, levelParams := [], type := ← mkEq (mkConst c) (mkConst wide), value := ← r.getProof })
    if c ∉ last then rules ← rules.addConst (wide ++ `eq) else
      copies [wide]; let q := mkConst (wide ++ `quick)
      addDecl (.defnDecl { d with name := c ++ `quick, value := q, hints := .abbrev, all := [c ++ `quick] })
      addDecl (.thmDecl { name := c ++ `quick_eq, levelParams := [], type := ← mkEq (mkConst c) (mkConst (c ++ `quick)), value := ← mkEqTrans (mkConst (wide ++ `eq)) (mkConst (wide ++ `quick_eq)) })
end Readable.Kernel
