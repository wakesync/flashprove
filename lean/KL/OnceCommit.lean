-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceCommit.lean: klv commit, the check of one commitment's one-time proof alone. -/
import KL.OnceEntry
namespace KL.Klv
open KL.Hash FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
/-- The one-time proof of the model (false) or the safeguard (true). -/
def Kept.commit (k : Kept) (guard log : Bool) (c : Commitment) (w : ByteArray) : Option (Bytes × Bytes × Bytes) := let T := k.papers
  bif guard then File.first (blake true) (Hash.drawn true) (T.guard.committed true) (once T log T.index T.guard k.guard) c w T.guard.roots
  else File.first (blake true) (Hash.drawn true) (T.model.committed false) (once T log {} T.model k.model) c w T.model.roots
end KL.Klv
namespace KL.Entry
open KL.Klv KL.Hash FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
/-- **klv commit**, on a kept file that waits for no seal and has a batch's steps. -/
def committing (guard : Bool) (text : Option String) (log : Bool) (c : Commitment) (build : String) (digest a w : ByteArray) : Bool :=
  fits text build (noteOf a) ∧ (if L (blake false a) = L digest then readKept a else none).any fun k => (¬(k.papers.open ∨ k.papers.openOnce) ∧ k.batch.1.ops ≠ .reject) ∧ (told "one-time proof" (k.commit guard log c w)).isSome
attribute [local irreducible] noteOf blake readKept readThin writeThin writeKept fits baseNote Kept.commit in
/-- A base is refused. -/
theorem committing_base {build d a b own} (room : split build d a = some (b, own)) (guard text log c digest w) : committing guard text log c build digest b w = false := by
  simp only [split, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at room
  obtain ⟨k, -, ⟨-, q, -⟩, e, -⟩ := room; rw [e] at q
  refine decide_eq_false fun y => ?_
  have y := y.2; split at y; swap; · cases y
  rw [q, Option.any_some] at y; exact (of_decide_eq_true y).1.2 rfl
/-- **klv commit on a base**, beside a room's own part, whose note tells the statement and names the base. Neither waits for a seal. -/
def committingBase (guard : Bool) (text : Option String) (log : Bool) (c : Commitment) (build : String) (digest own digest' b w : ByteArray) : Bool := let note := noteOf own 3
  fits text build note ∧ (if L (blake false own) = L digest then readThin own else none).any fun t => (noteOf b = baseNote build t.ids.1 ∧ ¬(t.papers.open ∨ t.papers.openOnce)) ∧
    (if L (blake false b) = L digest' then readKept b else none).any fun k => ¬k.papers.openOnce ∧ (told "one-time proof" (k.commit guard log c w)).isSome
theorem base_commit (k : Kept) (guard log c w) : (base k).commit guard log c w = k.commit guard log c w := by
  obtain ⟨a, b⟩ := k.tied_lean (T := (base k).papers) rfl log
  cases guard <;> simp only [Kept.commit, cond_true, cond_false]
  · rw [← once_of (a _ _ (.head _))]; rfl
  · rw [← once_of (b _ _ (.head _))]; rfl
attribute [local irreducible] noteOf blake readKept readThin writeThin writeKept fits baseNote Kept.commit Kept.fused in
/-- **Its yes gives that of klv commit's test on the room's kept file**, for its statement, unless two bases have one digest. -/
theorem committingBase_eq {build a a' b b' own own' d d' guard text log c digest digest' w} (room : split build d a = some (b, own)) (other : split build d' a' = some (b', own'))
    (yes : committingBase guard text log c build digest own digest' b' w) (noCollision : noteOf b = noteOf b' → b = b') :
    fits text build (noteOf a) ∧ ∃ k ∈ readKept a, ¬k.papers.openOnce ∧ (k.commit guard log c w).isSome := by
  simp only [split, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at room other
  obtain ⟨k, ⟨-, r⟩, ⟨⟨p, n⟩, q, m⟩, e, e'⟩ := room; rw [e] at q m; rw [e'] at p n
  generalize L (blake false (writeKept (base k))) = mark at p m; clear e e' other
  obtain ⟨fit, y⟩ := of_decide_eq_true yes; rw [n] at fit
  obtain ⟨t, u, y⟩ := (Option.any_eq_true _ _).1 y; cases p.symm.trans (Option.ite_none_right_eq_some.1 u).2
  obtain ⟨⟨g, -⟩, y⟩ := of_decide_eq_true y
  obtain rfl := noCollision (m.trans g.symm)
  obtain ⟨x, u, y⟩ := (Option.any_eq_true _ _).1 y; cases q.symm.trans (Option.ite_none_right_eq_some.1 u).2
  rw [told_eq, base_commit] at y
  exact ⟨fit, k, r, of_decide_eq_true y⟩
end KL.Entry
