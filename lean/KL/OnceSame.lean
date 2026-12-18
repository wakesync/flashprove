-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceSame.lean: the form of one-time programs from klv's test, and their rows from their index's frame. -/
import KL.OnceFormed
import KL.IndexNamed
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference Klv Bridge HashCore.F128
variable {p : ℕ} [Big p]
namespace Guarded
variable {S : Guarded p}
theorem stackAt_same (F : S.FormedOnce) (guard s) : (S.stackAt guard s).toPrograms = (S.stack guard).toPrograms ∧ (S.stackAt guard s).pt = (S.stack guard).pt ∧
    ∀ i ∈ (S.stack guard).once.book.base, (S.stackAt guard s).onceData i = (S.stack guard).onceData i := by
  cases guard; exacts [⟨rfl, rfl, fun _ _ => rfl⟩, ⟨rfl, rfl, fun i m => make_old (F.2 i m)⟩]
theorem FormedOnce.at (F : S.FormedOnce) (guard s) (has : (S.stack guard).once.near.isSome) : (S.stackAt guard s).FormedOnce ∧ (S.stackAt guard s).onceRows = (S.stack guard).onceRows := by
  obtain ⟨a, -, c⟩ := stackAt_same F guard s; have k := F.1 guard has; have G : (S.stackAt guard s).FormedOnce := by rw [a]; exact k
  exact ⟨G, k.rows_eq G (by rw [a]) fun i m => let ⟨_, _, k⟩ := k.parts; c i (k.2.2.2.2.1 i m).1⟩
theorem stack_tagged (tags guard) : (S.onceTagged tags).stack guard = (S.stack guard).tagged (tags guard) := by cases guard <;> rfl
theorem stackAt_tagged (tags guard s) : (S.onceTagged tags).stackAt guard s = (S.stackAt guard s).tagged (tags guard) := by cases guard <;> rfl
theorem FormedOnce.onceTagged (F : S.FormedOnce) (tags) : (S.onceTagged tags).FormedOnce := ⟨fun g => by have := F.1 g; cases g <;> exact this, F.2⟩
end Guarded
/-- These are the definitions that run. -/
theorem Bridge.once_runs {S : System p} {h : Half} (yes : S.accepts) (F : S.FormedOnce) (part : h.part = S.once) (tie : h.ties.1 = S.offline false) : S.onceDefined = onceFront h := by
  obtain ⟨_, e, _⟩ := (Option.any_eq_true _ _).1 (of_decide_eq_true ((of_decide_eq_true yes).2.2.2.2.2 false).2.2.1).1
  obtain ⟨x, m, n, -⟩ := F.parts
  rw [onceFront, part, tie, if_pos F.has]
  refine (Public.front_moves e).trans (congrArg _ ?_)
  simp only [Programs.start, Programs.lent, n]; rfl
/-- **Equal bytes give one index**, short of a collision. -/
theorem Bridge.once_same {S S' : System p128} {h h' : Half} (yes : S.accepts ∧ S'.accepts) (F : S.FormedOnce ∧ S'.FormedOnce) (part : h.part = S.once ∧ h'.part = S'.once) (tie : h.ties.1 = S.offline false ∧ h'.ties.1 = S'.offline false)
    (data : S.onceData = h.data.leaves h.part ∧ S'.onceData = h'.data.leaves h'.part) (bytes : onceBytes h = onceBytes h') (apart : digests (onceData h) = digests (onceData h') → onceData h = onceData h') :
    S.once.near = S'.once.near ∧ S.onceSizes = S'.onceSizes ∧ S.onceRows = S'.onceRows := by
  obtain ⟨a, b, c⟩ := once_fixed bytes apart
  have x := once_runs yes.1 F.1 part.1 tie.1; have y := once_runs yes.2 F.2 part.2 tie.2
  have n : S.once.near = S'.once.near := by rw [← part.1, ← part.2, b]
  exact ⟨n, by rw [Programs.onceSizes, n]; rfl, (F.1.rows_eq F.2 (y.trans (a.symm.trans x.symm)) fun i m => by rw [data.1, data.2, c i (x ▸ m)]).symm⟩
theorem Bridge.once_bytes {h h' : Half} (a : onceTied h) (b : onceTied h') (has : h.part.near.isSome ∧ h'.part.near.isSome) (same : h.indexFrame = h'.indexFrame)
    (apart : hexDigest (onceBytes h) = hexDigest (onceBytes h') → onceBytes h = onceBytes h') : onceBytes h = onceBytes h' :=
  apart (List.cons.inj ((once_names a has.1).1.symm.trans (same ▸ (once_names b has.2).1))).1
end KL
