-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchKeyOf.lean: the commit key at a hash function, made from the record of the commit program alone. -/
import KL.OnceShare
import KL.FinalCommitKey
import KL.FinalOnceSystem
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Paths
/-- **The commit key**: root, first bytes with the tag, and rounds, under the seal of the commit program's index; none if the program has no index. It reads the record and the hash function. -/
def CommitKey.at (key : CommitKey) (h : Hash) : Option (Paths.Once ℕ) := let A := key.system.model; let made := (A.indexerOnce key.half.indexFrame).evaluate h
  if A.once.near.isSome then some (A.onceKey (fun _ => A) made.tag.1 made.sealed) else none
namespace System
variable {p : ℕ} [Big p] {A B : System p}
theorem SameOnce.steps (k : SameOnce A B) (a : A.Runs) (b : B.Runs) : (A.onceRounds = B.onceRounds ∧ ∀ s s', A.scheme.rounds A.schemeLayout true s = B.scheme.rounds B.schemeLayout true s') ∧ A.indexerOnce = B.indexerOnce ∧ A.onceSizes = B.onceSizes := by
  obtain ⟨x, y⟩ := k.ofRuns a b
  have lay (s) : A.layoutOf false (A.offline s).moves = B.layoutOf false (B.offline s).moves := congrArg (·.proof false s) y
  have draws := k.draws false
  obtain ⟨st, sz, sn, rows, ix⟩ : A.onceSteps = B.onceSteps ∧ A.onceSizes = B.onceSizes ∧ A.seen false A.onceData = B.seen false B.onceData ∧ A.rows = B.rows ∧ ∀ s, A.index (A.offline s) = B.index (B.offline s) := by
    replace a := a false; replace b := b false
    obtain ⟨⟨⟩, ⟨⟩, rfl⟩ := A; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := B; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, -⟩ := k
    exact ⟨funext fun s => opsOf_certs (a s).choose_spec (b s).choose_spec, rfl, rfl, rfl, fun _ => rfl⟩
  have f x s σ : A.onceFrom x s σ = B.onceFrom x s σ := by
    rw [onceFrom, onceFrom, ← st, ← sz, ← lay, ← ix]
    cases q : Public.keyed _ _ _ (A.onceSteps s); · rfl
    rw [Option.elim_some, Option.elim_some, Ops.verifier_ground (G' := B.toGround) (Public.keyed_made q ▸ opsOf_made (draws s))]
  have u (A : System p) s c point answer : A.scheme.proof true s c point answer = A.proofOnce (A.tie true c) point answer := rfl
  have i : A.onceIndex = B.onceIndex := funext fun _ => by rw [onceIndex, onceIndex, Programs.onceDefined, Programs.onceDefined, st, sn]
  exact ⟨⟨funext₂ fun _ _ => by simp only [onceRounds, f, sn, rows], fun _ _ => funext fun _ => by simp only [Iop.Scheme.rounds, u, x, y]⟩, funext fun _ => by simp only [indexerOnce, i, sz], sz⟩
/-- Data outside the program's list, and the format, aren't read. -/
theorem steps_data (runs : A.Runs) {data F} (same : ∀ i ∈ A.once.book.base, data i = A.onceData i) : let X : System p := { A with onceData := data, Format := F }
    X.onceRounds = A.onceRounds ∧ ∀ s s', X.scheme.rounds X.schemeLayout true s = A.scheme.rounds A.schemeLayout true s' := by
  intro X
  have u (A : System p) s c point answer : A.scheme.proof true s c point answer = A.proofOnce (A.tie true c) point answer := rfl
  refine ⟨(SameOnce.steps (A := X) (B := { A with onceData := data }) ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩ runs runs).1.1.trans (funext₂ fun _ _ => ?_), fun _ _ => funext fun _ => ?_⟩
  · have : System.seen { A with onceData := data } false data = A.seen false A.onceData := by
      funext z ans i; simp only [System.seen]; split_ifs with _ _ _ m <;> first | rfl | exact same i m
    simp only [onceRounds, this]; rfl
  · have e (l s) : X.proofOnce (X.tie l s) = A.proofOnce (A.tie l s) := proofOnce_data runs same l s
    simp only [Iop.Scheme.rounds, u, e]; rfl
end System
namespace Final
open KL.Klv KL.Bridge
/-- The key that the indexer of these files gives, for the model (false) or the block (true). -/
def PublicFiles.indexedKey (files : PublicFiles) (guard : Bool) (h : Hash) : Option (Paths.Once ℕ) := let made := files.outer.make.evaluate h guard
  files.kernel.onceKey guard (made.tag, made.sealed)
/-- **It is the key of the record.** -/
theorem indexedKey_eq (setup : Setup) (guard : Bool) (h : Hash) : setup.indexedKey guard h = (CommitKey.of setup.schedules setup.meaning guard).at h := by
  let S : Guarded p128 := setup.kernel; let K := CommitKey.of setup.schedules setup.meaning guard; let A := K.system.model
  have yes := Proof.keyed setup
  have runs : (S.stack guard).Runs := by cases guard; exacts [(System.runs (Guarded.sides yes).1 :), (System.runs (Guarded.sides yes).2 :)]
  have runs' : A.Runs := CommitKey.of_runs yes guard
  have k : (S.stack guard).SameOnce A := by
    cases guard
    · exact ⟨rfl, rfl, rfl, rfl, fun l s => by have := @CommitKey.draws _ _ _ (tries_mem setup.schedules.model l s) setup.schedules.model 0 setup.meaning.Format S.toGround K.system.toGround rfl rfl; cases l <;> exact @this⟩
    · exact ⟨rfl, rfl, rfl, rfl, fun l s => by have := @CommitKey.draws _ _ _ (tries_mem setup.schedules.guard l s) setup.schedules.guard setup.schedules.index.spare setup.meaning.Shaped S.toGround K.system.toGround rfl rfl; cases l <;> exact @this⟩
  have x := k.texts; simp only [Prod.mk.injEq] at x
  have e := k.steps runs runs'
  have made : setup.outer.make.evaluate h guard = (S.makeOne setup.onceFrame guard).evaluate h := by
    show (S.makeOnce _).evaluate h guard = _
    cases guard <;> simp only [Guarded.makeOnce, evaluate_bind, evaluate_pure, cond_true, cond_false]
  have frame : setup.onceFrame guard = K.half.indexFrame := by cases guard <;> rfl
  have fed t s : let X := (S.stackAt guard s).tagged t; let Y := (S.stack guard).tagged t
      X.onceRounds = Y.onceRounds ∧ ∀ s s', X.scheme.rounds X.schemeLayout true s = Y.scheme.rounds Y.schemeLayout true s' := by
    cases guard; · exact ⟨rfl, fun _ _ => rfl⟩
    exact System.steps_data (A := S.safe.tagged t) runs (data := S.feed s S.guardData) fun i m => by simp only [Guarded.feed, make, show S.index.made.lookup i = none from Proof.unfed setup i m]; rfl
  show S.onceKey guard _ = _
  rw [made, Guarded.onceKey, CommitKey.at, Guarded.makeOne, Guarded.hasIndex, x.1]
  split; swap; · rfl
  rw [e.2.1, frame, System.onceKey, System.onceKey, e.2.2, x.2.2.2.1, x.2.2.2.2]
  refine congrArg some (congrArg₂ (Paths.Once.mk _ _ _ _) (funext fun s => ?_) (funext fun s => ?_))
  · exact congrFun ((fed ..).1.trans ((k.tagged _).steps runs runs').1.1) _
  · exact ((fed ..).2 _ s).trans (((k.tagged _).steps runs runs').1.2 ..)
end Final
end KL
