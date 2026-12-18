-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KlvFuse.lean: what is kept, with routines for the late primes. -/
import KL.KlvMany
import KL.LateFuse
namespace KL.Klv
open KL.File KL.Hash KL.Act KL.Fuse HashCore.F128 FlashProve FlashProve.Compiler
/-- The public leaves that are the same in all batches. -/
def lasting (T : Papers) : List ℕ := T.part.book.base.filter fun i => 13 ≤ i ∧ i ∉ T.lists.map (·.1) ∧ i ∉ T.index.made.map (·.1)
def fused (T : Papers) (A : Ahead) : Ahead := let m := mapOf ((lasting T).map fun i => (i, some (Task.spawn fun _ => T.data.rep T.part i))) {}
  let g := guide m.contains T.part.data (A.checks.flatMap (ids ·.terms)) A.ops
  if A.ops.sane then { A with ops := fuse (fun i => (m.getD i none).map (·.get)) g.get? [] {} {} {} A.ops } else A
def Kept.fused (k : Kept) : Kept := let A := Klv.fused k.papers k.batch.1; { k with batch := (A, if k.batch.2 = k.batch.1 then A else Klv.fused k.papers k.batch.2) }
theorem online_fused {T S : Papers} (e : S.part = T.part ∧ S.index = T.index ∧ ∀ i ∉ T.lists.map (·.1), S.data.leaves T.part i = T.data.leaves T.part i) (log A o d d') :
    (online S true log (fused T A.1, fused T A.2) o d d').rounds = (online S true log A o d d').rounds := by
  let M : Meaning := ⟨default, default, default, default⟩
  simp only [online, pick, ← apply_ite (fused T), if_true]
  generalize (if Iop.isSecond o then A.2 else A.1) = A
  unfold fused; dsimp only; split; swap; rfl
  have key {ops : Ops} (s : ops.sane) := rounds_ops (G := (S.guarded M).toGround) (makes S.kinds rfl) log A.works.toArray (fun i => treeOf ((cardsAt S.cards (Iop.isSecond o)).getD i 0))
    (fun _ _ _ => tests_eq (T := S) (M := M) rfl (cs := fun _ => A.checks) (b := false) log) s 0 0 0 (both_fed (T := S) (M := M) (inp := S.terms.packedInputs S.spans S.room S.own) rfl d d' _)
  refine (key (fuse_sane _ _ ‹_›)).trans (.trans (congrArg (Iop.Verifier.dress _ · 0 0 0) (fuse_eq _ ⟨fun i r m => ?_, by simp⟩)) (key ‹_›).symm)
  rw [graph, Std.HashMap.getD_empty] at m; split at m <;> cases m
  obtain ⟨a, b⟩ := List.mem_filter.1 ‹_›
  obtain ⟨b, x, y⟩ := of_decide_eq_true b
  refine .trans ?_ (e.2.2 i x)
  simp only [Guarded.seenBoth, System.seenBatch, System.seen, System.beyond_batch]
  iterate 5 rw [if_neg (by rintro rfl; cases b <;> contradiction)]
  exact (if_pos (show i ∈ S.part.book.base from e.1 ▸ a)).trans ((make_old (e.2.1 ▸ y)).trans (e.1 ▸ rfl))
theorem under_same (T : Papers) (b) : ∀ i ∉ T.lists.map (·.1), (T.under b).data.leaves T.part i = T.data.leaves T.part i := fun i b => by
  have (g : ℕ × Bool × Array ℕ → Datum) : (T.lists.map fun q => (q.1, g q)).lookup i = none := List.lookup_eq_none_iff.2 (List.forall_mem_map.2 fun q k => by simpa using fun e : i = q.1 => b (e ▸ List.mem_map_of_mem k))
  simp only [Data.leaves, Data.rep, Papers.under, List.lookup_append, this]; rfl
theorem onOpened_fused [SlotsRead] (log k h) : onOpened log (some (Kept.fused k, h)) = onOpened log (some (k, h)) := by
  funext proof layout all evidence
  have : k.fused.batch = (fused k.papers k.batch.1, fused k.papers k.batch.2) := by unfold Kept.fused; dsimp only; split <;> simp only [*]
  simp only [onOpened, Option.filter_some, show k.fused.papers = k.papers from rfl]
  split_ifs; swap; rfl
  refine congrArg (fun x => (clients _ true x all, readingsBy _ x evidence)) (if_congr .rfl (congrArg _ (funext fun q => congrArg _ ?_)) rfl)
  rw [this]; refine batch_congr (blake_eq true) (coin_eq true) (online_fused ?_ log k.batch) ..
  cases layout; exacts [⟨rfl, rfl, fun _ _ => rfl⟩, ⟨rfl, rfl, under_same _ _⟩]
end KL.Klv
