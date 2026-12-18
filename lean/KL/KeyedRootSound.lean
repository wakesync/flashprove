-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootSound.lean: binding and soundness for kits under one root, for the verifier under a key. The error is twice that of one kit: once for the kits, and once for the twins. -/
import KL.KeyedRootTied
import KL.KeyedRootGrove
noncomputable section
namespace KL.Keyed.Tree
open FlashProve FlashProve.Compiler VerifiableInference Paths KL.Final KL.Klv KL.Bond KL.Bridge
open CommitAndProve.Preprocessing (Binding Soundness)
open scoped ENNReal Classical
open Keyed.Proof Keyed.Proof.OneGame Beside
variable {T : Tree}
namespace Proof
/-- All twins have the stack and the pairs of the root's maker. -/
theorem asMaker (kit) : (T.under.root kit).papers.guard = T.papers.papers.guard ∧ (T.under.root kit).pairs = T.papers.pairs := by
  have half := congrArg (·.1) (T.ties.same (T.twinOf kit)).2; have pairs := (T.alone.1 (T.twinOf kit)).2
  have plain {s : Final.Setup} {M : Footing s} {g} (t : Final.Joined M g) (no : g = false) : t.told.1 = t.root.papers.guard := by subst no; rfl
  rw [(T.checks kit).1]
  rw [plain _ (T.alone.1 _).1, plain _ (T.alone.1 _).1, T.alone.2] at half
  exact ⟨half, pairs.trans (by rw [T.alone.2])⟩
theorem taken : TakesRoot T.base T.papers := by
  have plain {s : Final.Setup} {M : Footing s} {g} (t : Final.Joined M g) (no : g = false) : TakesRoot s t.root := by subst no; exact t.accepted
  exact plain (T.ties.tie T.maker) (T.alone.1 _).1
theorem masters : T.guards ≤ T.last + 1 := by simpa using Fintype.card_le_of_injective T.keeper (Function.LeftInverse.injective T.keeps)
/-- Weights of the same rows give the same replies and verdicts. -/
theorem sameUnder {kit rows} {w w' : (T.beside.sets kit).Weights} (a : T.under.Of kit rows w) (b : T.under.Of kit rows w') (j) : let S := (T.beside.sets kit).setup j
    S.ValidOutput (w.at j) = S.ValidOutput (w'.at j) ∧ S.IsVerdict (w.at j) = S.IsVerdict (w'.at j) := by
  intro S
  let rooms := T.beside.sets kit
  have k : S.layout.branch (w.at j).1 = S.layout.branch (w'.at j).1 ∧ S.layout.at .weight (w.at j).1 (w.at j).1 = S.layout.at .weight (w'.at j).1 (w'.at j).1 :=
    (congrArg (fun L : Layout => L.branch w.1 = L.branch w'.1 ∧ L.at .weight w.1 w.1 = L.at .weight w'.1 w'.1) ((rooms.alike (T.under.room kit)).layout.trans (rooms.alike j).layout.symm)).mp (Final.Twinned.tensorsOfRoot (T.checks kit).2 a b)
  refine ⟨Final.Twinned.sameValid k, funext fun s => ?_⟩
  have g : PublicFiles.Safeguard.tensors s (w.at j) = PublicFiles.Safeguard.tensors s (w'.at j) := by rw [PublicFiles.Safeguard.tensors, Layout.at, k.1]; rfl
  unfold PublicFiles.IsVerdict PublicFiles.IsFullVerdict PublicFiles.Weights.function PublicFiles.Weights.tensors; rw [k.1, k.2, g]
end Proof
end KL.Keyed.Tree
