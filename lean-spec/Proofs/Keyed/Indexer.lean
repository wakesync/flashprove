-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Keyed.Defs

/-! The indexer's steps are the implementation's, query by query. -/

noncomputable section
namespace Proofs.Iop
open Statements FlashProve
variable {α β : Type}

/-- What the implementation's indexer makes, in the page's form. -/
def _root_.Statements.CommittedIndex.of (made : KL.Paths.Indexed KL.Tag) : CommittedIndex :=
  ⟨.of (made.tag, made.sealed), [(indexOracle, made.word, ⟨made.tree.root, made.tree.opening⟩)]⟩

theorem mapM_src (f : α → DeterministicAlgorithm β) (l : List α) : (l.mapM f).toSrc = l.mapM fun x => (f x).toSrc := by
  induction l <;> simp [*, -bind_pure_comp]

theorem drawString_src (P : HolographicProtocol) : P.drawString.toSrc = Compiler.drawString P.randomString := mapM_src ..

theorem levelAbove_src : ∀ l, (levelAbove l).toSrc = Compiler.levelAbove l
  | [] | [_] => rfl
  | a :: b :: rest => by simp only [levelAbove, Compiler.levelAbove, DeterministicAlgorithm.toSrc_bind, levelAbove_src rest]; rfl

theorem build_src (n m) (word : ℕ → Bytes) : (OracleFormat.build ⟨n, 16 * m, .whole false⟩ (fun _ => []) word).toSrc =
    KL.Paths.treeOf (KL.indexShape n m) word >>= fun t => pure ⟨t.root, t.opening⟩ := by
  have levels (l : List ℕ) (below : List (List Bytes)) (level : List Bytes) :
      (l.foldlM (fun below _ => do pure (below ++ [← levelAbove (below.getLastD [])])) (below ++ [level]) :
        DeterministicAlgorithm _).toSrc = Compiler.levelsAbove l.length level >>= fun r => pure (below ++ r) := by
    induction l generalizing below level with
    | nil => rfl
    | cons a l ih => 
      simp only [List.foldlM_cons, bind_assoc, pure_bind, DeterministicAlgorithm.toSrc_bind, List.getLastD_concat, ih, levelAbove_src]
      simp [Compiler.levelsAbove, -bind_pure_comp]
  have near : neighbours = Compiler.neighbours := by
    funext l; induction l with
    | nil => rfl
    | cons a l ih => cases l; rfl; funext places; simp only [neighbours, Compiler.neighbours, ih]
  have up (l : List Bytes) := levels (List.range (Nat.clog 2 l.length)) [] l
  simp only [List.nil_append, List.length_range] at up
  rw [OracleFormat.build, KL.Paths.treeOf, Compiler.TreeShape.build]
  simp only [DeterministicAlgorithm.toSrc_bind, mapM_src, bind_assoc]
  refine bind_congr fun l => ?_
  rw [if_neg (by simp [OracleFormat.InFours]), if_neg (by simp [Compiler.TreeShape.InFours, KL.indexShape])]
  simp only [Tree.over, DeterministicAlgorithm.toSrc_bind, up, bind_assoc, pure_bind, DeterministicAlgorithm.toSrc_pure, near]
  rfl
end Proofs.Iop
