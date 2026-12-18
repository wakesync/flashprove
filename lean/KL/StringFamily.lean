-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StringFamily.lean: families of proof systems at a given public string, with links and modes. -/
import KL.StringAt
import KL.IndexModes
set_option autoImplicit false
namespace KL
open FlashProve FlashProve.Compiler FlashProve.Compiler.Proof VerifiableInference HashCore OffString
open scoped ENNReal NNRat
section
variable {W G V : Type} (P : LinkedProtocol W G V) (s : List Compiler.Bytes)
theorem off_first {N S : Type} [DecidableEq N] {part : Committed N S} (trees : part.RegularTrees) (string c file kept) : Off (part.first string c file kept) Any := by
  unfold Committed.first
  refine off_whole (seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ _ => seq (off_read _) fun _ _ =>
    seq (offLiftR (off_commitment part _)) fun _ _ => seq (offGuardR _) fun _ _ => seq (offLiftR (off_fileHashes part)) fun _ _ => seq (P := Any) ?_ fun _ _ => ret trivial)
  split
  · exact seq (off_unseal part _) fun _ _ => seq (off_start (trees.2.2 _ _) _ _ (List.forall_mem_cons.2 ⟨trees.1, List.forall_mem_singleton.2 (seal_regular part)⟩)) fun _ _ => offGuardR _
  · exact seq (offLiftR (off_keep part _ _)) fun _ _ => seq (offGuardR _) fun _ _ => off_set _
theorem off_part {N S : Type} [DecidableEq N] {part : Committed N S} {link} (a : part.RegularTrees) (b : (part.via link).RegularTrees) (string c file kept later k) : Off (part.resolve link string c file kept later k) Any := by
  unfold Committed.resolve
  refine seq (offGuardC _) fun _ _ => ?_
  split; · exact ret trivial
  exact seq (offGuardC _) fun _ _ => seq (off_first a ..) fun _ _ => seq (off_first b ..) fun _ _ => seq (offLiftC (off_keep ..)) fun _ _ => ret trivial
end
variable {T : ServiceTypes} {G V : Type} (F : Iop.Family T.Mode T.Weights G V) (L : Iop.FamilyLayout T.Mode F.Name T.Proof) (s : List Compiler.Bytes)
variable {F L s} {errors : Iop.FamilyErrors T.Mode} {round string : ℝ≥0∞} {charge : Compiler.FileKind → ℝ≥0∞} {fields : ℕ}
def Leafy {W} (P : LinkedProtocol W G V) : Prop := P.RegularTrees ∧ (P.model.via P.links.model).RegularTrees ∧ ∀ part ∈ P.safeguard, (part.via P.links.safeguard).RegularTrees
end KL
