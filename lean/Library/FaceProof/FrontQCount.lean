-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/FrontQCount.lean: counting the queries of a compiled client's check where the rounds are counted at two option bytes alone and under any property of the
copies' shapes. A twin of FaceProof/CompilerQueries2's few_client, for the protocol behind a front.
-/
import FaceProof.CompilerQueries2
set_option maxHeartbeats 2000000
noncomputable section
set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference HashCore Counted

variable {Name Secret Weights Safeguard Verdict : Type}

theorem few_read_length (k : ℕ) : Few (read k) 0 fun bytes : Bytes => bytes.length = k := fun file => by
  show Few (read k file) _ _
  unfold read; split
  · next le => exact done (m := Check) (show (file.take k).length = k by rw [List.length_take]; exact Nat.min_eq_left le)
  · exact failC

/-- The check of a batch, where the rounds are counted at two option bytes alone, and under any property of the copies' shapes. -/
theorem few_batchOf (p : Protocol Weights Safeguard Verdict) {a b c d : ℕ} {Fine : TreeShape → Prop} (model : Cheap p.model a)
    (fine : Fine p.model.copy.2) (guard : ∀ part ∈ p.safeguard, Cheap part b ∧ Nat.clog 2 part.copies ≤ d ∧ Fine part.copy.2)
    (batch : ∀ string options x y t roots, options.length = 2 → (∀ e ∈ roots, Fine e.2.1) →
      Few ((p.rounds string options x y).run t roots) c Any)
    (commitments : Commitment × Commitment) (files : ProofFiles) (kept : KeptDigests) :
    Few (p.checkBatch commitments files kept) (29 + p.randomString.length + a + b + c + d + Nat.clog 2 p.model.copies) Any := by
  unfold Protocol.checkBatch
  refine step (liftC (few_mapM (c := 1) fun _ _ => few_hash _)) (fun _ _ => ?_) (by omega)
  refine step (few_check model _ _ _ _ _) (fun first h1 => ?_) (by omega)
  refine step (a := 13 + b + d) (P := fun link => ∀ e ∈ link.roots, Fine e.2.1) ?_ (fun second h2 => few_whole ?_) (by omega)
  · split
    · rename_i part e
      obtain ⟨cheap, depth, fine'⟩ := guard part e
      exact mono (few_check cheap _ _ _ _ _) (fun link h e he => (h e he).symm ▸ fine') (by omega)
    · exact done fun _ he => nomatch he
  · refine step (few_read_length 2) (fun options two => ?_) (Nat.zero_le _)
    iterate 2 refine step (few_read _) (fun _ _ => ?_) (Nat.zero_le _)
    refine step (liftR (few_files _ model.1)) (fun _ _ => ?_) (by omega)
    refine step (few_start (fun t => batch _ _ _ _ t _ two ?_) _ _) (fun _ _ => done trivial) (by omega)
    exact List.forall_mem_append.2 ⟨fun e he => (h1 e he).symm ▸ fine, h2⟩

end FlashProve.Compiler
