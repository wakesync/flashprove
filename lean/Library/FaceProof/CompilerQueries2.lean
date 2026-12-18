-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/CompilerQueries2.lean: counting the queries of the compiled verifier.
-/
import FaceProof.CompilerQueries
import FaceProof.RoundSealed
import VerifiableInference.LabelledZeroKnowledgeTools
import FaceProof.CountGaps
import Face.CompilerService
import FaceProof.UnionBound
import FaceProof.HashEq
set_option maxHeartbeats 2000000
noncomputable section
set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference HashCore Counted

theorem few_start {Name α : Type} [DecidableEq Name] {rounds : Rounds Name α} {roots : List (Name × TreeShape × Bytes)} {n : ℕ}
    (h : ∀ t, Few (rounds.run t roots) n Any) (label : String) (statement : Bytes) :
    Few (rounds.start label statement roots) (1 + n) Any :=
  step (liftR (few_chain _ _ _)) (fun _ _ => few_le (h _) (by omega)) (by omega)

variable {Name Secret Weights Safeguard Verdict : Type}

theorem few_files (part : Committed Name Secret) (two : part.publicFiles.length ≤ 2) : Few part.fileHashes 2 Any :=
  step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ _ => done trivial) (by omega)

theorem few_set : Few (set ([] : Bytes) : Reading PUnit) 0 Any := fun _ => done (m := _root_.FlashProve.Compiler.Check) trivial

/-- The one-time proof of a part costs at most n, and there are at most two public files. -/
def Cheap [DecidableEq Name] (part : Committed Name Secret) (n : ℕ) : Prop :=
  part.publicFiles.length ≤ 2 ∧ ∀ string options root sealRoot t,
    Few ((part.rounds string options).run t [(part.anchor.1, part.anchor.2, root), (part.sealName, part.sealShape, sealRoot)]) n Any

theorem few_point (part : Committed Name Secret) (root : Bytes) : Few (part.point root) 2 Any :=
  step (few_chain _ _ _) (fun _ _ => few_cell _ _) (by omega)

theorem small_seal (M : ℕ) (part : Committed Name Secret) : Small M part.sealShape :=
  ⟨by simp [Committed.sealShape], fun _ e => nomatch e⟩

theorem few_unseal (part : Committed Name Secret) (sealRoot : Bytes) : Few (part.unseal sealRoot) 3 Any := by
  have opening : Few (part.sealShape.opening sealRoot [0]) 1 Any := by
    simp only [TreeShape.opening, List.mapM_cons, List.mapM_nil, seal_hash, bind_assoc, pure_bind, List.map_cons, List.map_nil,
      TreeShape.checkLeaves, if_neg (seal_notFours part)]
    iterate 2 refine step (few_read _) (fun _ _ => ?_) (Nat.zero_le _)
    refine step (liftR (few_hash _)) (fun _ _ => ?_) le_rfl
    exact step (few_paths _ _ _) (fun _ _ => done trivial) (by simp [Committed.sealShape])
  unfold Committed.unseal
  refine step (a := 0) (P := Any) (fun _ => done (m := _root_.FlashProve.Compiler.Check) trivial) (fun _ _ => ?_) (Nat.zero_le _)
  refine step opening (fun _ _ => ?_) (by omega)
  refine step (liftR (few_point _ _)) (fun _ _ => ?_) (by omega)
  refine step (guardR _) (fun _ _ => ?_) (Nat.zero_le _)
  exact step (a := 0) (P := Any) (fun _ => done (m := _root_.FlashProve.Compiler.Check) trivial) (fun _ _ => done trivial) (Nat.zero_le _)

theorem few_check [DecidableEq Name] {part : Committed Name Secret} {n : ℕ} (cheap : Cheap part n) (string : List Bytes)
    (c : Commitment) (weights names : Bytes) (kept : Option Digest) :
    Few (part.check string c weights names kept) (13 + n + Nat.clog 2 part.copies)
      fun link => ∀ e ∈ link.roots, e.2.1 = part.copy.2 := by
  unfold Committed.check
  refine step (a := 10 + n) (P := Any) (few_whole ?_) (fun ⟨_, _, _⟩ _ => few_whole ?_) (by omega)
  · iterate 4 refine step (few_read _) (fun _ _ => ?_) (Nat.zero_le _)
    refine step (a := 3) (P := Any) (liftR (step (few_files part cheap.1) (fun _ _ => few_digest _) (by omega))) (fun _ _ => ?_) (by omega)
    refine step (guardR _) (fun _ _ => ?_) (Nat.zero_le _)
    refine step (liftR (few_files part cheap.1)) (fun _ _ => ?_) (by omega)
    refine step (a := 5 + n) (P := Any) ?_ (fun _ _ => done trivial) (by omega)
    split
    · refine step (few_unseal _ _) (fun _ _ => ?_) (by omega)
      exact step (few_start (cheap.2 _ _ _ _) _ _) (fun _ _ => few_le (guardR _) (Nat.zero_le _)) (by omega)
    · exact step (a := 2) (P := Any) (liftR (step (few_hash _) (fun _ _ => few_digest _) (by omega)))
        (fun _ _ => step (guardR _) (fun _ _ => few_le few_set (Nat.zero_le _)) (Nat.zero_le _)) (by omega)
  · iterate 2 refine step (few_read _) (fun _ _ => ?_) (Nat.zero_le _)
    refine step (guardR _) (fun _ _ => ?_) (Nat.zero_le _)
    refine step (liftR (few_hash _)) (fun _ _ => ?_) (by omega)
    refine step (few_paths _ _ _) (fun _ _ => ?_) (by rw [List.length_singleton]; omega)
    refine step (few_read _) (fun _ _ => ?_) (Nat.zero_le _)
    refine step (guardR _) (fun _ _ => ?_) (Nat.zero_le _)
    iterate 2 refine step (liftR (few_hash _)) (fun _ _ => ?_) (by rw [List.length_singleton]; omega)
    exact done fun e he => by rw [List.mem_singleton.1 he]

theorem few_client (p : Protocol Weights Safeguard Verdict) {a b c d M : ℕ} (model : Cheap p.model a) (small : Small M p.model.copy.2)
    (guard : ∀ part ∈ p.safeguard, Cheap part b ∧ Nat.clog 2 part.copies ≤ d ∧ Small M part.copy.2)
    (batch : ∀ string options x y t roots, (∀ e ∈ roots, Small M e.2.1) → Few ((p.rounds string options x y).run t roots) c Any)
    (textOnly : Bool) (com : Commitment) (prompt output : List Token) (files : ProofFiles) (kept : KeptDigests) :
    Few (p.checkClient textOnly com prompt output files kept)
      (32 + p.randomString.length + a + b + c + d + Nat.clog 2 p.model.copies + Nat.clog 2 p.slots) Any := by
  unfold Protocol.checkClient
  refine step (a := 29 + p.randomString.length + a + b + c + d + Nat.clog 2 p.model.copies) (P := Any) ?_
    (fun ⟨_, _⟩ _ => few_whole ?_) (by omega)
  · unfold Protocol.checkBatch
    refine step (liftC (few_mapM (c := 1) fun _ _ => few_hash _)) (fun _ _ => ?_) (by omega)
    refine step (few_check model _ _ _ _ _) (fun first h1 => ?_) (by omega)
    refine step (a := 13 + b + d) (P := fun link => ∀ e ∈ link.roots, Small M e.2.1) ?_ (fun second h2 => few_whole ?_) (by omega)
    · split
      · rename_i part e
        obtain ⟨cheap, depth, small'⟩ := guard part e
        exact mono (few_check cheap _ _ _ _ _) (fun link h e he => (h e he).symm ▸ small') (by omega)
      · exact done fun _ he => nomatch he
    · iterate 3 refine step (few_read _) (fun _ _ => ?_) (Nat.zero_le _)
      refine step (liftR (few_files _ model.1)) (fun _ _ => ?_) (by omega)
      refine step (few_start (fun t => batch _ _ _ _ t _ ?_) _ _) (fun _ _ => done trivial) (by omega)
      exact List.forall_mem_append.2 ⟨fun e he => (h1 e he).symm ▸ small, h2⟩
  · iterate 5 refine step (few_read _) (fun _ _ => ?_) (Nat.zero_le _)
    refine step (a := 1) (P := Any) ?_ (fun ⟨_, _⟩ _ => ?_) (by omega)
    · split
      · iterate 2 refine step (few_read _) (fun _ _ => ?_) (Nat.zero_le _)
        exact step (liftR (few_hash _)) (fun _ _ => done trivial) (by omega)
      · exact step (guardR _) (fun _ _ => step (few_read _) (fun _ _ => done trivial) (Nat.zero_le _)) (Nat.zero_le _)
    · iterate 2 refine step (liftR (few_hash _)) (fun _ _ => ?_) (by omega)
      exact step (few_paths _ _ _) (fun _ _ => few_le (guardR _) (Nat.zero_le _)) (by rw [List.length_singleton]; omega)

/-- The parts of a client's check are counted, within n in all. -/
def Protocol.Sized (p : Protocol Weights Safeguard Verdict) (n : ℕ) : Prop :=
  ∃ a b c d M, Cheap p.model a ∧ Small M p.model.copy.2 ∧ (∀ part ∈ p.safeguard, Cheap part b ∧ Nat.clog 2 part.copies ≤ d ∧ Small M part.copy.2) ∧
    (∀ string options x y t roots, (∀ e ∈ roots, Small M e.2.1) → Few ((p.rounds string options x y).run t roots) c Any) ∧
    32 + p.randomString.length + a + b + c + d + Nat.clog 2 p.model.copies + Nat.clog 2 p.slots ≤ n

theorem Protocol.Sized.client {p : Protocol Weights Safeguard Verdict} {n : ℕ} (h : p.Sized n) (textOnly com prompt output files kept) :
    Few (p.checkClient textOnly com prompt output files kept) n Any :=
  let ⟨_, _, _, _, _, model, small, guard, batch, le⟩ := h
  few_le (few_client p model small guard batch ..) le

end FlashProve.Compiler
