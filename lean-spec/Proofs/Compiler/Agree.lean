-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Compiler.Batch

/-! Matching protocols are compiled to algorithms that agree at every hash function. -/

noncomputable section
namespace Statements
open FlashProve
variable {α β Secret Secret' W G : Type}

/-- How to get `avoids` from the implementation's `verifier_avoids` or `Scheme.Regular`. -/
theorem Verifier.avoids_of_dress {v : Verifier α} {out : α → β} {w : Iop.Verifier ℕ β} {layout i j k name}
    (same : w.dress layout i j k = v.toRounds out) (avoids : w.Avoids name) : v.Avoids name :=
  Proofs.Compiler.avoids_toRounds (same ▸ Proofs.Compiler.avoids_dress avoids layout i j k)

theorem OracleFormat.build_root (format : OracleFormat) (h : Hash) (salt symbol : ℕ → Bytes) (leaf : ℕ → Bytes × Bytes)
    (same : ∀ place < format.symbols, leaf place = (salt place, symbol place)) :
    ((format.build salt symbol).evaluate h).root = (format.toShape.root leaf).evaluate h :=
  Proofs.Compiler.build_root format salt symbol leaf same

theorem HolographicProtocol.drawString_eq (P : HolographicProtocol) (h : Hash) :
    P.drawString.evaluate h = (Compiler.drawString P.randomString).evaluate h := by
  rw [Compiler.drawString, HolographicProtocol.drawString, DeterministicAlgorithm.evaluate_mapM, Compiler.evaluate_mapM]; rfl

section
variable {S : Encoding Secret} {g : Bool} {part : Compiler.Committed ℕ Secret'} (m : S.Matches g part) (h : Hash)
include m

omit m in
theorem Encoding.Shaped.commit_eq (m : S.Shaped g part) {pieces string secret randomness secret' randomness'}
    (drawn : (Compiler.drawString pieces).evaluate h = string) (e : S.Encodes part string secret randomness secret' randomness') :
    (S.commit g string secret randomness).evaluate h = (part.commit pieces secret' randomness').evaluate h :=
  Proofs.Compiler.commit_eq m drawn e

theorem Encoding.Matches.commit_eq {pieces string secret randomness secret' randomness'}
    (drawn : (Compiler.drawString pieces).evaluate h = string) (e : S.Encodes part string secret randomness secret' randomness') :
    (S.commit g string secret randomness).evaluate h = (part.commit pieces secret' randomness').evaluate h :=
  Proofs.Compiler.commit_eq m.toShaped drawn e

theorem Encoding.Matches.checkFile_eq (string commitment file) :
    Check.at h (S.checkString g false string {} commitment file) = Compiler.Check.at h (part.first string commitment file none) :=
  Proofs.Compiler.checkFile_eq m ..

theorem Encoding.Matches.checkLink_eq {link} (l : S.LinkMatches g link) (string commitment file) :
    Check.at h (S.checkString g true string {} commitment file) =
      if file.head? = some 1 then Compiler.Check.at h ((part.via link).first string commitment file none) else none :=
  Proofs.Compiler.checkLink_eq m l ..
end

variable {P : HolographicProtocol} {p : P.BatchLayout}

/-- The page's files as a proof of a matching protocol. When `Q.Proof` is `ProofFiles`, this is `ProofFiles.src` by `rfl`. -/
def HolographicProtocol.Matches.proof {Q : Compiler.LinkedProtocol W G ℕ} (m : P.Matches p Q) (files : ProofStrings) :
    Q.Proof × Compiler.LinkFiles :=
  (cast (by obtain ⟨_, _, _, _, _, _, _, rfl⟩ := m; rfl) (ProofStrings.src files).1, (ProofStrings.src files).2)

variable {Q : Compiler.LinkedProtocol W G ℕ} (m : P.Matches p Q) (h : Hash)

theorem HolographicProtocol.Matches.check_eq (commitment prompt output) (files : ProofStrings) (bare : files.Bare) :
    (P.check commitment prompt output (p, {}, files)).evaluate h =
      (Compiler.Check.at h (Q.check false commitment prompt output (m.proof files))).isSome := by
  have ⟨_, _, _, _, _, _, _, parts, string, w, wl, s, sl, b⟩ := m
  subst string parts
  exact Proofs.Compiler.client_eq w wl s sl b _ _ _ _ bare

/-- The right side is the body of the implementation's `verify`s. -/
theorem HolographicProtocol.Matches.verify_eq (commitment prompt output) (files : ProofStrings) (bare : files.Bare) :
    (P.verify commitment prompt output (p, {}, files)).evaluate h =
      (VerifiableInference.DeterministicOracleAlgorithm.underRule Compiler.endRule do
        pure (← (Q.check false commitment prompt output (m.proof files)).run).isSome).evaluate h := by
  rw [HolographicProtocol.verify, evaluate_workRuled, m.check_eq _ _ _ _ _ bare, Src.evaluate_endRuled, Src.evaluate_bind]; rfl

theorem HolographicProtocol.Matches.bitCheckTest_eq (commitments : Commitment × Commitment) (prompt output) (files : ProofStrings) (bare : files.Bare) :
    (((Compiler.compileBitCheckLinked Q false).check commitments prompt output (m.proof files)).underRule Compiler.endRule).evaluate h = true ↔
      (P.verify commitments.1 prompt output (p, {}, files)).evaluate h = true ∧ files.safeguardCommitment = commitments.2 := by
  have e : (Q.files (m.proof files).1).safeguardCommitment = files.safeguardCommitment := by
    have ⟨_, _, _, _, _, _, _, parts, _, _, _, _, _, b⟩ := m
    subst parts
    exact congrArg (·.safeguardCommitment) (congrFun b.files (ProofStrings.src files).1)
  rw [HolographicProtocol.verify, evaluate_workRuled, m.check_eq _ _ _ _ _ bare, Src.evaluate_endRuled, ← e]
  exact (Eq.congr_left (Src.evaluate_bind ..)).trans decide_eq_true_iff

include m in
/-- The client's file plays no part. -/
theorem HolographicProtocol.Matches.readEvidence_eq (commitments) (files : ProofStrings) (bare : files.Bare) (evidence) (client : Bytes) :
    (P.readOpenings commitments (p, {}, files) evidence).evaluate h =
      (((Compiler.compileBitCheckLinked Q false).read commitments (ProofStrings.src { files with slotString := client }) evidence).underRule
        Compiler.endRule).evaluate h := by
  obtain ⟨_, _, _, _, _, _, _, rfl, rfl, w, wl, s, sl, b⟩ := m
  exact (Proofs.Compiler.evidence_eq w wl s sl b commitments files bare evidence client).trans (Src.evaluate_endRuled ..).symm

end Statements
