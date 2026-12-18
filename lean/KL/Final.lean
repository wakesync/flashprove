-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Final.lean: steps of the final statements, for the direct verifier, which computes the index. KL/FinalTop has the six in their last form. For every line-up whose files pass. 4 to 6 say something only where a provider exists (KL/FinalMore: provider_served, nothingIsEmpty), and of renewals where klq accepts the plans (KL/FinalPlans). -/
import KL.FinalServe
namespace KL.Final
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference CommitAndProve
open Quick.Run (L)

/-! ## The executable verifier -/

theorem executableVerifier_eq_leanVerifier (files : PublicFiles) (accepted : files.Accepted) (log commitment safeguardCommitment bytes shared links clients evidence) :
    let answer := executableVerifier files log commitment safeguardCommitment bytes shared links clients evidence
    match files.readPlaces bytes with
    | some places => let proof file : files.Proof := (places, shared.files safeguardCommitment file, links.files)
      answer.1 = clients.map (fun (prompt, output, file) => leanVerifier files commitment prompt output (proof file)) ∧
      (fun slot => (answer.2.bind (·.lookup slot)).map (places, ·)) = leanBitsRead files (commitment, safeguardCommitment) (proof .empty) (evidence.map L)
    | none => answer = (clients.map fun _ => false, none) :=
  Proof.answers files accepted log commitment safeguardCommitment bytes shared links clients evidence

/-! ## Six statements. In 1 to 3 and 6 a cheating prover picks places and links with each proof. In 4 to 6 one rule, right at all secrets, fills the provider's tables, and the simulators read it. -/

/-- **1.** A yes is true of the extracted weights, and the commitment opens to no others. -/
theorem soundness (setup : Setup) (prover : setup.Prover) :
    SoundForWith (setup.system prover) setup.extractor setup.ValidOutput soundnessError ∧
    BindsWith (setup.system prover) setup.extractor soundnessError :=
  ⟨Proof.sound setup prover, (Proof.binds setup).1 prover.1⟩
/-- **2.** At G = 0, each token of an accepted output is the one that the committed function draws. -/
theorem soundAndBinding (setup : Setup) (prover : setup.Prover) (scoreClass : ℕ) (exact : scoreClass % 7 = 0) :
    SoundAndBinding (setup.systemAtClass prover scoreClass) soundnessError :=
  Proof.atClass setup prover scoreClass exact
/-- **5, weaker form** (see Older.zeroKnowledge). Views of corrupted clients, and of the bit check, are simulated from places and leak, on one copy and with renewals, by simulators that read the provider's plans and its rule. -/
theorem zeroKnowledge [Lifetime] {setup : Setup} (provider : Provider setup) (safeguard : setup.Safeguard) (weights : setup.Weights) :
    (ZeroKnowledgeBy provider.simulatorForClients (provider.service safeguard weights) (provider.clientLeak weights) { provider.limits with parts := 0 } (zeroKnowledgeError setup) ∧
      ZeroKnowledgeBy provider.simulatorForBits (provider.service safeguard weights) (provider.leakWithBits safeguard weights) provider.limits (zeroKnowledgeError setup)) ∧
    ∀ budget, provider.Renews budget → ZeroKnowledgeBy (provider.simulatorWithLinks budget) (provider.serviceWithLinks budget safeguard weights)
      (provider.leakWithLinks safeguard weights) provider.limitsWithLinks (zeroKnowledgeErrorWithLinks setup) :=
  ⟨Proof.hides provider safeguard weights, (Proof.hidesLinked provider · · safeguard weights)⟩
end KL.Final
