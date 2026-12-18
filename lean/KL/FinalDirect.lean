-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalDirect.lean: the executable's steps, validity of the reply, 2 and binding for the direct verifier, which computes the index itself. klv refuses files that ask no seal.
Errors are over a random hash function; files, plans, and an honest provider's secrets and routines are fixed before it. The prover is a definition, to which no program is tied. -/
import KL.FinalShared
import KL.FinalByFunction
namespace KL.Final.Direct
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open Quick.Run (L)

/-! ## The executable verifier -/

/-- On accepted files it answers as the verifier of 1 and its reading of all slots, with BLAKE2b for the hash function. -/
theorem executableVerifier_eq_leanVerifier (files : PublicFiles) (accepted : files.Accepted) (log commitment safeguardCommitment bytes shared links clients evidence) :
    let answer := executableVerifier files log commitment safeguardCommitment bytes shared links clients evidence
    match files.readPlaces bytes with
    | some places => let proof file : files.Proof := (places, shared.files safeguardCommitment file, links.files)
      answer.1 = clients.map (fun (prompt, output, file) => leanVerifier files commitment prompt output (proof file)) ∧
      (fun slot => (answer.2.bind (·.lookup slot)).map (places, ·)) = leanBitsRead files (commitment, safeguardCommitment) (proof .empty) (evidence.map L)
    | none => answer = (clients.map fun _ => false, none) :=
  Final.executableVerifier_eq_leanVerifier files accepted log commitment safeguardCommitment bytes shared links clients evidence
/-- Every answer on pinned texts but "no to all" is the executable's at a setup. klv pair keeps the texts first, and runs these steps on each request (OnRequests.program_runsTheSteps). On kept and held files: keptAndHeld_eq_executableVerifier. -/
theorem yes_givesSetup (pin texts certificates oneTimeNames batchNames statement tokens) (log commitment safeguardCommitment shared places links clients evidence) :
    let answer := Entry.onTexts clients evidence pin texts certificates oneTimeNames batchNames statement tokens log commitment safeguardCommitment shared places links
    answer = Entry.no clients ∨ ∃ setup : Setup, setup.Read pin texts statement tokens ∧ setup.Beside certificates oneTimeNames batchNames ∧ setup.shared = places.isSome ∧
      answer = executableVerifier setup log commitment safeguardCommitment (places.getD .empty) shared links clients evidence :=
  Final.yes_givesSetup ..

/-! ## One setup. In 1 to 3 and 6 a cheating prover picks places and links with each proof. -/

/-- **1.** After a yes the output is within the class that the prompt names, at the extracted weights (class 20 takes all well-formed outputs), and the commitment opens to no others. -/
theorem soundness (setup : Setup) (prover : setup.Prover) :
    SoundForWith (setup.system prover) setup.extractor setup.ValidOutput soundnessError ∧
    BindsWith (setup.system prover) setup.extractor soundnessError :=
  Final.soundness setup prover
/-- **2.** At a class that allows no gap (G = 0), each token of an accepted output is the one that the committed function draws. -/
theorem soundAndBinding (setup : Setup) (prover : setup.Prover) (scoreClass : ℕ) (exact : scoreClass % 7 = 0) :
    SoundAndBinding (setup.systemAtClass prover scoreClass) soundnessError :=
  Final.soundAndBinding setup prover scoreClass exact
/-- **4 to 6 aren't empty where klq accepts** the plans, if the setup has weights. -/
theorem providersExist (setup : Setup) {pin texts statement tokens} (read : setup.Read pin texts statement tokens) {plans veil report}
    (runs : Klp.checks setup.certificates setup.oneTimeNames setup.batchNames plans veil statement tokens pin texts = some report) (yes : report.yes) (some : Nonempty setup.Weights) :
    ∃ provider : Provider setup, provider.plans = plans ∧ 2 ^ 13 ≤ provider.batchLimit ∧ (∃ budget, provider.Renews budget ∧ 1 ≤ budget.links ∧ budget.batches = report.serves ∧ 2 ^ 13 ≤ budget.batches) ∧
      Nonempty provider.Routines ∧ (∀ safeguard weights, Nonempty (Routine setup provider.plans safeguard weights)) ∧
      ∀ weights, (∃ text, setup.relation.rel weights text ()) ∧ ∃ text : List Token × List Token, setup.WellFormed text.1 text.2 ∧ ¬setup.relation.rel weights text () :=
  have checked := plansChecker_givesProvider setup read runs yes
  let ⟨provider, planned, _, limit, once, renews⟩ := checked.2.1 some.some fun _ => []
  have many := (provider_served provider).2.2
  ⟨provider, planned, many, ⟨⟨1, report.serves⟩, renews _ (le_min once Nat.one_le_two_pow) le_rfl, le_rfl, rfl, (many.trans_eq limit).trans (min_le_left ..)⟩,
    ⟨fun weights => ⟨_, provider.routine provider.tables.blank weights⟩⟩, fun _ _ => ⟨provider.routine ..⟩, checked.1.2.2⟩
end KL.Final.Direct
