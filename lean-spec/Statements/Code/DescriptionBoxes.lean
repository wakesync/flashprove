-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.BlackBoxes
import Statements.Code.ArgumentCalls
import Statements.Code.Batches
import Statements.Code.Core
import Statements.Code.Deployments
import Statements.Code.Derive
import Statements.Code.DescriptionTools
import Statements.Code.Equality
import Statements.Code.Fixed
import Statements.Code.Fixing
import Statements.Code.JudgeRelation
import Statements.Code.JudgedArgument
import Statements.Code.LabelsApart
import Statements.Code.LateStarts
import Statements.Code.PartialCounting
import Statements.Code.PartialProving
import Statements.Code.Represented
import Statements.Code.Shared
import Statements.Code.Slots
import Statements.Code.StoredCalls
set_option autoImplicit false
namespace Statements

/-! **Checker programs.** A _checker program_ has the following entries, and the theorems are about that of FlashProve ("Protocol validity checker" of STATEMENTS.html). Those of Sections 1 to 7 use only the first row.

A validity checker (`ValidityChecker`).
- An extended prover check for it (`ExtendedProverCheck`).
- A second validity checker, for judge models ("Judge models: a second model as a safeguard, and long requests in segments" of STATEMENTS.html).
- A same-weights validity checker for the first one (`SameWeightsChecker`).
- A compatibility check for these checkers (`CompatibilityCheck`).
- A check of the two protocol descriptions of a judge model, with a number of link proofs, beside a list of same-weights descriptions ("Multi-protocol systems: all protocols of one provider" of STATEMENTS.html).
- A map that selects one length variant of a verifier description, and one that lists its data files ("Cached checks and further entry points of the executable verifier" of STATEMENTS.html).
- The _security-bits calculator_, two maps that compute counted errors (`CountedErrors`) for a length variant, or refuse, and a bound on hash queries ("Refinements: smaller errors, staggered digests, any number of queries" of STATEMENTS.html).
Three tests pass or fail.

- The _test of the fixed tables_ compares the fixed tables of the quantization schemes with exact functions ("Approximation properties of the evaluation" of STATEMENTS.html).
- The _test of public numbers_ does so for the curves and scales that a class definition in `int_transformer` writes.
- The _test of model blocks_ examines a resolved class definition (`blocksHaveSecrets`). -/
structure CheckerProgram where
  core : ValidityChecker
  extendedCheck : ExtendedProverCheck core
  judge : ValidityChecker
  sameWeights : SameWeightsChecker core
  compatibility : ∀ w : SharingMap,
    (Fin w.batchProvers → core.VerifierDescription ×
      core.ProverDescription × ChosenProofBound) →
    (Fin w.judges → judge.VerifierDescription ×
      judge.ProverDescription × ChosenProofBound) →
    (Fin w.comparisons → sameWeights.Description ×
      sameWeights.ProverDescription) → Option Bool
  judgeBesideSameWeights : judge.VerifierDescription →
    judge.ProverDescription → (links : ℕ) →
    List sameWeights.Description → Bool
  variantAlone : core.VerifierDescription → (variant : ℕ) →
    core.VerifierDescription
  dataFiles : core.VerifierDescription → List String
  countErrors : core.VerifierDescription → (variant : ℕ) →
    Option CountedErrors
  countQueries : core.VerifierDescription → ℕ
  fixedTablesPass : Unit → Bool
  publicNumbersPass : KL.Dsl.Spec → Bool
  modelBlocksPass : KL.Dsl.Spec → Bool

/-! **Translator families.** A _translator family_, for a checker program $K$ (`CheckerProgram`), has the following entries, and the theorems are about that of FlashProve ("Description-to-IOP translator" of STATEMENTS.html). Those of Sections 1 to 7 use only the first row.

- A translator (`Translator`) for the first validity checker of $K$.
- For each verifier description and each of the two secrets, a code for matrices (`MatrixCode`).
- An extended translator for it (`ExtendedTranslator`).
- A translator for the validity checker of judge models.
- A same-weights translator (`SameWeightsTranslator`) for the same-weights validity checker.
- A system translator (`SystemTranslator`) for these checkers and translators (`SystemTools`) and the compatibility check of $K$. -/
structure TranslatorFamily (K : CheckerProgram) where
  core : Translator K.core
  matrixCode : K.core.VerifierDescription → (ofSafeguard : Bool) → MatrixCode
  extended : ExtendedTranslator core
  judge : Translator K.judge
  sameWeights : SameWeightsTranslator K.sameWeights
  system : SystemTranslator
    (X := { models := core, extended := K.extendedCheck
            judges := judge, comparisons := sameWeights })
    K.compatibility

/-! **The checkers and translators of a translator family.** A translator family (`TranslatorFamily`) and its checker program give checkers and translators of a multi-protocol system (`SystemTools`), with their first entries for batch provers. -/
abbrev TranslatorFamily.systemTools {K : CheckerProgram}
    (T : TranslatorFamily K) : SystemTools :=
  { models := T.core, extended := K.extendedCheck
    judges := T.judge, comparisons := T.sameWeights }

/-! **Verifier programs.** A _verifier program_, for a checker program $K$ (`CheckerProgram`), has the following entries, and the theorems are about that of FlashProve ("Executable verifier (Lean)" of STATEMENTS.html). Those of Sections 1 to 7 use only the first row. Some entries also take a build number (`executableIsTheVerifier`), an option for logging, or both.

The executable verifier takes a verifier description, the number of a length variant, bytes for a batch layout or none, a digest for the weights, a proof-string tuple (`ProofStrings`), and requests (`ProofRequest`), each with a client string and an opening (`HolographicProtocol.readOpening`). It returns a list of decisions.
A caching verifier (`CachingVerifier`).
- The executable verifier of same-weights proofs, which returns a number (`sameWeightsExecutableIsTheVerifier`).
- The _entry point for judge bits_, which verifies the safeguard bits of a judge model or refuses (`executableJudgeCallsAreRight`).
- The _entry point for the flag bit_, which combines all safeguard bits into one or returns nothing.
- A function that cuts a request segment (`requestPieces`) out of a prompt and an output, or returns nothing.
- The aggregate score test, which passes or fails a record group (`KL.Final.Record`) and checks no proof. FlashProve's is a copy of code of the Lean verifier program.
- The executable verifier and the caching verifier that also check requests by slot (`SlotRequest`). The first returns two lists of decisions.
- A map from a hash and a client's batch (`ClientBatch`) to the digest that the program prints. -/
structure DescriptionVerifier (K : CheckerProgram) where
  verify : K.core.VerifierDescription → (build : ℕ) → (logging : Bool) →
    (variant : ℕ) → (batchLayout : Option Bytes) → Commitment →
    ProofStrings → List (ProofRequest × Bytes × Bytes) → List Bool
  caching : (build : ℕ) → CachingVerifier K.core
  verifySameWeights : K.core.VerifierDescription →
    K.sameWeights.Description → (logging : Bool) → (M C : Commitment) →
    ProofStrings → ProofRequest → (opening : Bytes) → ℕ
  verifyJudge : KL.Dsl.Spec → K.judge.VerifierDescription → (build : ℕ) →
    (logging : Bool) → (name : String) → Commitment → ProofStrings →
    (batches : List (Bytes × List (ℕ × ℕ × Bytes × Bytes))) →
    (records : List (ℕ × KL.Eval.Request)) → Option (List (Option Bool))
  combineBits : KL.Dsl.Spec → (bits : ℕ) → (bit : Bool) → Option Bool
  cutRequest : (first length k : ℕ) → (prompt reply : List ℕ) →
    Option (List ℕ × List ℕ × ℕ × ℕ)
  aggregateScoreTest : KL.Final.Record → Bool
  verifyWithSlots : K.core.VerifierDescription → (build : ℕ) →
    (logging : Bool) → (variant : ℕ) → (batchLayout : Option Bytes) →
    Commitment → ProofStrings → List (ProofRequest × Bytes × Bytes) →
    List SlotRequest → List Bool × List Bool
  cachingWithSlots : (build : ℕ) → List SlotRequest → CachingVerifier K.core
  printedDigest : (hash : Bytes) → ClientBatch → Bytes

/-! **The checker program of FlashProve.** This is the checker program (`CheckerProgram`) with these entries. -/
abbrev validityChecker : CheckerProgram where
  core := flashProveChecker
  extendedCheck := flashProveExtendedProverCheck
  judge := judgeModelChecker
  sameWeights := flashProveSameWeightsChecker
  compatibility := flashProveCompatibilityCheck
  judgeBesideSameWeights := checkJudgeBesideSameWeights
  variantAlone := variantAlone
  dataFiles := descriptionFiles
  countErrors := countErrors
  countQueries := countQueries
  fixedTablesPass := testFixedTables
  publicNumbersPass := testPublicNumbers
  modelBlocksPass := testModelBlocks

/-! **The translator family of FlashProve.** This is the translator family (`TranslatorFamily`) with these entries. -/
noncomputable abbrev translator : TranslatorFamily validityChecker where
  core := flashProveTranslator
  matrixCode := matrixCode
  extended := flashProveExtendedTranslator
  judge := judgeModelTranslator
  sameWeights := flashProveSameWeightsTranslator
  system := flashProveSystemTranslator

/-! **The verifier program of FlashProve.** This is the verifier program (`DescriptionVerifier`) with these entries. -/
abbrev descriptionVerifier : DescriptionVerifier validityChecker where
  verify := runVerifier
  caching := flashProveCachingVerifier
  verifySameWeights := runSameWeightsVerifier
  verifyJudge := runJudge
  combineBits := runFlag
  cutRequest := cutRequest
  aggregateScoreTest := aggregateScoreTest
  verifyWithSlots := runVerifierWithSlots
  cachingWithSlots := cachingVerifierWithSlots
  printedDigest := printedDigest

end Statements
