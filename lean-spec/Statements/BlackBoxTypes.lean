-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.CommittedMatrices
import Statements.FamilyFiles
import Statements.FamilyJudges
import Statements.FamilySystems
import Statements.Groups
import Statements.Unpadded
set_option autoImplicit false
namespace Statements

/-! **Class parsers.** A _class parser_ has the following entries, and the theorems are about that of FlashProve. Each entry but the test may refuse.

- The _parser_ turns source code into a parsed class definition (`KL.Dsl.Spec`).
- The _printer_ turns a parsed class definition into its _canonical source code_.
- A function loads data files into a parsed class definition, which gives a model class (`Spec`).
- A function turns a model class into its resolved class definition (`Spec.resolvedText`).
The _test of model blocks_ examines a resolved class definition (`blocksHaveSecrets`).
- A parser turns source code into the named fields of protocol parameters (`ProtocolParameters`).
- A printer gives the canonical source code of protocol parameters restricted to one of the keys that they list (`printedSpecIsTheSpec`). -/
structure ClassParser where
  parse : (sourceCode : List String) → Option KL.Dsl.Spec
  print : KL.Dsl.Spec → Option String
  loadFiles : KL.Dsl.Spec → (files : List String) → Option Spec
  resolve : Spec → Option KL.Dsl.Spec
  modelBlocksPass : KL.Dsl.Spec → Bool
  parseParameters : String → Except String (List (String × KL.Dsl.Value))
  printParametersAtKey : (parameters key : KL.Dsl.Value) → Option String

/-! **Testing tools.** _Testing tools_ have the following entries, and the theorems are about those of FlashProve ("Testing tools" of STATEMENTS.html). Each entry other than the tests may refuse.

Four tests take a parsed class definition.

- _Test 1_: does it allow this network (`KL.Eval.Network`), ignoring the bounds on its numbers?
- _Test 2_: does it allow this constraint set (`KL.Eval.ConstraintSet`) for this constraint block (`KL.Dsl.Constraints`)?
- _Test 3_: does it allow this model? It has auxiliary inputs (`ModelTest`).
- _Test 4_: does it allow the unpadded members (`IsUnpadded`) of a second class definition?
The _reference implementation_ has two functions.

- One takes a parsed class definition, a model and a list of token sequences, and returns a model behavior (`KL.Eval.Run`).
- One takes a model behavior, a constraint set and a request, and completes the request with a score and safeguard bits (`Request`).
Two further tests pass or fail.

- The _test of the fixed tables_ compares the fixed tables of the quantization schemes with exact functions ("Approximation properties of the evaluation" of STATEMENTS.html).
- The _test of public numbers_ does so for the curves and scales that a class definition in `int_transformer` writes. -/
structure TestingTools where
  allowsIgnoringBounds : {S : KL.Eval.Scheme} → KL.Dsl.Spec →
    KL.Eval.Network S → Bool
  allowsConstraints : KL.Dsl.Spec → KL.Dsl.Constraints →
    KL.Eval.ConstraintSet → Bool
  modelTest : ModelTest
  allowsMembersOf : (first second : KL.Dsl.Spec) → Bool
  evaluate : KL.Dsl.Spec → KL.Eval.LanguageModel →
    (tokenSequences : List (List ℕ)) → Option KL.Eval.Run
  completeRequest : KL.Eval.Run → KL.Eval.ConstraintSet → KL.Eval.Request →
    Option Request
  fixedTablesPass : Unit → Bool
  publicNumbersPass : KL.Dsl.Spec → Bool

/-! **Protocol suites.** A _protocol suite_ has the following entries, and the theorems are about that of FlashProve.

- A protocol family (`ProtocolFamily`), whose protocols are the _protocols for served models_.
- For each of them and each of the two secrets, a code for matrices (`MatrixCode`) and _commit-proof data_, which are meant to be what the commit proof of this secret depends on (`oneCommitKey`).
- For each of them a truth value, the _key-coverage mark_, which is meant to say that each key in the protocol parameters has a length variant (`flashProveIsComplete`).
- A sharing rule (`SharingRule`).
- Extended provers (`ExtendedProvers`).
- A second protocol family, whose protocols are the _protocols for judge models_.
- A same-weights family (`SameWeightsFamily`).
- A compatibility rule for these (`SystemFamilies.Compatibility`), and provers for the systems that it allows (`SystemProvers`).
- The _test of a judge model beside same-weights protocols_, which takes a protocol for judge models, a prover file, a number of link proofs and a list of same-weights protocols.
- The _security-bits calculator_, two maps on protocols for served models. The first computes counted errors (`CountedErrors`) for a length variant or refuses, and the second computes a number, the _query count_.
- A file loader for each of the two protocol families (`ProtocolFiles`), which gives each protocol its verifier files, and a same-weights file loader (`SameWeightsFiles`).
- A map that selects one length variant of verifier files for served models, and one that lists their data files ("The Lean verifier program on cache files" of STATEMENTS.html). -/
structure ProtocolSuite where
  served : ProtocolFamily
  matrixCode : served.Name → (ofSafeguard : Bool) → MatrixCode
  CommitData : Type
  commitData : served.Name → SecretKind → CommitData
  coversKeys : served.Name → Bool
  sharing : SharingRule served
  extended : ExtendedProvers served
  judges : ProtocolFamily
  sameWeights : SameWeightsFamily served
  compatibility : SystemFamilies.Compatibility
    { served, judges, extended, comparisons := sameWeights }
  system : SystemProvers compatibility
  judgeBesideSameWeights : judges.Name → judges.Prover → (links : ℕ) →
    List (Σ i, sameWeights.Name i) → Bool
  countErrors : served.Name → (variant : ℕ) → Option CountedErrors
  countQueries : served.Name → ℕ
  files : ProtocolFiles served
  judgeFiles : ProtocolFiles judges
  sameWeightsFiles : SameWeightsFiles sameWeights
  variantAlone : files.Files → (variant : ℕ) → files.Files
  dataFiles : files.Files → List String

/-! **The multi-protocol systems of a protocol suite.** These are the multi-protocol systems (`ProtocolSystem`) for the families and the compatibility rule of the suite. -/
abbrev ProtocolSuite.System (S : ProtocolSuite) : Type :=
  ProtocolSystem _ S.compatibility

/-! **Verifier programs.** A _verifier program_, for a protocol suite (`ProtocolSuite`), has the following entries, and the theorems are about that of FlashProve ("The explicit verifiers (Lean)" of STATEMENTS.html). Some entries also take a build number (`executableIsTheVerifier`), an option for logging, or both.

- The executable verifier takes verifier files (`ProtocolFiles`), the number of a length variant, bytes for a batch layout or none, a digest for the weights, a proof-string tuple (`ProofStrings`), and requests (`ProofRequest`), each with a client string and an opening (`HolographicProtocol.readOpening`). It returns a list of decisions.
- A caching verifier (`CachingProgram`).
- The executable verifier of same-weights proofs, which returns a number (`sameWeightsExecutableIsTheVerifier`).
- The _entry point for judge bits_, which verifies the safeguard bits of a judge model or refuses (`executableJudgeCallsAreRight`).
- The _entry point for the flag bit_, which combines all safeguard bits into one or returns nothing.
- A function that cuts a request segment (`requestPieces`) out of a prompt and an output, or returns nothing.
- The aggregate score test, which passes or fails a record group (`KL.Final.Record`) and checks no proof. FlashProve's is a copy of code of the Lean verifier program.
- The executable verifier and the caching verifier that also check requests by slot (`SlotRequest`). The first returns two lists of decisions.
- A map from a hash and a client's batch (`ClientBatch`) to the digest that the program prints. -/
structure VerifierProgram (S : ProtocolSuite) where
  verify : S.files.Files → (build : ℕ) → (logging : Bool) →
    (variant : ℕ) → (batchLayout : Option Bytes) → Commitment →
    ProofStrings → List (ProofRequest × Bytes × Bytes) → List Bool
  caching : (build : ℕ) → CachingProgram S.files.Files
  verifySameWeights : S.files.Files →
    S.sameWeightsFiles.Files → (logging : Bool) → (M C : Commitment) →
    ProofStrings → ProofRequest → (opening : Bytes) → ℕ
  verifyJudge : KL.Dsl.Spec → S.judgeFiles.Files → (build : ℕ) →
    (logging : Bool) → (name : String) → Commitment → ProofStrings →
    (batches : List (Bytes × List (ℕ × ℕ × Bytes × Bytes))) →
    (records : List (ℕ × KL.Eval.Request)) → Option (List (Option Bool))
  combineBits : KL.Dsl.Spec → (bits : ℕ) → (bit : Bool) → Option Bool
  cutRequest : (first length k : ℕ) → (prompt reply : List ℕ) →
    Option (List ℕ × List ℕ × ℕ × ℕ)
  aggregateScoreTest : KL.Final.Record → Bool
  verifyWithSlots : S.files.Files → (build : ℕ) →
    (logging : Bool) → (variant : ℕ) → (batchLayout : Option Bytes) →
    Commitment → ProofStrings → List (ProofRequest × Bytes × Bytes) →
    List SlotRequest → List Bool × List Bool
  cachingWithSlots : (build : ℕ) → List SlotRequest →
    CachingProgram S.files.Files
  printedDigest : (hash : Bytes) → ClientBatch → Bytes

end Statements
