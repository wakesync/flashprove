-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.BlackBoxTypes
import Statements.Code.BlockTest
import Statements.Code.FamilyOfChecker
import Statements.Code.FlashProveDeploymentInterpreter
import Statements.Code.FlashProveErrorCount
import Statements.Code.FlashProveGroupRule
import Statements.Code.FlashProveJudgeBesideTies
import Statements.Code.FlashProveMatrixCodes
import Statements.Code.FlashProveParts
import Statements.Code.FlashProvePieces
import Statements.Code.FlashProveSpecTools
import Statements.Code.PublicTest
import Statements.Code.TableTest
import Statements.Code.VerifierCall
import Statements.Code.VerifierCallWithSlots
set_option autoImplicit false
namespace Statements

/-! **The class parser of FlashProve.** This is the class parser (`ClassParser`) with these entries. -/
abbrev classParser : ClassParser where
  parse := parseTexts
  print := printText
  loadFiles := attachFiles
  resolve := resolveText
  modelBlocksPass := testModelBlocks
  parseParameters := KL.Dsl.readProtocol
  printParametersAtKey parameters key :=
    (KL.Dsl.protocolText (KL.Dsl.atKey parameters key).fields).toOption

/-! **The testing tools of FlashProve.** These are the testing tools (`TestingTools`) with these entries. -/
abbrev testingTools : TestingTools where
  allowsIgnoringBounds := testInstance
  allowsConstraints := testBlock
  modelTest := testModel
  allowsMembersOf := testText
  evaluate := referenceRun
  completeRequest := referenceAnswer
  fixedTablesPass := testFixedTables
  publicNumbersPass := testPublicNumbers

/-! **The protocol suite of FlashProve.** This is the protocol suite (`ProtocolSuite`) with these entries. -/
noncomputable abbrev flashProve : ProtocolSuite where
  served := flashProveTranslator.family
  matrixCode pp := matrixCode pp.description
  CommitData := flashProveChecker.CommitPart
  commitData pp := flashProveChecker.commitPart pp.description
  coversKeys pp :=
    flashProveChecker.coversKeys pp.spec pp.parameters pp.description
  sharing := flashProveTranslator.sharing
  extended :=
    flashProveExtendedTranslator.extended flashProveExtendedProverCheck
  judges := judgeModelTranslator.family
  sameWeights := flashProveSameWeightsTranslator.family flashProveTranslator
  compatibility :=
    flashProveCompatibilityCheck.rule flashProveExtendedTranslator
  system :=
    flashProveSystemTranslator.systemProvers flashProveExtendedTranslator
  judgeBesideSameWeights pp data links l := checkJudgeBesideSameWeights
    pp.description data links (l.map (·.2.val.1))
  countErrors pp := countErrors pp.description
  countQueries pp := countQueries pp.description
  files := flashProveTranslator.files
  judgeFiles := judgeModelTranslator.files
  sameWeightsFiles :=
    flashProveSameWeightsTranslator.files flashProveTranslator
  variantAlone := variantAlone
  dataFiles := descriptionFiles

/-! **The verifier program of FlashProve.** This is the verifier program (`VerifierProgram`) with these entries. -/
abbrev verifierProgram : VerifierProgram flashProve where
  verify := runVerifier
  caching build := (flashProveCachingVerifier build).onFiles
  verifySameWeights := runSameWeightsVerifier
  verifyJudge := runJudge
  combineBits := runFlag
  cutRequest := cutRequest
  aggregateScoreTest := aggregateScoreTest
  verifyWithSlots := runVerifierWithSlots
  cachingWithSlots build bySlot :=
    (cachingVerifierWithSlots build bySlot).onFiles
  printedDigest := printedDigest

end Statements
