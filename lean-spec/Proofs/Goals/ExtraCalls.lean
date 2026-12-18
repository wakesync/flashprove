-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveInterpreter
import Statements.Code.FlashProveParts
import Statements.Code.FlashProveStoringVerifier
import Statements.Code.VerifierCall
import Statements.DecodingRules
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.cachedCallsAreTheVerifier : Prop :=
  ∀
    (pp : SeparatedParameters flashProveChecker flashProveTranslator)
    (i : Fin pp.shapes.variants) (build : ℕ)
    (o : CallOptions) (B : ClientBatch),
    (flashProveCachingVerifier build).Gives pp i o B (B.answer pp i)

def Goal.printedSpecIsTheSpec [KL.Final.Intake] : Prop :=
  ∀
    (pp : SeparatedParameters flashProveChecker flashProveTranslator)
    (i : Fin pp.shapes.variants),
    let parameters := pp.parameters.value
    ∃ own ∈ printText pp.spec.toSpec,
    ∃ key ∈ (parameters.field "keys").items,
    ∃ rest ∈ (KL.Dsl.protocolText
        (KL.Dsl.atKey parameters key).fields).toOption,
      let digest := fingerprint ("spec 3\n" ++ own ++ rest).toUTF8.toList
      pp.published.separators.specDigest i = digest ∧
      ∀ o : CallOptions, o.Fit pp i → ∀ printed ∈ o.printedSpec,
        fingerprint printed.toUTF8.toList = digest

def Goal.cachingImpliesValidity : Prop :=
  ∀
    (files : KL.Dsl.Files) (text : String) (build : ℕ),
    let S := flashProveCachingVerifier build
    let Parameters := SeparatedParameters flashProveChecker flashProveTranslator
    let spec := (parseTexts files.texts).bind
      (attachFiles · files.data)
    let Read (pp : Parameters) := pp.spec ∈ spec ∧
      ∃ fields, KL.Dsl.readProtocol text = .ok fields ∧
        pp.parameters.value = .node "protocol" fields
    let Writes d i first cached := first ∈ S.cacheDescription d i files text ∧
      cached ∈ S.cacheKeys d i first
    (spec.isSome → ∀ d i first cached, first.length < 2 ^ 64 →
      Writes d i first cached → ∃ pp, Read pp ∧
        pp.shapes.variants = 1 ∧ Writes pp.description 0 first cached ∧
        ∀ logging, runVerifier pp.description build logging 0 =
          runVerifier d build logging i) ∧
    ∀ pp, Read pp → descriptionFiles pp.description = files.data →
      ∀ i, ∃ first cached, Writes pp.description i first cached

def Goal.variantPassesAlone : Prop :=
  ∀
    (pp : SeparatedParameters flashProveChecker flashProveTranslator)
    (i : Fin pp.shapes.variants),
    let (d, alone) := (pp.description, variantAlone pp.description i)
    (∃ pp' : SeparatedParameters flashProveChecker flashProveTranslator,
      pp'.description = alone ∧
      (pp'.spec, pp'.parameters) = (pp.spec, pp.parameters) ∧
      pp'.shapes.variants = 1 ∧
      pp'.shapes.shape 0 = pp.shapes.shape i) ∧
    ∀ build logging, let S := flashProveCachingVerifier build
      runVerifier alone build logging 0 = runVerifier d build logging i ∧
      S.cacheDescription alone 0 = S.cacheDescription d i ∧
      S.cacheKeys alone 0 = S.cacheKeys d i

def Goal.exitCodeTellsPass : Prop :=
  ∀ (build : ℕ) (B : ClientBatch)
    (answers : List Bool),
    let S : CachingVerifier flashProveChecker :=
      flashProveCachingVerifier build
    let code := S.exitCode B answers
    code ∈ [0, 1, 2] ∧
    (code ≠ 1 ↔ B.records ≠ [] ∧ answers = B.records.map fun _ => true) ∧
    (code = 0 → ∀ r ∈ B.records,
      ∀ x ∈ (B.request r).map fun (x, _) => x,
      (∃ y, x.Carries y ∧ PassesThreshold y) ∧ r.cut = false ∧
      if r.ending = "finished" then 7 ∣ x.score ∨ 21 ≤ x.score
      else r.ending ∉ ["", "closed"] ∧
        ∃ limit ∈ r.limit, limit ≤ x.output.length) ∧
    (code ≠ 1 → (∀ r ∈ B.records, r.ending = "finished" ∧ r.cut = false ∧
      ∃ x ∈ (B.request r).map fun (x, _) => x,
        x.output ≠ [] ∧ 7 ∣ x.score) →
      code = 0) ∧
    ∀ codes, (S.combinedCode codes = 1 ↔ codes = [] ∨ 1 ∈ codes) ∧
      (S.combinedCode codes = 0 ↔ codes ≠ [] ∧ ∀ c ∈ codes, c = 0)

end Statements
