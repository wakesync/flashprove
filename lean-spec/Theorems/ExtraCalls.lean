-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.DecodingRules
import Proofs.Extra.Calls
import Proofs.Extra.CallsCheck
import Proofs.Extra.CallsExit
import Proofs.Extra.SpecDigest
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Without a collision, the caching verifier reproduces the verifier decisions or rejects.** Take separated parameters, one of their length variants, verifier options (`CallOptions`) and a client's batch (`ClientBatch`). At each build number, FlashProve's caching verifier (`flashProveCachingVerifier`) reproduces (`CachingVerifier.Gives`) the verifier decisions on the client records (`ClientBatch.answer`). -/
theorem cachedCallsAreTheVerifier
    (pp : SeparatedParameters validityChecker.core translator.core)
    (i : Fin pp.shapes.variants) (build : ℕ)
    (o : CallOptions) (B : ClientBatch) :
    (descriptionVerifier.caching build).Gives pp i o B (B.answer pp i) := by
  with_reducible_and_instances exact @Proved.cachedCallsAreTheVerifier pp i build o B

/-! **The printed class definition of matching verifier options has the fingerprint of the class definition at a key.** Take separated parameters and one of their length variants. For one of the keys that the protocol parameters list, form the concatenation of the following strings:

- the line `spec 3`;
- the canonical source code of the parsed class definition ("Class parser" of STATEMENTS.html);
- the canonical source code of the protocol parameters restricted to this key (`ClassParser`), that is, without other keys, the name of the key, the word `roots` and the value of the field `linked`.
The published class label of the length variant (`DomainSeparators`) is the fingerprint (`fingerprint`) of this string. So is the fingerprint of the printed class definition of verifier options that match the length variant (`CallOptions.Fit`): the printed class definition is this string, or the two collide. -/
theorem printedSpecIsTheSpec
    (pp : SeparatedParameters validityChecker.core translator.core)
    (i : Fin pp.shapes.variants) :
    let parameters := pp.parameters.value
    ∃ own ∈ classParser.print pp.spec.toSpec,
    ∃ key ∈ (parameters.field "keys").items,
    ∃ rest ∈ classParser.printParametersAtKey parameters key,
      let digest := fingerprint ("spec 3\n" ++ own ++ rest).toUTF8.toList
      pp.published.separators.specDigest i = digest ∧
      ∀ o : CallOptions, o.Fit pp i → ∀ printed ∈ o.printedSpec,
        fingerprint printed.toUTF8.toList = digest := by
  with_reducible_and_instances exact @Proved.printedSpecIsTheSpec _ pp i

/-! **For a model class that is parsed from its files, a key cache implies a valid verifier description with the same decisions, and valid verifier descriptions have key caches.** Take the class definition and data files of a model class, source code for protocol parameters, and the caching verifier at a build number (`flashProveCachingVerifier`). Separated parameters (`SeparatedParameters`) are _parsed from these inputs_ if both of the following hold.

- Their model class results from parsing the class definition and loading its data files ("Class parser" of STATEMENTS.html).
- Their protocol parameters result from parsing the source code for protocol parameters.
Let parsing and loading give a model class. For a length variant of any verifier description, let the entry points write a description cache below $2^{64}$ bytes and then a key cache. Then some parameters with one length variant are parsed from the inputs. The same caches are written for them, and the executable verifier (`runVerifier`) gives the same decisions.
Let parameters be parsed from the inputs, and let the files in their verifier description ("Protocol validity checker" of STATEMENTS.html) be the given data files (`KL.Dsl.Files`). Then both caches are written at every number in the place of the length variant. -/
theorem cachingImpliesValidity
    (files : KL.Dsl.Files) (text : String) (build : ℕ) :
    let S := descriptionVerifier.caching build
    let Parameters := SeparatedParameters validityChecker.core translator.core
    let spec := (classParser.parse files.texts).bind
      (classParser.loadFiles · files.data)
    let Read (pp : Parameters) := pp.spec ∈ spec ∧
      ∃ fields, classParser.parseParameters text = .ok fields ∧
        pp.parameters.value = .node "protocol" fields
    let Writes d i first cached := first ∈ S.cacheDescription d i files text ∧
      cached ∈ S.cacheKeys d i first
    (spec.isSome → ∀ d i first cached, first.length < 2 ^ 64 →
      Writes d i first cached → ∃ pp, Read pp ∧
        pp.shapes.variants = 1 ∧ Writes pp.description 0 first cached ∧
        ∀ logging, descriptionVerifier.verify pp.description build logging 0 =
          descriptionVerifier.verify d build logging i) ∧
    ∀ pp, Read pp → validityChecker.dataFiles pp.description = files.data →
      ∀ i, ∃ first cached, Writes pp.description i first cached := by
  with_reducible_and_instances exact @Proved.cachingImpliesValidity files text build

/-! **Each length variant passes the validity check alone.** Take separated parameters and one of their length variants, as a verifier description of its own (`variantAlone`). This is the verifier description of separated parameters with the same model class and protocol parameters, whose only length variant has the batch shape of the given one.
Take a build number. On both length variants, the executable verifier (`runVerifier`) gives the same decisions, with or without logging, and the caching verifier (`flashProveCachingVerifier`) writes the same description caches and key caches. -/
theorem variantPassesAlone
    (pp : SeparatedParameters validityChecker.core translator.core)
    (i : Fin pp.shapes.variants) :
    let (d, alone) :=
      (pp.description, validityChecker.variantAlone pp.description i)
    (∃ pp' : SeparatedParameters validityChecker.core translator.core,
      pp'.description = alone ∧
      (pp'.spec, pp'.parameters) = (pp.spec, pp.parameters) ∧
      pp'.shapes.variants = 1 ∧
      pp'.shapes.shape 0 = pp.shapes.shape i) ∧
    ∀ build logging, let S := descriptionVerifier.caching build
      descriptionVerifier.verify alone build logging 0 =
        descriptionVerifier.verify d build logging i ∧
      S.cacheDescription alone 0 = S.cacheDescription d i ∧
      S.cacheKeys alone 0 = S.cacheKeys d i := by
  with_reducible_and_instances exact @Proved.variantPassesAlone pp i

/-! **The exit code reports acceptance, and code 0 implies the score threshold.** Take FlashProve's caching verifier at a build number (`flashProveCachingVerifier`, `CachingVerifier`), a client's batch (`ClientBatch`) and any list of decisions. Let $e$ be their exit code.

We have $e \in \{0, 1, 2\}$, and $e \ne 1$ if and only if the batch has a client record and the list consists of one positive decision for each client record.
Let $e = 0$, and take a client record (`KL.Entry.Own`) that has a request to prove (`ClientBatch.request`), with score number $c$ (`KL.Eval.Score.number`).

- The request to prove has an underlying request (`ProofRequest.Carries`) that passes the client's score threshold (`PassesThreshold`).
- The client record isn't marked as cut short.
- If its termination note is `finished`, then $7 \mid c$ or $c \ge 21$.
- If its termination note isn't `finished`, then it is neither empty nor `closed`, the client record has a bound on the length of the output, and the length of the output is at least this bound.
Let $e \ne 1$. Let each client record have the termination note `finished`, not be marked as cut short, and have a request to prove with a nonempty output and a score number divisible by $7$. Then $e = 0$.
The combined exit code of a list of exit codes is $1$ if and only if the list is empty or contains $1$. It is $0$ if and only if the list is nonempty and all its entries are $0$. -/
theorem exitCodeTellsPass (build : ℕ) (B : ClientBatch)
    (answers : List Bool) :
    let S : CachingVerifier validityChecker.core :=
      descriptionVerifier.caching build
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
      (S.combinedCode codes = 0 ↔ codes ≠ [] ∧ ∀ c ∈ codes, c = 0) := by
  with_reducible_and_instances exact @Proved.exitCodeTellsPass build B answers

end Statements
