-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.ArgumentCalls
import Statements.Code.Deployments
import Statements.Code.Fixed
import Statements.Code.LabelsApart
import Statements.Code.LateStarts
import Statements.Code.PartialCounting
import Statements.Code.Represented
import Statements.Code.Slots
import Statements.Code.StoredCalls
import Statements.FamilyFiles
import Statements.FamilyJudges
import Statements.FamilySystems
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {K : ValidityChecker} {T : Translator K}

/-! **The protocol family of a validity checker and a translator.** Its protocol names are the public parameters (`PublicParameters`), its prover files are the prover descriptions, and the protocol of a name is read off the verifier description (`Translator`). The proof bound of a prover description is the result of the prover-description check. -/
abbrev Translator.family (T : Translator K) : ProtocolFamily where
  Name := PublicParameters K
  Prover := K.ProverDescription
  protocol pp :=
    { toKeyed := T.translate pp.description
      spec := pp.spec
      parameters := pp.parameters
      read := T.read
      shapes := T.shapes pp.description
      makeSeparators := T.separators pp.description
      checkSeparators := T.checkSeparators pp.description
      publishedSeparators := K.publishedSeparators pp.description
      proofBound := K.checkProverDescription pp.description }

/-! **Its protocol files.** Verifier files are verifier descriptions, and they load if the verifier-description check passes. -/
abbrev Translator.files (T : Translator K) : ProtocolFiles T.family where
  Files := K.VerifierDescription
  load s par d :=
    if passes : K.checkVerifierDescription s par d
    then some ⟨s, par, d, passes⟩ else none
  files pp := pp.description
  load_iff s par d pp := by
    obtain ⟨s', par', d', passes⟩ := pp
    constructor
    · intro e
      split at e <;> cases e
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact dif_pos passes
  same_files := by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl
    rfl

/-! **Its sharing rule.** This is the shared-commitment check with the joint provers of the translator. -/
abbrev Translator.sharing (T : Translator K) : SharingRule T.family where
  mayShare l := K.checkShared (l.map fun x => (x.1.description, x.2))
  jointProvers name prover :=
    T.jointProvers fun i => ((name i).description, prover i)

/-! **Its extended provers.** These are an extended prover check and an extended translator. -/
abbrev ExtendedTranslator.extended (X : ExtendedTranslator T)
    (check : ExtendedProverCheck K) : ExtendedProvers T.family where
  proofBound pp := check pp.description
  provers pp := X.provers pp.description

/-! **Its same-weights family.** The names over public parameters are the same-weights descriptions that pass their check, with the tensor selection that it returns. -/
abbrev SameWeightsTranslator.family {L : SameWeightsChecker K}
    (U : SameWeightsTranslator L) (T : Translator K) :
    SameWeightsFamily T.family where
  Name pp := {x : L.Description × Compared //
    L.check pp.description x.1 = some x.2}
  Prover := L.ProverDescription
  protocol {pp} x :=
    { toKeyed := U.translate pp.description x.val.1
      compared := x.val.2
      checkSeparators y := U.checkSeparators pp.description y x.val.1
      publishedSeparators := L.publishedSeparators x.val.1
      proofs y := L.checkProver pp.description y.1 x.val.1 y.2 }

/-! **Its same-weights files.** These are the same-weights descriptions, and they load if their check passes. -/
abbrev SameWeightsTranslator.files {L : SameWeightsChecker K}
    (U : SameWeightsTranslator L) (T : Translator K) :
    SameWeightsFiles (U.family T) where
  Files := L.Description
  load pp d := (L.check pp.description d).attach.map
    fun c => ⟨(d, c.val), c.property⟩
  files x := x.val.1
  load_iff pp d x := by
    obtain ⟨⟨d', c⟩, passes⟩ := x
    constructor
    · intro e
      obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e
      cases e; rfl
    · rintro rfl
      exact Option.map_eq_some_iff.2 ⟨⟨c, passes⟩, by simp [passes], rfl⟩

/-! **Separated protocols as parameters.** A separated protocol of such a family has the same data as separated parameters (`SeparatedParameters`). -/
abbrev ProtocolFamily.Separated.parameters (pp : T.family.Separated) :
    SeparatedParameters K T :=
  ⟨pp.name, pp.separators⟩

/-! **The same for batch provers.** See `BatchProverParameters`. -/
abbrev ProtocolFamily.ForBatches.parameters (pp : T.family.ForBatches) :
    BatchProverParameters K T :=
  { pp.toSeparated.parameters with
    proverDescription := pp.prover, bound := pp.bound
    proverPasses := pp.hasBound
    chosen := pp.chosen, covered := pp.covered }

/-! **The same with extended provers.** See `ExtendedParameters`. -/
abbrev ExtendedProvers.ForBatches.parameters {X : ExtendedTranslator T} {check}
    (pp : (X.extended check).ForBatches) : ExtendedParameters T check :=
  { pp.toSeparated.parameters with
    proverDescription := pp.prover, isRestricted := pp.isRestricted
    bound := pp.bound, proverPasses := pp.hasBound
    chosen := pp.chosen, covered := pp.covered }

/-! **The families of checkers and translators.** These are the families above. -/
abbrev SystemTools.families (X : SystemTools)
    (E : ExtendedTranslator X.models) : SystemFamilies where
  served := X.models.family
  judges := X.judges.family
  extended := E.extended X.extended
  comparisons := X.comparisons.family X.models

/-! **The compatibility rule of a compatibility check.** It runs the check on the descriptions. -/
abbrev CompatibilityCheck.rule {X : SystemTools} (check : CompatibilityCheck X)
    (E : ExtendedTranslator X.models) : (X.families E).Compatibility :=
  fun w served judges comparisons => check w
    (fun i => ((served i).1.description, (served i).2))
    (fun j => ((judges j).1.description, (judges j).2))
    fun e => ((comparisons e).1.2.val.1, (comparisons e).2)

/-! **Systems of protocols as systems of descriptions.** See `MultiProtocolSystem`. -/
abbrev ProtocolSystem.parameters {X : SystemTools} {check : CompatibilityCheck X}
    {E : ExtendedTranslator X.models}
    (z : ProtocolSystem (X.families E) (check.rule E)) :
    MultiProtocolSystem X check :=
  { z with
    batchProver i := (z.batchProver i).parameters
    judge j := (z.judge j).parameters
    comparison e := ((z.comparison e).val.1, z.comparisonProver e)
    comparisonPasses e :=
      ⟨Option.isSome_iff_exists.2 ⟨_, (z.comparison e).property⟩,
        z.hasProofs e⟩ }

/-! **The provers of a system translator.** They are those for the system of descriptions. -/
abbrev SystemTranslator.systemProvers {X : SystemTools}
    {check : CompatibilityCheck X} (Y : SystemTranslator check)
    (E : ExtendedTranslator X.models) : SystemProvers (check.rule E) where
  provers z := by
    set_option smartUnfolding false in exact Y.provers z.parameters

/-! **A caching verifier on files.** It has the same entries. -/
abbrev CachingVerifier.onFiles (S : CachingVerifier K) :
    CachingProgram K.VerifierDescription :=
  { S with }

end Statements
