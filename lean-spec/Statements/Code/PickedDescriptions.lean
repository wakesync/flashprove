-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Executable
import Statements.Code.Framings
import Statements.Code.Identifiers
import Statements.PickedDescriptions
import KL.FinalOnceAny
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The check of hashes.** Take a length variant, the named byte strings from which it is read, domain separators (`DomainSeparators`) and up to three strings, the _sources_, for the model, for the safeguard and for both. Put the separators for length variant $0$ in their places in the length variant. The _check of hashes_ is then a validity check of the implementation (`KL.Bridge.Tie.onceTie`). Informally, it computes the digests of the length variant's contents, of the data of its indices and of the sources by hash queries, and checks that the separators contain them: the digest of the first source stands in the weights' commit-key label, that of the second in the safeguard's commit-key label, and that of the third is the third string of the length variant, which the batch label covers. -/
def checkHashes (F : KL.Final.Files) (texts : KL.Main.Sources)
    (x : DomainSeparators) (model safeguard whole : Option String) :
    DeterministicAlgorithm Bool :=
  let rec run : VerifiableInference.DeterministicOracleAlgorithm Bool →
      DeterministicAlgorithm Bool
    | .done result => .done result
    | .query input next => .query input fun x => run (next x)
  let T := F.schedules
  let framed (H : KL.Klv.Half) (label bound : Bytes) new :=
    { H with frame := label, bound, indexFrame := Option.getD new H.indexFrame }
  run (KL.Bridge.Tie.onceTie texts
    { T with
      model := framed T.model x.label x.proofLabel
        (x.commitIndexLabels.map (·.1))
      guard := framed T.guard x.label' x.proofLabel'
        (x.commitIndexLabels.map (·.2))
      describe := x.batchLabel 0, states := x.specDigest 0
      indexFrame := x.indexLabel 0 }
    F.layout safeguard whole model)

end Statements
