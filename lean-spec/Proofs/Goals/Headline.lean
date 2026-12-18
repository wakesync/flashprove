-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.Derive
import Statements.Code.FlashProveInterpreter
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.flashProveBindsAndIsSound : Prop :=
    let T : Translator flashProveChecker := flashProveTranslator
    let ε := adaptiveSoundnessError
    ∃ E E' : TensorExtractor, let X := E.reading E' T
      (PreprocessingArgument.Binding X ε ∧ PreprocessingArgument.Sound X ε) ∧
      BindsAndIsSound T E E'

def Goal.flashProveIsComplete [KL.Final.Intake] : Prop :=
  ∀ (pp : ProverParameters flashProveChecker),
    let T := flashProveTranslator
    let A := flashProveArgument T pp.toPublicParameters
    let s := pp.spec.served
    (A.index.toRandomized.QueryBound (2 ^ 54) ∧
      (∀ hash, (A.index.evaluate hash).isSome) ∧ pp.parameters.lengths ≠ [] ∧ (
      flashProveChecker.coversKeys pp.spec pp.parameters pp.description →
      ∀ n ∈ pp.parameters.lengths, ∃ key, ∀ M values r,
        specRelation.Holds s M values r →
        r.text.length + values.set.addedTokens < n →
          A.Serves key r)) ∧
    (pp.providers T .univ).Nonempty ∧
    ∀ secrets, ∀ provider ∈ pp.providers T secrets,
      provider.QueryBound (2 ^ 55) ∧ provider.Complete

def Goal.secretsAreMembers [KL.Final.Intake] : Prop :=
  ∀ (pp : ProverParameters flashProveChecker),
    let R := specRelation
    let s := pp.spec.served
    ∀ P ∈ pp.providers flashProveTranslator .univ,
      ((∀ w, R.IsModel s (P.model w)) ∧
        ∀ g, R.AreConstraints s (P.constraints g)) ∧
      (let written : KL.Eval.LanguageModel → KL.Dsl.Model := fun
        | .transformer N | .hybrid N | .general N | .bf16 N => N.written
      ∀ M, R.IsModel s M → ∃ w,
        ((written M).scheme ≠ .bf16 → written (P.model w) = written M) ∧
        ∀ values, R.AreConstraints s values → ∃ g, P.Holds w g ∧
          s.Equivalent M values (P.model w) (P.constraints g)) ∧
      (∃ w g, P.Holds w g) ∧ ∀ w g, P.Holds w g →
        let A := flashProveArgument flashProveTranslator
            pp.toPublicParameters
        let IsValid := R.IsValid s (P.model w) (P.constraints g)
        (∃ key r, A.Serves key r ∧ IsValid r) ∧
        ∀ r, IsValid r → r.score.sum_level = some 0 → ∃ r' reply,
          IsValid r' ∧ r'.score = r.score ∧
          (∃ key bits, A.Serves key { r' with reply, bits }) ∧
          ∀ bits, ¬ IsValid { r' with reply, bits }

def Goal.readersReadParts [KL.Final.Intake] : Prop :=
  ∀ (pp pp' : PublicParameters flashProveChecker),
    let T := flashProveTranslator
    let (s, s') := (pp.spec, pp'.spec)
    (s.part .model = s'.part .model → ∀ w w',
      let W := (T.translate pp.description).weights w
      W = (T.translate pp'.description).weights w' →
      let M := T.read.model s.resolvedText W
      let M' := T.read.model s'.resolvedText W
      let Varies (M M' : KL.Eval.LanguageModel) :=
        ∃ N context softmax, M = .bf16 N ∧
        M' = .bf16 (KL.Eval.Bf16.variant N context softmax)
      M = M' ∨ s.proves ≠ s'.proves ∧ (Varies M M' ∨ Varies M' M)) ∧
    (s.part .constraints = s'.part .constraints →
      T.read.constraints s.resolvedText =
        T.read.constraints s'.resolvedText)

def Goal.separatorsArePublished : Prop :=
  ∀
    (pp : PublicParameters flashProveChecker),
    let T := flashProveTranslator
    let made := T.separators pp.description
    made.toRandomized.QueryBound (2 ^ 12) ∧
    (∀ hash, (SeparatedParameters.separatorsPass (T := T)
      ⟨pp, made.evaluate hash⟩).evaluate hash = true) ∧
    let I := T.translate pp.description
    I.iop.under (made.evaluate blake2bHash) =
      I.iop.under (flashProveChecker.publishedSeparators pp.description)

def Goal.flashProveHides [KL.Final.Intake] : Prop :=
    let K := flashProveChecker
    let T := flashProveTranslator
    let A (pp : ProverParameters K) :=
      flashProveArgument T pp.toPublicParameters
    let Hides {X : Type} (pp : X → ProverParameters K) (N : X → ℕ) :=
      ∃ simulator : ∀ x, StatefulSimulator (A (pp x)).Keys
          (A (pp x)).Published ((A (pp x)).KeyName × Request)
          (A (pp x)).Proof,
        ∀ (ι : Type) (x : ι → X) (provider : ∀ i, (A (pp (x i))).Provider),
        (∀ i, ∃ secrets, provider i ∈ (pp (x i)).providers T secrets) →
        StatefulProver.ZeroKnowledge (fun i => (A (pp (x i))).index)
          (provider · |>.stateful) (simulator <| x ·) (N <| x ·)
          fun n k => zeroKnowledgeErrorAt n k + k * n / 2 ^ 230
    let N (pp : ProverParameters K) := min pp.bound.batches (2 ^ 15)
    ((∀ pp, 2 ^ 13 ≤ N pp) ∧ Hides id N) ∧
    ∀ G : Generator K,
      Hides (X := G.Accepted) (·.derived) (·.parameters.proofs)

def Goal.oneCommitKey : Prop :=
  ∀ (G : Generator flashProveChecker) (s s' : Spec)
    (par par' : ProtocolParameters)
    (same : par.commitment = par'.commitment) (hash : Hash),
    ∀ pp ∈ G.derive s par, ∀ pp' ∈ G.derive s' par',
    let A := flashProveArgument flashProveTranslator
        pp.toPublicParameters
    let A' := flashProveArgument flashProveTranslator
        pp'.toPublicParameters
    ∀ (model constraints : CommitKey) further,
      ((model, constraints), further) ∈ A.index.evaluate hash →
    ∀ (model' constraints' : CommitKey) further',
      ((model', constraints'), further') ∈ A'.index.evaluate hash →
      (s.part .model = s'.part .model →
        model = model' ∧
        ∀ (k : CommitKey) (C : Commitment × Bytes) (π : Bytes),
          (A.model.verify k C π).evaluate hash =
            (A'.model.verify k C π).evaluate hash) ∧
      (s.part .constraints = s'.part .constraints →
        constraints = constraints' ∧
        ∀ (k : CommitKey) (C : Commitment × Bytes) (π : Bytes),
          (A.constraints.verify k C π).evaluate hash =
            (A'.constraints.verify k C π).evaluate hash)

end Statements
