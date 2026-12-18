-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
/- Written by a script: the types of the theorems of Theorems/Surface/Claims.lean. -/
import Statements.Surface.Code.Boxes
import Statements.SpecSources
import Statements.DecodingRules
import Statements.SampleSpecs

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

def New.publishedSecretsAreMembers : Prop :=
  ∀ (files : AuxiliaryFiles) (name : ProtocolName),
    let P := publishedProtocols files name
    let R := classRelation P.spec
    ((∀ w, R.IsModel (P.model w)) ∧ ∀ g, R.AreConstraints (P.constraints g)) ∧
    (∀ M, R.IsModel M → ∃ w, P.Represents w M) ∧
    Nonempty P.iop.Secrets ∧ ∀ w g, ¬ name.IsRestricted →
      let IsValid := R.IsValid (P.model w) (P.constraints g)
      (∃ key r, P.argument.Supports key [some r] ∧ IsValid r) ∧
      ∀ r, IsValid r → r.score.sum_level = some 0 → ∃ r' reply,
        IsValid r' ∧ r'.score = r.score ∧
        (∃ key bits,
          P.argument.Supports key [some { r' with reply, bits }]) ∧
        ∀ bits, ¬ IsValid { r' with reply, bits }

def New.publishedRequestsFollowClaims : Prop :=
  ∀ (files : AuxiliaryFiles) (name : ProtocolName),
    let P := publishedProtocols files name
    let s := P.spec
    ∃ D shapes, (IsStandard D ∧ some 0 ∈ D.sum_levels ∧
        some 0 ∈ D.outlier_levels ∧ 256 ≤ D.max_temperature) ∧
      P.FormsBatches shapes ∧
      (∀ D' : KL.Eval.Scored, D' = D ↔
        ∃ B ∈ s.blocks, ∃ label, (label, D'.written) ∈ B.items) ∧
      (∀ p (r : ProofRequest), P.iop.Allows p (r.score :: r.prompt) ↔
        ∃ x : KL.Eval.Request, x.score.number = some r.score ∧
          x.temperature = r.prompt.getD 8 0 ∧ D.Permits x) ∧
      (∀ w g, let (M, B) := (P.model w, P.constraints g)
        let R := KL.Eval.eval s M
        (∀ y, P.IsValid (w, g) (encode s y) ↔
          (classRelation s).IsValid M B y) ∧
        ∀ r, P.IsValid (w, g) r ↔ r.MeetsScore s M ∧ ∃ x, r.Carries x ∧
          x.WellFormed R s.start B.addedTokens ∧
          r.bits = (encode s { x with bits := B.revealed R x }).bits) ∧
      (let declared := name.claim.lengthsAndBatchSizes
      let Has i n k :=
        k * (shapes.shape i).track ≤ (shapes.shape i).usableSlots ∧
        ∀ g, n - (P.constraints g).addedTokens ∈
          [shapes.longest i, shapes.longest i + 1]
      (∀ i < shapes.variants, ∃ n k, (n, k) ∈ declared ∧ Has i n k) ∧
        ∀ n k, (n, k) ∈ declared → ∃ i < shapes.variants, Has i n k) ∧
      ∀ i < shapes.variants, ∀ secrets (score : KL.Eval.Score),
        score.sum_level ∈ D.sum_levels →
        score.outlier_level ∈ D.outlier_levels →
        let Fits (r : ProofRequest) := r.WellFormed s (shapes.longest i) ∧
          ∃ x, r.Carries x ∧ x.score = score ∧ D.Permits x
        (∃ r, Fits r ∧ P.IsValid secrets r) ∧ (score.sum_level = some 0 →
          ∃ r, Fits r ∧ ∀ bits, ¬ P.IsValid secrets { r with bits })

def New.publishedClassesAreOfFiles : Prop :=
  ∀ (name : ClassName),
    (∀ files (protocol : ProtocolName), protocol.claim.className = name →
      (publishedProtocols files protocol).modelClass = publishedClasses name) ∧
    let ⟨s, contents⟩ := publishedClasses name
    (∃ code ∈ classPrinter s, (∀ s', code ∈ classPrinter s' → s' = s) ∧
      fileDigest ("spec 3 whole\n" ++ code) = name.digest) ∧
    (let named file x := (fileDigest file, x) :: entries (fileDigest file) x
    ∃ files values, List.Forall₂ FileHolds files values ∧
      contents = (List.zipWith named files values).flatten) ∧
    (∀ m ∈ s.families, ∀ key x, (key, x) ∈ m.fields ++ m.variants.flatten →
      ∀ file path, (file, path) ∈ namesAt "" x →
        ('/' ∉ file.toList ∧
          contents.lookup file matches some (.list _) | some (.node ..)) ∨
        ∃ d, m.field "constants" = .atom (.file d) ∧
          file = d ++ "/" ++ path) ∧
    (∀ b ∈ s.blocks, b.tokenizer = .word "none" ∨ ∃ d file,
      b.tokenizer = .atom (.file d) ∧
        contents.lookup d = some (.atom (.text file))) ∧
    ∀ family ∈ s.families,
      let m := s.proves.elim family family.variant
      m.field "scales" = .secret ↔
        ∃ d, .atom (.file d) ∈ (m.field "constants").parts ∧
          ∃ label entries, contents.lookup d = some (.node label entries) ∧
            ∃ key x, (key, x) ∈ entries ∧
              .atom (.text "private") ∈ x.parts

def New.publishedBlocksShareValidRequest : Prop :=
  ∀ (files : AuxiliaryFiles),
    ∀ name ∈ [ProtocolName.hidden, .hiddenTo8K, .hiddenTo128K],
    let P := publishedProtocols files name
    let s := P.spec
    2 ≤ s.families.length ∧
    ∃ g key r, P.argument.Supports key [some r] ∧
      ∀ block ∈ s.families, ∃ w,
      (match P.model w with
        | .transformer N | .hybrid N | .general N | .bf16 N =>
          N.Instantiates block) ∧
      (classRelation s).IsValid (P.model w) (P.constraints g) r

def New.publishedSublayerTypesShareValidRequest : Prop :=
  ∀ (files : AuxiliaryFiles) (name : ProtocolName),
    let P := publishedProtocols files name
    let s := P.spec
    open KL.Eval in
    ¬ name.IsRestricted →
    ∃ g key r, P.argument.Supports key [some r] ∧
      ∀ N, IsMember s (.bf16 N) → ∃ w N', P.model w = .bf16 N' ∧
        (let ends : Bf16.Ends := N.ends
        let zero (_ _ : ℕ) := 0
        let head := mat ends.vocab ends.d_model zero
        (eval s (.bf16 N')).Equivalent
          (eval s (.bf16 { N with ends := { ends with head } }))) ∧
        (let block (N : Network Bf16.scheme) (i k : ℕ) : Option Bf16.Block :=
          N.layers[i]?.bind (·[k]?)
        let kind : Bf16.Sublayer → String
          | .attention _ => "attention" | .mamba2 _ => "mamba2"
          | .latentMoE _ => "latent" | .mlp _ | .moe _ => "gated"
        ∀ i k, ∀ b ∈ block N i k, ∃ b' ∈ block N' i k,
          kind b'.sublayer = kind b.sublayer) ∧
        (classRelation s).IsValid (.bf16 N') (P.constraints g) r

def New.publishedClassIsTheSample : Prop :=
    KL.Eval.IsMember (publishedClasses .hiddenBf16).spec =
      KL.Eval.IsMember Sample.mixed

def New.publishedWeightsAreFew : Prop :=
  ∀ (files : AuxiliaryFiles) (name : ProtocolName),
    let P := (publishedProtocols files name).iop
    Finite P.Weights ∧ (Nat.card P.Weights).size ≤ 2 ^ 133

end Statements.Surface
