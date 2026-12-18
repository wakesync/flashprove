-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
/- The types of theorems of Theorems/PublishedGames.lean as the page states them, for the proofs in Proofs/Family. -/
import Statements.Code.PublishedBoxes
import Proofs.Earlier.Page.PublishedDecisions
import Proofs.Earlier.Twins
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Stated.publishedArgumentsAreKnowledgeSound : Prop :=
    ∃ extractors, ∀ files,
      (publishedProtocols files).AreKnowledgeSound extractors

def Stated.publishedArgumentsAreComplete : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    let P := (publishedProtocols files).protocol name
    let A := P.batchArgument
    (A.index.toRandomized.QueryBound (2 ^ 54) ∧
      (∀ C C' r proof opening, (P.iop.checkAll C C' r proof
        opening).run.toRandomized.QueryBound (2 ^ 49)) ∧
      ∀ n ∈ name.claim.lengths, ∃ key, ∀ M B r,
        classRelation.Holds name.claim.spec M B r →
        r.text.length + B.addedTokens < n → A.Serves key [some r]) ∧
    (name ∉ Published.restricted → P.argumentProvers.Nonempty) ∧
    ∀ prover ∈ P.argumentProvers,
      prover.QueryBound (2 ^ 55) ∧ (∀ bound, prover.Complete bound) ∧
      ∀ hash key state batch proof part next, ((proof, part), next) ∈
        ((prover.prove key state batch).run hash).support →
        ∀ slot < 2 ^ 32,
          let (slotString, _) := part slot; slotNumber slotString = slot

def Stated.publishedArgumentsAreZeroKnowledge : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    let P := (publishedProtocols files).protocol name
    ∀ chosen, name.claim.bound.Covers chosen →
    ∃ simulator, ∀ prover ∈ P.argumentProvers, ∀ steps,
      (prover.stateful chosen).IsZeroKnowledge P.batchArgument.index simulator
        steps (zeroKnowledgeError chosen.links)

def Stated.explicitVerifiersDecideAsCompiled : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    let P := ((publishedProtocols files).protocol name).iop
    ∃ read : (variant : ℕ) → Option Bytes → Option P.BatchLayout,
      ((∀ p, ∃ i bytes, read i bytes = some p) ∧
        ∀ i bytes, ∀ p ∈ read i bytes, P.indexOf p = i ∧
          ∃ label, P.describe p = (label, bytes.getD [])) ∧
      ∀ logging i bytes key C strings requests,
        explicitVerifier files name logging i bytes key C strings requests =
          requests.map (P.decision (read i bytes) key C strings)

def Stated.publishedClassesAreOfFiles : Prop :=
  ∀ (name : Published),
    let (s, contents) := (name.claim.definition, name.claim.contents)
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
    ∀ b ∈ s.blocks, b.tokenizer = .word "none" ∨ ∃ d file,
      b.tokenizer = .atom (.file d) ∧
        contents.lookup d = some (.atom (.text file))

def Stated.publishedWeightsAreInteroperable : Prop :=
    ∃ extractors : PublishedExtractors, extractors.Interoperable ∧ ∀ files,
      (publishedProtocols files).AreKnowledgeSound extractors

end Statements
