-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
/- The types of theorems of Theorems/Published.lean as the page states them, for the proofs in Proofs/Family. -/
import Proofs.Earlier.Page.BatchCompiler
import Statements.Code.PublishedBoxes
import Proofs.Earlier.Twins
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Stated.publishedProtocolsExpand : Prop :=
  ∀ (name : Published),
    name.Expands

def Stated.publishedProtocolsBindAndAreSound : Prop :=
    ∃ E E', ∀ files, (publishedProtocols files).AreBindingAndSound E E'

def Stated.publishedProtocolsAreComplete : Prop :=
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
    (name ∉ Published.restricted → P.batchProviders.Nonempty) ∧
    ∀ provider ∈ P.batchProviders,
      provider.QueryBound (2 ^ 55) ∧ (∀ bound, provider.Complete bound) ∧
      ∀ hash key state batch proof part next, ((proof, part), next) ∈
        ((provider.prove key state batch).run hash).support →
        ∀ slot < 2 ^ 32, let (slotString, _) := part slot; slotNumber slotString = slot

def Stated.publishedProtocolsHide : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    let P := (publishedProtocols files).protocol name
    ∀ chosen, name.claim.bound.Covers chosen →
    ∃ simulator, ∀ provider ∈ P.batchProviders, ∀ steps,
      (provider.stateful chosen).Hides P.batchArgument.index simulator steps
        fun n k =>
          generalZeroKnowledgeError (2 ^ 51) chosen.links k (n + k + 2 ^ 54) +
            k * (3 * n + (5 * 2 ^ 48 + 2 ^ 26) * k + 2 ^ 56) / 2 ^ 231

def Stated.publishedVerifiersAreTheVerifiers : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    let P := ((publishedProtocols files).protocol name).iop
    ∃ read : (variant : ℕ) → Option Bytes → Option P.BatchLayout,
      ((∀ p, ∃ i bytes, read i bytes = some p) ∧
        ∀ i bytes, ∀ p ∈ read i bytes, P.indexOf p = i ∧
          ∃ label, P.describe p = (label, bytes.getD [])) ∧
      ∀ logging i bytes key C strings requests,
        explicitVerifier files name logging i bytes key C strings requests =
          requests.map fun (r, slotString, opening) => (read i bytes).any fun p =>
            (decides (P.checkAll C strings.safeguardCommitment r
              (p, key, { strings with slotString }) opening)).evaluate
                blake2bHash

def Stated.publishedSecretsAreMembers : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    let P := (publishedProtocols files).protocol name
    let s := name.claim.spec
    ((∀ w, KL.Eval.IsMember s (P.model w)) ∧
      ∀ g, classRelation.AreConstraints s (P.constraints g)) ∧
    (∀ M, KL.Eval.IsMember s M → ∃ w, P.Represents w M) ∧
    Nonempty P.iop.Secrets ∧ ∀ w g, name ∉ Published.restricted →
      let IsValid := classRelation.IsValid s (P.model w) (P.constraints g)
      (∃ key r, P.batchArgument.Serves key [some r] ∧ IsValid r) ∧
      ∀ r, IsValid r → r.score.sum_level = some 0 → ∃ r' reply,
        IsValid r' ∧ r'.score = r.score ∧
        (∃ key bits,
          P.batchArgument.Serves key [some { r' with reply, bits }]) ∧
        ∀ bits, ¬ IsValid { r' with reply, bits }

def Stated.publishedKeysPass : Prop :=
  ∀ (files : AuxiliaryFiles) (name : Published),
    let P := ((publishedProtocols files).protocol name).iop
    ∀ hash, ∀ keys ∈ P.generateKeys.evaluate hash, ∀ p,
      ∀ check ∈ [P.keyPasses p (keys.indexKey p),
          P.weights.keyPasses keys.commitKeys.weights,
          P.safeguard.keyPasses keys.commitKeys.safeguard],
        check.evaluate hash = true

def Stated.publishedContentsAreOfFiles : Prop :=
  ∀ (name : Published),
    let (s, contents) := (name.claim.definition, name.claim.contents)
    (∃ code ∈ classPrinter s, (∀ s', code ∈ classPrinter s' → s' = s) ∧
      fileDigest ("spec 3 whole\n" ++ code) = name.digest) ∧
    (∃ files values, List.Forall₂ FileHolds files values ∧
      contents = (files.zip values).flatMap fun (file, x) =>
        (fileDigest file, x) :: entries (fileDigest file) x) ∧
    (∀ m ∈ s.families, ∀ key x, (key, x) ∈ m.fields ++ m.variants.flatten →
      ∀ file path, (file, path) ∈ namesAt "" x →
        ('/' ∉ file.toList ∧
          contents.lookup file matches some (.list _) | some (.node ..)) ∨
        ∃ d, m.field "constants" = .atom (.file d) ∧
          file = d ++ "/" ++ path) ∧
    ∀ b ∈ s.blocks, b.tokenizer = .word "none" ∨ ∃ d file,
      b.tokenizer = .atom (.file d) ∧
        contents.lookup d = some (.atom (.text file))

def Stated.publishedClaimsAreNotEmpty : Prop :=
    (∀ name : Published, name.claim.lengths ≠ [] ∧
      2 ^ 13 ≤ name.claim.bound.batches ∧ 1 ≤ name.claim.bound.links) ∧
    ∀ names links, (names, links) ∈ Published.together →
      names ≠ [] ∧ ∀ name ∈ names, links ≤ name.claim.bound.links

def Stated.publishedBatchProversAreComplete : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    let P := (publishedProtocols files).protocol name
    (∃ shapes, P.FormsBatches shapes) ∧
    ∀ chosen, name.claim.bound.Covers chosen → ∀ x ∈ P.provers,
      let Z := P.iop.batchProver P.IsValid x.provers chosen .univ
      ∀ hash, ∀ keys ∈ P.iop.generateKeys.evaluate hash,
      ∀ n k (session : Z.Session n k),
      ∀ view ∈ ((session.real keys).run hash).support,
        P.iop.DisclosedPass session.secrets.val hash keys.commitKeys
          keys.indexKey view

def Stated.publishedBatchProversHideOthers : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    let P := (publishedProtocols files).protocol name
    ∀ chosen, name.claim.bound.Covers chosen → ∃ simulator, ∀ x ∈ P.provers,
      let Z := P.iop.batchProver P.IsValid x.provers chosen .univ
      WithBatchErrors (Z.Hides P.iop.generateKeys simulator) chosen.links

def Stated.publishedBatchProversShareWeights : Prop :=
  ∀
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → Published) (chosen),
    Published.RunTogether name chosen →
    let P i := ((publishedProtocols files).protocol (name i)).iop
    (∀ i, (name i).claim.commitments.weights =
      (name 0).claim.commitments.weights) ∧
    (∀ i w, ∃ weights : ∀ j, (P j).Weights, weights i = w ∧
      ((publishedProtocols files).jointProvers name
        {x | ∀ j, (x j).weights = weights j}).Nonempty) ∧
    ∃ simulator, ∀ secrets,
    ∀ J ∈ (publishedProtocols files).jointProvers name secrets,
      let index := allIndexers fun i => (P i).generateKeys
      let Z := jointProver P
        (fun i => ((publishedProtocols files).protocol (name i)).IsValid)
        chosen J secrets
      (∀ hash, ∀ keys ∈ index.evaluate hash, ∀ n k (session : Z.Session n k),
      ∀ view ∈ ((session.real keys).run hash).support, ∀ i,
        (view.key i).commitment = (view.key 0).commitment ∧
        (P i).DisclosedPass (session.secrets.val i) hash
          (keys i).commitKeys (keys i).indexKey
          { key := view.key i
            proofs := view.proofs.filterMap fun (⟨j, step⟩, answer) =>
              if h : j = i then some (h ▸ step, answer) else none }) ∧
      let N := ∑ i, ((chosen i).links + 1)
      ∀ t : StepCount, Z.Hides index simulator t fun n _ =>
        if n ≤ 2 ^ 64 then 9 * (N + 1) * (t : ℕ) / 2 ^ 160 else 1

end Statements
