-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Prover.Defs

/-! Completeness of a single batch, on the page. `Runs` gets the services' completeness from it,
and `Source` gets it from the implementation. -/

noncomputable section
namespace Proofs.Serves
open Statements Proofs.Prover
variable {P : HolographicProtocol}

/-- What the bit check reads from the evidence of all slots of a batch. -/
def reading (hash : Hash) (C : Commitment × Commitment) (published : ProofStrings) (p : P.BatchLayout)
    (made : Bytes × (ℕ → Bytes × Bytes)) : ℕ → Option ℕ :=
  (P.readOpenings C (p, (P.indexer.evaluate (ruledHash hash) p).key, { published with batch := made.1 })
    ((List.range (P.maxBatchSize p)).map fun slot => (made.2 slot).2)).evaluate hash

/-- A batch proof and its bit checks' files pass, beside the published files. -/
structure Passes (secrets : P.Secrets) (hash : Hash) (C : Commitment × Commitment) (published : ProofStrings)
    (p : P.BatchLayout) (texts : Texts) (made : Bytes × (ℕ → Bytes × Bytes)) : Prop where
  few : texts.length ≤ P.maxBatchSize p
  same : published.safeguardCommitment = C.2
  reads : ∀ slot < P.maxBatchSize p, (reading hash C published p made slot).isSome
  accepts : ∀ i t, texts[i]? = some t → P.ValidOutput secrets.1 t.1 t.2 →
    (P.verify C.1 t.1 t.2 (p, (P.indexer.evaluate (ruledHash hash) p).key, { published with batch := made.1, slotString := (made.2 i).1 })).evaluate hash = true
  verdict : ∀ i t, texts[i]? = some t → P.ValidOutput secrets.1 t.1 t.2 →
    reading hash C published p made (number (((made.2 i).1.drop 1).take 4)) =
      some (P.bits p secrets.1 secrets.2 t.1 t.2)

/-- A well-formed request is valid at class 20, and no other request is valid at any class. -/
def Scored (P : HolographicProtocol) (weights : P.Weights) : Prop :=
  ∀ prompt output, (P.WellFormed (0 :: prompt) output → P.ValidOutput weights (20 :: prompt) output) ∧
    ∀ c, P.ValidOutput weights (c :: prompt) output → P.WellFormed (0 :: prompt) output

variable (H : HonestProvers P) (secrets : P.Secrets) (Good : P.BatchLayout → Texts → Prop)

/-- With these tapes and releases, each good batch passes. -/
def Honours (hash : Hash) (C : Commitment × Commitment) (published : ProofStrings) (ρ : H.Tape) (ρ' : Option H.LinkTape)
    (releases : CommitOutput × CommitOutput) : Prop :=
  ∀ p texts, Good p texts → ∀ τ ∈ (salted (H.sampleBatchTape p) 40 hash).support,
    Passes secrets hash C published p texts
      ((P.proveBatch p (P.indexer.evaluate (ruledHash hash) p) releases texts (H.onlineProver p secrets ρ ρ' τ.1 texts) τ.2).evaluate (ruledHash hash))

/-- After any start, each good batch passes. -/
def BatchesPass : Prop := ∀ hash, ∀ a ∈ (salted H.sampleTape 32 hash).support,
  let first := (H.commitOutputs secrets a.1 none a.2 a.2).evaluate (ruledHash hash)
  Honours H secrets Good hash (first.1.commitment, first.2.commitment) (publishedStrings none first) a.1 none first

/-- After any renewal, each good batch passes. -/
def RenewalsPass : Prop := ∀ hash, ∀ a ∈ (salted H.sampleTape 32 hash).support,
  ∀ b ∈ (salted H.sampleLinkTape 32 hash).support,
  let first := (H.commitOutputs secrets a.1 none a.2 a.2).evaluate (ruledHash hash)
  let later := (H.commitOutputs secrets a.1 (some b.1) a.2 b.2).evaluate (ruledHash hash)
  Honours H secrets Good hash (first.1.commitment, first.2.commitment)
    (publishedStrings (some (publishedStrings none first)) later) a.1 (some b.1) later

/-- The batches of texts whose requests are admitted. -/
abbrev admittedTexts (admits : P.BatchLayout → List ClientRequest → Prop) (p : P.BatchLayout) (texts : Texts) : Prop :=
  admits p (texts.map fun t => ⟨t.1.tail, t.2, 0⟩)

theorem admittedTexts_scored {admits : P.BatchLayout → List ClientRequest → Prop} (weights p requests) :
    admittedTexts admits p (H.scored weights requests) ↔ admits p (requests.map fun r => ⟨r.prompt, r.output, 0⟩) := by
  simp [admittedTexts, HonestProvers.scored, Function.comp_def]

variable {H secrets Good} {Good' : P.BatchLayout → Texts → Prop}

theorem BatchesPass.mono (h : BatchesPass H secrets Good) (le : ∀ p texts, Good' p texts → Good p texts) :
    BatchesPass H secrets Good' := fun hash a m p texts g => h hash a m p texts (le p texts g)

theorem RenewalsPass.mono (h : RenewalsPass H secrets Good) (le : ∀ p texts, Good' p texts → Good p texts) :
    RenewalsPass H secrets Good' := fun hash a m b n p texts g => h hash a m b n p texts (le p texts g)

end Proofs.Serves
