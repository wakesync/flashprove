-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.PathsOuter
import Proofs.Keyed.Held
import Proofs.Prover.Defs

/-! What it means that the page's honest provers write the implementation's files with the openings of the index added. -/

noncomputable section
namespace Proofs.Keyed
open Statements Proofs.Prover
open VerifiableInference (ServiceTypes RandomizedOracleAlgorithm)
open FlashProve.Compiler (Protocol Strategies LinkStrategies)

abbrev SrcFiles : Type := FlashProve.Compiler.ProofFiles
/-- The two first proofs as the page publishes them, and the keys of their indices. -/
abbrev Setups : Type := (Bytes × Bytes) × IndexKey × IndexKey
def setupsOf (f : ProofStrings) : Setups := ((f.weights.commitString, f.safeguard.commitString), f.weights.key, f.safeguard.key)

/-- The page's files for the implementation's. Files that begin with 1 are links. -/
def pageFiles (s : Setups) (f : SrcFiles) : ProofStrings := let link (b : Bytes) := if f.weights.head? = some 1 then some b else none
  ⟨⟨s.1.1, f.names, link f.weights, s.2.1⟩, ⟨s.1.2, f.safeguardNames, link f.safeguardWeights, s.2.2⟩, f.safeguardCommitment, f.batch, f.client⟩

/-- At one hash function, after the start: the tagged mode, the tag and seal, the new file of a batch, and the first proofs. -/
structure Adding (P : HolographicProtocol) (M : Type) where
  mode : P.BatchLayout → M
  own : P.BatchLayout → KL.Tag × Bytes
  file : P.BatchLayout → SrcFiles → Bytes
  setup : Setups

/-- A public program that makes the first proofs from the implementation's. -/
abbrev More : Type := Commitment → SrcFiles → VerifiableInference.DeterministicOracleAlgorithm Setups

/-- The first proofs with the openings of their indices, and the keys of the sides that have an index. -/
def pasting {Mode W G V : Type} {modes : FlashProve.Compiler.Modes (Mode × KL.Tag) W G V} (Y : KL.Paths.Outer modes) (has : Bool → Bool) (made : Bool → KL.Paths.Indexed KL.Tag) : More :=
  fun c l => do
    let key g : IndexKey := if has g then .of ((made g).tag, (made g).sealed) else {}
    pure (← Y.paste made (c, l.safeguardCommitment) (l.weights, l.safeguardWeights), key false, key true)

/-- What a sealing adds. `h` is the hash function under the work rule. -/
def adding {P : HolographicProtocol} {Mode M W G V : Type} {modes : FlashProve.Compiler.Modes (Mode × KL.Tag) W G V} (X : KL.Paths.Sealing modes)
    (N : KL.Paths.Indexing Mode KL.Tag) (named : M ≃ Mode × KL.Tag) (μ : P.BatchLayout → Mode) (more : More) (h : Hash) (c : Commitment)
    (first : SrcFiles) : Adding P M :=
  let made := N.run.evaluate h
  { mode p := named.symm (μ p, (N.at made (μ p)).tag)
    own p := ((N.at made (μ p)).tag, (N.at made (μ p)).sealed)
    file p files := ((X.pasted N made c first (μ p) files).evaluate h).batch
    setup := (more c first).evaluate h }

variable {P : HolographicProtocol} (H : HonestProvers P) (secrets : P.Secrets)
  {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  (Good : P.BatchLayout → Texts → Prop) (x : Secrets)

/-- With these tapes, the page's provers publish the implementation's files `l`, and write its proof for each good batch, with what is added. -/
structure ServingBy (A : Adding P T.Mode) (side : Strategies protocol Secrets Tape) (hash : Hash) (ρ : H.Tape) (ρ' : Option H.LinkTape)
    (releases : CommitOutput × CommitOutput) (r : T.Randomness) (l : SrcFiles) : Prop where
  release : ∀ mode, (side.release mode x r).evaluate (ruledHash hash) = (releases.1.commitment, [l])
  bare : l.client = []
  shows : ∀ old : Option ProofStrings, old.isSome = ρ'.isSome → (∀ o ∈ old, setupsOf o = A.setup) → publishedStrings old releases = pageFiles A.setup l
  key : ∀ p texts, Good p texts → (P.indexer.evaluate (ruledHash hash) p).key = .of (A.own p)
  batch : ∀ p texts, Good p texts → Coupled (fun (τ : H.BatchTape × Salts) t =>
      let made := (P.proveBatch p (P.indexer.evaluate (ruledHash hash) p) releases texts
        (H.onlineProver p secrets ρ ρ' τ.1 texts) τ.2).evaluate (ruledHash hash)
      let files := (side.prove (A.mode p) x r t texts fun _ => FlashProve.Compiler.littleEndian 32 0).evaluate (ruledHash hash)
      made.1 = A.file p { (files 0).1 with client := [] } ∧ made.1.take 66 = (files 0).1.batch.take 66 ∧
      ∀ slot < P.maxBatchSize p, files slot = ({ l with batch := (files 0).1.batch, client := (made.2 slot).1 }, (made.2 slot).2))
    (salted (H.sampleBatchTape p) 40 hash) ((side.seededTape (A.mode p)).run (ruledHash hash))

def Serving (A : Adding P T.Mode) (side : Strategies protocol Secrets Tape) (hash : Hash) (ρ : H.Tape) (ρ' : Option H.LinkTape)
    (releases : CommitOutput × CommitOutput) (r : T.Randomness) : Prop := ∃ l, ServingBy H secrets Good x A side hash ρ ρ' releases r l

/-- After these first tapes, each renewal is the implementation's link. -/
def Renewing (A : Adding P T.Mode) (side : Strategies protocol Secrets Tape) (later : LinkStrategies protocol Secrets Tape) (hash : Hash)
    (ρ : H.Tape) (salts : Salts) (r : T.Randomness) : Prop :=
  ∀ number, Coupled (fun (b : H.LinkTape × Salts) fresh =>
      Serving H secrets Good x A (side.afterLink later number fresh) hash ρ (some b.1)
        ((H.commitOutputs secrets ρ (some b.1) salts b.2).evaluate (ruledHash hash)) r)
    (salted H.sampleLinkTape 32 hash) (later.draw.run (ruledHash hash))

variable (add : Commitment → SrcFiles → Adding P T.Mode)

/-- At one hash function, the page's provers are the implementation's, without renewals. `add` is `adding X N named μ more (ruledHash hash)`. -/
def RealizesAt (side : Strategies protocol Secrets Tape) (sample : RandomizedOracleAlgorithm T.Randomness) (hash : Hash) : Prop :=
  Coupled (fun (a : H.Tape × Salts) r => let first := (H.commitOutputs secrets a.1 none a.2 a.2).evaluate (ruledHash hash)
      ∃ l, ServingBy H secrets Good x (add first.1.commitment l) side hash a.1 none first r l)
    (salted H.sampleTape 32 hash) (sample.run (ruledHash hash))

/-- The same with renewals. -/
def RealizesLinksAt (side : Strategies protocol Secrets Tape) (sample : RandomizedOracleAlgorithm T.Randomness)
    (later : LinkStrategies protocol Secrets Tape) (hash : Hash) : Prop :=
  Coupled (fun (a : H.Tape × Salts) r => let first := (H.commitOutputs secrets a.1 none a.2 a.2).evaluate (ruledHash hash)
      ∃ l, let A := add first.1.commitment l
        ServingBy H secrets Good x A side hash a.1 none first r l ∧ Renewing H secrets Good x A side later hash a.1 a.2 r)
    (salted H.sampleTape 32 hash) (sample.run (ruledHash hash))

variable {H secrets Good x add} in
theorem RealizesLinksAt.realizes {side : Strategies protocol Secrets Tape} {sample later hash}
    (h : RealizesLinksAt H secrets Good x add side sample later hash) : RealizesAt H secrets Good x add side sample hash :=
  h.mono fun _ _ _ _ k => k.imp fun _ => And.left

end Proofs.Keyed
