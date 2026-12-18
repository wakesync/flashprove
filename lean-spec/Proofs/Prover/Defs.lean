-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Face.CompilerLinkService
import Proofs.Base.Below
import Proofs.Compiler.Defs
import Proofs.Prover.Coupled

/-! What it means that the page's honest provers write the same files as the implementation's. -/

noncomputable section
namespace Proofs.Prover
open Statements
open VerifiableInference (ServiceTypes RandomizedOracleAlgorithm)
open FlashProve.Compiler (Protocol Strategies LinkStrategies)

abbrev Texts : Type := List (List Token × List Token)

/-- The implementation's files for a pair of releases. After a renewal it holds the link proofs in place of the setup proofs. -/
def srcFiles (releases : CommitOutput × CommitOutput) : FlashProve.Compiler.ProofFiles :=
  ⟨releases.1.proof, releases.1.copy, [], [], releases.2.commitment, releases.2.proof, releases.2.copy⟩

/-- A tape and a table of salts, as the page draws them. -/
def salted {α : Type} (tape : RandomizedAlgorithm α) (first : ℕ) (hash : Hash) : PMF (α × Salts) :=
  (tape.run hash).bind fun ρ => ((drawSalts first).run hash).map (ρ, ·)

/-- A tree opens its symbols wherever they have the format's length. -/
def Opened (h : Hash) (format : OracleFormat) (sent : (ℕ → Bytes) × Tree) : Prop := ∀ places : List ℕ,
  (∀ i ∈ places, i < format.symbols ∧ (sent.1 i).length = format.symbolLength) →
    ∀ rest, Reading.at h (format.opening sent.2.root places) (sent.2.opening places ++ rest) = some (places.map sent.1, rest)

/-- What the writer writes at each step is what the verifier reads there. -/
def InStep {α : Type} (h : Hash) (salts : ℕ × ℕ → Bytes) : Verifier α → Strategy → ℕ → Transcript → List SentOracle → List (ℕ × OracleFormat × Bytes) → Prop
  | .message length next, .message bytes rest, i, t, sent, roots =>
    bytes.length = length ∧ InStep h salts (next bytes) rest i { t with pending := t.pending ++ bytes } sent roots
  | .oracle name format next, .oracle symbols rest, i, t, sent, roots =>
    let tree := (format.build (fun place => salts (i, place)) symbols).evaluate h
    InStep h salts next rest (i + 1) ((t.absorb "root" tree.root).evaluate h) ((name, symbols, tree) :: sent) ((name, format, tree.root) :: roots)
  | .toss work count next, .toss rest, i, t, sent, roots =>
    let flushed := t.flush.evaluate h
    let n := (search work flushed.state (2 ^ (work + 9))).evaluate h
    let ready := if work = 0 then flushed else (flushed.absorb "c" (littleEndian 8 (n.getD 0))).evaluate h
    let coins := (coinsFrom ready.state count).evaluate h
    (work ≠ 0 → work ≤ 32 ∧ n.isSome) ∧ InStep h salts (next coins) (rest coins) i ((ready.absorb "drawn" []).evaluate h) sent roots
  | .query name places next, s, i, t, sent, roots => ∃ x ∈ sent.lookup name, ∃ y ∈ roots.lookup name,
    (∀ rest, Reading.at h (y.1.opening y.2 places) (x.2.opening places ++ rest) = some (places.map x.1, rest)) ∧
    InStep h salts (next (places.map x.1)) s i (t.flush.evaluate h) sent roots
  | .accept _, .done _, _, _, _, _ => True
  | _, _, _, _, _, _ => False

/-- The form of a release. -/
structure Shaped {Secret : Type} (S : Encoding Secret) (h : Hash) (r : CommitOutput) : Prop where
  statement : r.statement = digestBytes r.commitment ++ (Statements.hash (tagged 9 (r.proof.take (98 + S.answerLength)))).evaluate h ++
    (Statements.hash (tagged 9 r.copy)).evaluate h
  sample : r.sample = (r.proof.drop 66).take (32 + S.answerLength)
  root : r.copy.drop 4 = r.sent.2.root
  long : r.sample.length = 32 + S.answerLength

/-- Each attempt at a batch, without an index, is dropped or in step, and the second is in step. -/
def Steady (P : HolographicProtocol) (h : Hash) (p : P.BatchLayout) (r : CommitOutput × CommitOutput) (online : OnlineProver) (salts : Salts) : Prop :=
  Opened h P.weights.copy r.1.sent → Opened h P.safeguard.copy r.2.sent → ∀ (second : Bool) (t : Transcript), t.state.length = 32 → let string := P.drawString.evaluate h
    let v := P.onlineBatch p second string r.1.sample r.2.sample []; let s := online.prover second string r.1.sample r.2.sample []
    let salts index := salts (2 + second.toNat, index); let sent := [(1, r.1.sent), (8, r.2.sent)]
    (¬second ∧ ∀ file y, (v.write salts s 0 t sent file).evaluate h = some y → y.2.2 = false) ∨
      InStep h salts v s 0 t sent [(1, P.weights.copy, r.1.sent.2.root), (8, P.safeguard.copy, r.2.sent.2.root)]

/-- The same for the attempts at a commit proof. -/
def SteadyOnce {Secret : Type} (S : Encoding Secret) (h : Hash) (string : List Bytes) (secret : Secret) (c : Committer S) : Prop :=
  ∀ (tree : Tree) (point : Bytes) (fresh : ℕ × ℕ → Bytes) (second : Bool) (t : Transcript), let symbols := S.encode string secret c.randomness
    Opened h S.word (symbols, tree) → point.length = 32 → (∀ x, (fresh x).length = 32) → t.state.length = 32 →
    let v := S.offline second string point (S.honestOutOfDomainAnswer string secret c.randomness point) []; let s := c.prover second string point []
    (S.honestOutOfDomainAnswer string secret c.randomness point).length = S.answerLength ∧
    ((¬second ∧ ∀ file y, (v.write fresh s 0 t [(1, symbols, tree)] file).evaluate h = some y → y.2.2 = false) ∨
      InStep h fresh v s 0 t [(1, symbols, tree)] [(1, S.word, tree.root)])

variable {P : HolographicProtocol} (H : HonestProvers P) (secrets : P.Secrets)
  {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  (μ : P.BatchLayout → T.Mode) (Good : P.BatchLayout → Texts → Prop) (x : Secrets)

/-- With these tapes, the page's provers publish the implementation's files, and write its proof for each good batch. For protocols without an index. -/
structure Serving (side : Strategies protocol Secrets Tape) (hash : Hash) (ρ : H.Tape) (ρ' : Option H.LinkTape)
    (releases : CommitOutput × CommitOutput) (r : T.Randomness) : Prop where
  release : ∀ mode, (side.release mode x r).evaluate (ruledHash hash) = (releases.1.commitment, [srcFiles releases])
  batch : ∀ p texts, Good p texts → Coupled (fun (τ : H.BatchTape × Salts) t =>
      let made := (P.proveBatch p {} releases texts (H.onlineProver p secrets ρ ρ' τ.1 texts) τ.2).evaluate (ruledHash hash)
      ∀ slot < P.maxBatchSize p,
        (side.prove (μ p) x r t texts fun _ => FlashProve.Compiler.littleEndian 32 0).evaluate (ruledHash hash) slot =
          ({ srcFiles releases with batch := made.1, client := (made.2 slot).1 }, (made.2 slot).2))
    (salted (H.sampleBatchTape p) 40 hash) ((side.seededTape (μ p)).run (ruledHash hash))
  shaped : Shaped P.weights (ruledHash hash) releases.1 ∧ Shaped P.safeguard (ruledHash hash) releases.2
  steady : ∀ p texts, Good p texts → ∀ τ ∈ (salted (H.sampleBatchTape p) 40 hash).support,
    Steady P (ruledHash hash) p releases (H.onlineProver p secrets ρ ρ' τ.1 texts) τ.2
  once : ρ' = none → let string := P.drawString.evaluate (ruledHash hash); let c := H.committers secrets ρ ρ'
    SteadyOnce P.weights (ruledHash hash) string secrets.1 c.1 ∧ SteadyOnce P.safeguard (ruledHash hash) string secrets.2 c.2

/-- The page's provers are the implementation's, without renewals. -/
def Realizes (side : Strategies protocol Secrets Tape) (sample : RandomizedOracleAlgorithm T.Randomness) : Prop :=
  ∀ hash, Coupled (fun (a : H.Tape × Salts) r =>
      Serving H secrets μ Good x side hash a.1 none ((H.commitOutputs secrets a.1 none a.2 a.2).evaluate (ruledHash hash)) r)
    (salted H.sampleTape 32 hash) (sample.run (ruledHash hash))

/-- After these first tapes, each renewal is the implementation's link. -/
def Renewing (side : Strategies protocol Secrets Tape) (later : LinkStrategies protocol Secrets Tape) (hash : Hash)
    (ρ : H.Tape) (salts : Salts) (r : T.Randomness) : Prop :=
  ∀ number, Coupled (fun (b : H.LinkTape × Salts) fresh =>
      Serving H secrets μ Good x (side.afterLink later number fresh) hash ρ (some b.1)
        ((H.commitOutputs secrets ρ (some b.1) salts b.2).evaluate (ruledHash hash)) r)
    (salted H.sampleLinkTape 32 hash) (later.draw.run (ruledHash hash))

/-- The page's provers are the implementation's, with renewals. -/
def RealizesLinks (side : Strategies protocol Secrets Tape) (sample : RandomizedOracleAlgorithm T.Randomness)
    (later : LinkStrategies protocol Secrets Tape) : Prop :=
  ∀ hash, Coupled (fun (a : H.Tape × Salts) r =>
      Serving H secrets μ Good x side hash a.1 none ((H.commitOutputs secrets a.1 none a.2 a.2).evaluate (ruledHash hash)) r ∧
        Renewing H secrets μ Good x side later hash a.1 a.2 r)
    (salted H.sampleTape 32 hash) (sample.run (ruledHash hash))

variable {H secrets μ Good x} in
theorem RealizesLinks.realizes {side : Strategies protocol Secrets Tape} {sample later}
    (h : RealizesLinks H secrets μ Good x side sample later) : Realizes H secrets μ Good x side sample :=
  fun hash => (h hash).mono fun _ _ _ _ k => k.1

end Proofs.Prover
