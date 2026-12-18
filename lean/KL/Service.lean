-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Service.lean: the compiled service of a function with plans and a witness, and its simulator. -/
import KL.Prover
import KL.Cost
import KL.Bare
import Face.IopArgumentToy
import Face.SimulatorTold
import Face.SimulatorShowing
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference CodeToy.Argument
open scoped ENNReal Classical

/-! ## Any provers, with tables of salts beside their random choices -/

section
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} {family : Iop.Family T.Mode T.Weights Safeguard Verdict}
abbrev saltedTypes (T : ServiceTypes) : ServiceTypes := { T with Randomness := T.Randomness × Salts }
def saltedProvers (provers : Iop.Provers family Secrets Tape) : Iop.Provers (T := saltedTypes T) family Secrets (Tape · × Salts) where
  secrets := provers.secrets
  randomness drawn := provers.randomness drawn.1
  committers secrets drawn := provers.committers secrets drawn.1
  holds provider weights drawn := provers.holds provider weights drawn.1
  prover mode secrets drawn tape := provers.prover mode secrets drawn.1 tape.1
  slot tape := provers.slot tape.1
variable {provers : Iop.Provers family Secrets Tape} (laws : Iop.Hiding provers Report) (uniform : laws.honest.Draws) (trees leaves : ℕ)
def saltedLaws : Iop.Hiding (T := saltedTypes T) (saltedProvers provers) Report :=
  { laws with sample := lawOf (withSalts uniform.sample trees leaves 32), tape := fun mode => lawOf (withSalts (uniform.tape mode) trees leaves 40) }
def saltedUniform : (saltedLaws laws uniform trees leaves).honest.Draws :=
  ⟨withSalts uniform.sample trees leaves 32, fun mode => withSalts (uniform.tape mode) trees leaves 40, rfl, fun _ => rfl⟩
def saltedDraws (sample : RandomizedOracleAlgorithm T.Randomness) (tape : ∀ mode, RandomizedOracleAlgorithm (Tape mode))
    (free : sample.QueryBound 0 ∧ ∀ mode, (tape mode).QueryBound 0) : Iop.Draws (saltedTypes T) (Tape · × Salts) :=
  ⟨withSalts sample trees leaves 32, fun mode => withSalts (tape mode) trees leaves 40, (fill 32 ·.2), fun _ => (fill 40 ·.2),
    asksNothing (withSalts_noQuery free.1 ..), fun mode => asksNothing (withSalts_noQuery (free.2 mode) ..)⟩
end

/-! ## Plain files: the files on the commitment are published, a batch shows its proof, a client gets its files or a receipt -/

abbrev plainTypes (Mode Weights Randomness : Type) : ServiceTypes :=
  { Mode, Weights, Randomness, Proof := ProofFiles, Provider := Unit, Announcement := Unit, ClientAnnouncement := Unit, announcement := id, toClients := id
    Published := fun _ => List ProofFiles, Posted := fun _ => List ProofFiles, posted := id, BatchFile := Bytes, Package := ProofFiles, Ask := Empty, Part := Unit, proof := id }
def bare (files : ProofFiles) : ProofFiles := { files with safeguardCommitment := fun _ => false, safeguardWeights := [], safeguardNames := [] }
section
variable {Mode Weights Randomness Safeguard Verdict : Type}
def plainFiles (family : Protocols (plainTypes Mode Weights Randomness) Safeguard Verdict) (Tape : Mode → Type)
    (back : ∀ mode files, (family.protocol mode).files (family.proof mode (bare files)) = if family.offline.safeguard.isSome then files else bare files) : OtherFiles family Tape where
  additions _ _ := ⟨Unit, fun _ => pure ([], ()), fun _ _ _ _ => pure (fun _ => littleEndian 32 0, [], fun _ => noFiles, ()), fun _ _ ask => ask.elim⟩
  names _ _ := noNames
  writers := ⟨fun _ files => files, fun _ file => file, fun _ => bare, fun _ _ => ()⟩
  asProof := bare
  noProof := noFiles
  written _ _ := rfl
  readBack := back
/-- It writes packages and receipts from what the compiled files show. -/
def packing (Mode Report : Type) : Extension (proofsOnly Mode (List ProofFiles) Report) ⟨Mode, List ProofFiles, Bytes, ProofFiles, Empty, Unit⟩ where
  State := Unit
  mode := id
  start _ files := .done (files, ())
  query state input := .query input fun answer => .done (answer, state)
  batch _ shown := (Compiler.hash (tagged 9 shown.2.1.1.batch)).asExperimentStep.bind fun digest => .done (shown.2.1.1.batch, ((shown.2.2.map fun own => bare (own.2.2.elim
    { noFiles with client := digest ++ shown.2.1.2.1 ++ (littleEndian 4 own.2.1 ++ digestBytes (shown.2.1.2.2 own.2.1).2.1) } fun client => { shown.2.1.1 with client })).getD · noFiles), ())
  asks _ _ _ := none
  part _ _ ask := ask.elim
end

namespace System
variable {p : ℕ} [Big p] (S : System p) (H : Plans) (W : Witness S)
def uniform (T proof first) : (S.laws H W T proof first false).honest.Draws :=
  ⟨CodeToy.uniform (S.Drawn H), fun _ => CodeToy.uniform (S.Drawn H), CodeToy.map_uniform _, fun _ => CodeToy.map_uniform _⟩
abbrev unit : ServiceTypes := plainTypes Unit Unit Unit
abbrev serviceTypes : ServiceTypes := plainTypes S.Mode S.Weights (S.Drawn H × Salts)
def serviceProvers : Iop.Provers (T := S.serviceTypes H) S.family S.Weights fun _ => S.Drawn H × Salts := saltedProvers (S.provers H W unit id false)
def draws : Iop.Draws (S.serviceTypes H) fun _ => S.Drawn H × Salts :=
  saltedDraws (T := S.honestTypes H unit id) S.trees (2 ^ 35) (CodeToy.uniform _) (fun _ => CodeToy.uniform _) ⟨fun _ => trivial, fun _ _ => trivial⟩
def claims (batches queries : ℕ) : ServiceClaims (S.serviceTypes H) where
  relation mode w := S.relation w mode
  variants _ prompt := [prompt]
  ClaimChoice := Unit
  claimChoice := id
  claimed _ _ _ := id
  InBatch _ file package := package.batch = file
  IsReceipt proof := proof.client.length = 100 ∧ proof = { noFiles with client := proof.client }
  limits := ⟨W.admits, batches, queries, 0⟩
  ClientLeak := List Bool × List ℕ
  clientLeak _ w batch := (S.leak w batch).map fun told => (told.1, ())
def otherFiles : OtherFiles (Iop.laidOut (T := S.serviceTypes H) S.family S.layout (S.serviceProvers H W) (S.draws H)) fun _ => S.Drawn H × Salts := plainFiles _ _ fun _ _ => rfl
/-- **The compiled service.** -/
def service (batches queries : ℕ) : ProofService :=
  Iop.compile (T := S.serviceTypes H) S.family S.layout (S.serviceProvers H W) (S.draws H) (fun _ _ _ => none) (S.claims H W batches queries) (S.otherFiles H W)
variable (first : S.Mode)
def serviceLaws : Iop.Hiding (S.serviceProvers H W) Unit := saltedLaws (S.laws H W unit id first false) (S.uniform H W unit id first) S.trees (2 ^ 35)
def serviceUniform : (S.serviceLaws H W first).honest.Draws := saltedUniform (S.laws H W unit id first false) (S.uniform H W unit id first) S.trees (2 ^ 35)
abbrev core := ((S.serviceLaws H W first).laidOut S.layout (S.draws H) (S.serviceUniform H W first)).honest
/-- **The simulator**: the compiler's, at the blank weights, with packages and receipts. -/
def simulator : ServiceSimulator ((S.serviceTypes H).clientInterface ()) (List Bool × List ℕ) Unit :=
  (ServiceSimulator.extend (I := proofsOnly S.Mode (List ProofFiles) Unit) ((S.core H W first).simulator.showing id) (packing S.Mode Unit)).toldThrough (fun _ => id) fun _ => []
/-- The error after so many batches and queries, if first attempts are dropped with chance at most ε. -/
def hidingError (ε : ℝ≥0∞) (batches queries : ℕ) : ℝ≥0∞ := Compiler.hidingError ⟨H.opens, H.serves, H.spare, ε, S.guess H⟩ S.proverSizes 1 batches queries
end System
end KL
