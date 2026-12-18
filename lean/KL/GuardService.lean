-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardService.lean: the bit-checked service of a function with a safeguard, and its simulators. A provider is its safeguard. -/
import KL.GuardProver
import KL.Service
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference CodeToy.Argument
open scoped ENNReal Classical

/-! ## Plain files, and a bit check for each ask -/

abbrev bitCheckTypes (Mode Weights Randomness Provider : Type) : ServiceTypes :=
  { Mode, Weights, Randomness, Provider, Proof := ProofFiles, Announcement := Unit, ClientAnnouncement := Unit, announcement := fun _ => (), toClients := id
    Published := fun _ => List ProofFiles, Posted := fun _ => List ProofFiles, posted := id, BatchFile := Bytes, Package := ProofFiles, Ask := Unit
    Part := ProofFiles × List Bytes, proof := id }
section
variable {Mode Weights Randomness Provider Safeguard Verdict : Type}
def bitCheckFiles (family : Protocols (bitCheckTypes Mode Weights Randomness Provider) Safeguard Verdict) (Tape : Mode → Type) (guarded : family.offline.safeguard.isSome)
    (back : ∀ mode files, (family.protocol mode).files (family.proof mode files) = files) : OtherFiles family Tape where
  additions _ _ := ⟨Unit, fun _ => pure ([], ()), fun _ _ _ _ => pure (fun _ => littleEndian 32 0, [], fun _ => noFiles, ()), fun _ _ _ => pure (some (noFiles, []), ())⟩
  names _ _ := noNames
  writers := ⟨fun _ files => files, fun _ file => file, fun _ files => files, fun _ bitCheck => bitCheck⟩
  asProof := id
  noProof := noFiles
  written _ _ := rfl
  readBack mode files := (back mode files).trans (if_pos guarded).symm
def bitCheckOf (part : ProofFiles × List Bytes) : Option (ProofFiles × List Bytes) := some ({ part.1 with client := [] }, part.2)
/-- It writes packages, receipts and bit checks from what the compiled files show. -/
def reporting (Mode Report : Type) : Extension (proofsOnly Mode (List ProofFiles) Report) ⟨Mode, List ProofFiles, Bytes, ProofFiles, Unit, ProofFiles × List Bytes⟩ where
  State := Unit
  mode := id
  start _ files := .done (files, ())
  query state input := .query input fun answer => .done (answer, state)
  batch _ shown := (Compiler.hash (tagged 9 shown.2.1.1.batch)).asExperimentStep.bind fun digest => .done (shown.2.1.1.batch, ((shown.2.2.map fun own => own.2.2.elim
    { noFiles with client := digest ++ shown.2.1.2.1 ++ (littleEndian 4 own.2.1 ++ digestBytes (shown.2.1.2.2 own.2.1).2.1) } fun client => { shown.2.1.1 with client }).getD · noFiles), ())
  asks _ _ _ := some ()
  part _ _ _ below := .done (below.map fun part => (part.1, part.2.1), ())
end

namespace Pair
variable (S : Pair)
def widest : ℕ := max S.longest S.guard.longest
/-- The sizes that the error of zero knowledge reads, and the number of trees with salts. -/
def sizes : ProverSizes := ⟨2 * S.widest + 1, 4 * S.widest + 2, S.widest, S.slots, S.proverSizes.start + S.guard.proverSizes.start + S.index.counts.sum, S.proverSizes.batch⟩
def forest : ℕ := S.widest + S.slots + 2
/-- These attempts have proofs of work of at most so many bits. -/
def toils (second : Bool) (bits : ℕ) : Bool := (∀ b, (S.side b).works false ((S.side b).offline second).moves bits) ∧ ∀ q ∈ S.draws second, q.1 ≤ bits
end Pair

namespace PairPlans
variable (S : Pair) (H : PairPlans)
def shut (k : ℕ) : Bool := H.shutBy S.toPrograms (S.final false) k
def hidden : ℕ := Nat.findGreatest (shut S H ·) 8
end PairPlans
open Classical in
/-- The chance of guessing a part of a leaf without salt. -/
noncomputable def Guarded.guess {p : ℕ} [Big p] (S : Guarded p) (H : PairPlans) : ℝ≥0∞ := if S.cards = [] then 0 else if S.Away then 1 / p ^ H.hidden S.toPair else 1

namespace Guarded
variable {p : ℕ} [Big p] (S : Guarded p) (H : PairPlans) (W : S.Witnesses)
abbrev bareKinds : ServiceTypes := bitCheckTypes Unit Unit Unit S.safe.Weights
abbrev bitCheckKinds : ServiceTypes := bitCheckTypes S.Mode S.model.Weights (S.Both H × Salts) S.safe.Weights
def even (T proof safeguard first) : (S.customs H W T proof safeguard first false).honest.Draws :=
  ⟨CodeToy.uniform (S.Both H), fun _ => CodeToy.uniform (S.Reel H), CodeToy.map_uniform _, fun _ => CodeToy.map_uniform _⟩
def staff : Iop.Provers (T := S.bitCheckKinds H) S.bitChecked S.Secrets fun _ => S.Reel H × Salts := saltedProvers (S.workers H W S.bareKinds id id false)
def lots : Iop.Draws (S.bitCheckKinds H) fun _ => S.Reel H × Salts :=
  saltedDraws (T := S.honestKinds H S.bareKinds id) S.forest (2 ^ 35) (CodeToy.uniform _) (fun _ => CodeToy.uniform _) ⟨fun _ => trivial, fun _ _ => trivial⟩
def terms (batches queries bitChecks : ℕ) : ServiceClaims (S.bitCheckKinds H) where
  relation mode w := S.relation w mode
  variants _ prompt := [prompt]
  ClaimChoice := Unit
  claimChoice _ := ()
  claimed _ _ _ := id
  InBatch _ file package := package.batch = file
  IsReceipt proof := proof.client.length = 100 ∧ proof = { noFiles with client := proof.client }
  limits := ⟨W.admits, batches, queries, bitChecks⟩
  ClientLeak := List Bool × List ℕ
  clientLeak _ w batch := (S.leak w batch).map fun told => (told.1, ())
def papers : OtherFiles (Iop.laidOut (T := S.bitCheckKinds H) S.bitChecked S.laid (S.staff H W) (S.lots H)) fun _ => S.Reel H × Salts := bitCheckFiles _ _ rfl fun _ _ => rfl
def bitChecking : BitChecking ((S.staff H W).laidOut (T := S.bitCheckKinds H) S.bitChecked S.laid (S.lots H)) (S.papers H W) where
  safeguard := id
  IsRight mode w s := S.IsRight mode w.1 s.1
  safeguardCommitment files := (files.headD noFiles).safeguardCommitment
  slots := S.slots
  bitCheckAsk := ()
  bitCheckIn := bitCheckOf
  LeakAtBatch := List Bool × List ℕ
  LeakAtAsk := List ℕ
  leakWithBits s w := S.tells W (w, s)
  hasSafeguard := rfl
  holds := by rintro _ _ _ _ ⟨⟩; rfl
  readBack _ _ _ := rfl
/-- **The bit-checked service.** -/
def bitCheckedService (batches queries bitChecks : ℕ) : BitCheckedProofService :=
  Iop.compileBitChecked (T := S.bitCheckKinds H) S.bitChecked S.laid (S.staff H W) (S.lots H) (fun _ _ _ => none) (S.terms H W batches queries bitChecks) (S.papers H W) (S.bitChecking H W)
variable (first : S.Mode)
def manners : Iop.Hiding (S.staff H W) ℕ := saltedLaws (S.customs H W S.bareKinds id id first false) (S.even H W S.bareKinds id id first) S.forest (2 ^ 35)
def evenly : (S.manners H W first).honest.Draws := saltedUniform (S.customs H W S.bareKinds id id first false) (S.even H W S.bareKinds id id first) S.forest (2 ^ 35)
abbrev kernel := ((S.manners H W first).laidOut S.laid (S.lots H) (S.evenly H W first)).honest
/-- **The simulators**: the compiler's, at the blank secrets, with packages, receipts and bit checks; the clients' is told no verdict. -/
def forBits : ServiceSimulator ((S.bitCheckKinds H).interface ()) (List Bool × List ℕ) (List ℕ) :=
  ServiceSimulator.extend (I := proofsOnly S.Mode (List ProofFiles) ℕ) ((S.kernel H W first).simulator.showing id) (reporting S.Mode ℕ)
def simulators (batches queries bitChecks : ℕ) : (S.bitCheckedService H W batches queries bitChecks).Simulators :=
  ⟨fun _ => (S.forBits H W first).toldThrough (fun _ => id) fun _ => [], fun _ => S.forBits H W first⟩
def extractors (batches queries bitChecks : ℕ) : (S.bitCheckedService H W batches queries bitChecks).Extractors :=
  ⟨Iop.Family.extractor (T := S.bitCheckKinds H) S.bitChecked S.laid, Iop.Family.safeguardExtractor (T := S.bitCheckKinds H) S.bitChecked S.laid⟩
def leakError (ε : ℝ≥0∞) (batches queries : ℕ) : ℝ≥0∞ := Compiler.hidingError ⟨H.opens, H.serves, H.spare, ε, S.guess H⟩ S.toPair.sizes 1 batches queries
end Guarded
end KL
