-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IndexProver.lean: the honest side at a public string: the provers of KL/GuardProver, with an index behind the safeguard's rows. -/
import KL.Index
import KL.GuardService
import KL.Bytes
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference CodeToy.Argument
open scoped ENNReal NNRat Classical
/-- A system, read with its string. -/
abbrev Spun (p : ℕ) [Big p] := Guarded p
namespace Spun
variable {p : ℕ} [Big p] (S : Spun p)
abbrev Secrets : Type := S.model.Weights × S.Bare
/-- The honest side of both commitments, any index that meets its claims, the batch's tables, the batches that are taken, and the verdicts. -/
structure Witnesses where
  model : Witness S.model
  safe : ∀ string, Witness (S.at string).safe
  index : List Bytes → S.Secrets → List ℕ → ZMod p
  carries : ∀ string x, (S.at string).Shaped (S.full x.2.1 (index string x))
  blank : S.Bare
  batch : List Bytes → S.Mode → S.Secrets → Texts → Leaves (ZMod p)
  admits : S.Mode → List ClientRequest → Prop
  verdict : S.Mode → S.Secrets → Texts → ℕ → ℕ
variable {S} in
/-- All that is committed at a string, and the witnesses there. -/
def Witnesses.load (W : S.Witnesses) (string) (x : S.Secrets) : (S.at string).Secrets := (x.1, ⟨_, clip_clip _ _, W.carries string x⟩)
variable {S} in
def Witnesses.at (W : S.Witnesses) (string) (x : S.Secrets) : (S.at string).Witnesses := ⟨W.model, W.safe string, fun mode _ => W.batch string mode x, W.admits, fun mode _ => W.verdict mode x⟩
variable (H : PairPlans) (W : S.Witnesses)
/-- **The third debt**, at every string. -/
def Meets : Prop := S.model.Total (S.plansOf H false) W.model ∧ (∀ string, (S.at string).safe.Total (S.plansOf H true) (W.safe string)) ∧
  ∀ string x mode requests, W.admits mode requests ∨ requests = [] → (S.at string).Met H (W.at string x) (W.load string x) mode requests
def Settled : Prop := ∀ string, (S.at string).Settled ∧ (S.at string).Fed
def Rights : Prop := (∀ string, (S.at string).Rights) ∧ S.Blind
/-- Masks don't read the string. -/
def entry (mode : S.Mode) (x : S.Secrets) := (S.at []).entry H (W.at [] x) mode (W.load [] x)

section
variable (T : ServiceTypes) (proof : T.Package → ProofFiles) (safeguard : T.Provider → S.Bare)
def guardProver (x : S.Secrets) (drawn : S.safe.Drawn (S.plansOf H true)) : S.indexScheme.Prover :=
  ⟨x.2, (S.safe.tailOf _ drawn 0, (W.index · x)), fun string _ => column S.safe.rows (S.safe.wordOf (S.safe.tailOf _ drawn 1) (W.load string x).2.1),
    fun string => (S.at string).safe.attemptOnce _ (W.safe string) false (W.load string x).2 drawn⟩
def workers : Iop.Provers (T := S.honestKinds H T proof) S.strings S.Secrets fun _ => S.Reel H where
  secrets provider w := (w, safeguard provider)
  randomness drawn := S.model.tailOf _ drawn.1 0
  committers x drawn := ⟨⟨x.1, S.model.tailOf _ drawn.1 0, fun _ _ => column S.model.rows (S.model.wordOf (S.model.tailOf _ drawn.1 1) x.1.1),
    fun _ => S.model.attemptOnce _ W.model false x.1 drawn.1⟩, fun _ h => Option.some.inj h ▸ S.guardProver H W x drawn.2⟩
  holds _ _ _ := ⟨rfl, rfl⟩
  prover mode x drawn tape texts := ⟨1, S.entry H W mode x tape texts, fun string data data' second =>
    ([0, second.toUInt8], (S.at string).attemptBoth H (W.at string x) false mode (W.load string x) drawn tape texts data.1 data'.1 second)⟩
  slot _ i := i
def reports (x : S.Secrets) (mode : S.Mode) (requests : List ClientRequest) : List ℕ := (List.range S.slots).map (W.verdict mode x (System.texts requests))
def customs (first : S.Mode) : Iop.Hiding (S.workers H W T proof safeguard) ℕ where
  sample := PMF.uniformOfFintype (S.Both H)
  tape _ := PMF.uniformOfFintype (S.Reel H)
  first := first
  relation x := S.relation x.1
  reports x mode requests _ := S.reports W x mode requests
  verdictOf := some
  Valid _ := True
  blank := (W.model.blank, W.blank)
  masks mode outcome slot prompt output := (S.input mode slot prompt output).map fun mine => (S.unsealed H outcome mine, List.replicate 20 0)
  verdictMasks mode outcome slot verdict := S.unsealed H outcome (S.reading mode slot (verdict.getD 0))
/-- Colluding clients are told as without a safeguard, the bit check the verdicts. -/
def tells (x : S.Secrets) (batch : Batch S.Mode) : PMF (BatchLeak ℕ) := let corrupted := batch.members.zipIdx.filter (·.1.2)
  PMF.pure ((corrupted.map fun member => decide (S.relation x.1 batch.mode member.1.1.prompt member.1.1.output), corrupted.map (·.2)),
    S.reports W x batch.mode (batch.members.map (·.1)))
/-- First attempts are dropped with chance at most ε, at every string. -/
def Seldom (first : S.Mode) (ε : ℝ≥0∞) : Prop := let honest := (S.customs H W T proof safeguard first).honest
  (∀ x string coins, ∑' drawn, honest.sample drawn * ((honest.held first x string coins drawn).map (·.attempt.dropped)).sum ≤ ε) ∧
  ∀ before : Iop.Before _ _, W.admits before.batch.mode (before.batch.members.map (·.1)) ∨ before.batch.members = [] →
    ∑' tape, honest.tape before.batch.mode tape * (honest.attempt before tape).2.dropped ≤ ε
end

/-! ## The service. A provider is its safeguard. -/
abbrev bareKinds : ServiceTypes := bitCheckTypes Unit Unit Unit S.Bare
abbrev bitCheckKinds : ServiceTypes := bitCheckTypes S.Mode S.model.Weights (S.Both H × Salts) S.Bare
def even (T proof safeguard first) : (S.customs H W T proof safeguard first).honest.Draws :=
  ⟨CodeToy.uniform (S.Both H), fun _ => CodeToy.uniform (S.Reel H), CodeToy.map_uniform _, fun _ => CodeToy.map_uniform _⟩
def staff : Iop.Provers (T := S.bitCheckKinds H) S.strings S.Secrets fun _ => S.Reel H × Salts := saltedProvers (S.workers H W S.bareKinds id id)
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
def papers : OtherFiles (Iop.laidOut (T := S.bitCheckKinds H) S.strings S.spun (S.staff H W) (S.lots H)) fun _ => S.Reel H × Salts := bitCheckFiles _ _ rfl fun _ _ => rfl
def bitChecking : BitChecking ((S.staff H W).laidOut (T := S.bitCheckKinds H) S.strings S.spun (S.lots H)) (S.papers H W) where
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
  Iop.compileBitChecked (T := S.bitCheckKinds H) S.strings S.spun (S.staff H W) (S.lots H) (fun _ _ _ => none) (S.terms H W batches queries bitChecks) (S.papers H W) (S.bitChecking H W)
variable (first : S.Mode)
def manners : Iop.Hiding (S.staff H W) ℕ := saltedLaws (S.customs H W S.bareKinds id id first) (S.even H W S.bareKinds id id first) S.forest (2 ^ 35)
def evenly : (S.manners H W first).honest.Draws := saltedUniform (S.customs H W S.bareKinds id id first) (S.even H W S.bareKinds id id first) S.forest (2 ^ 35)
abbrev kernel := ((S.manners H W first).laidOut S.spun (S.lots H) (S.evenly H W first)).honest
/-- **The simulators**: the compiler's, at the blank secrets, with packages, receipts and bit checks; the clients' is told no verdict. -/
def forBits : ServiceSimulator ((S.bitCheckKinds H).interface ()) (List Bool × List ℕ) (List ℕ) :=
  ServiceSimulator.extend (I := proofsOnly S.Mode (List ProofFiles) ℕ) ((S.kernel H W first).simulator.showing id) (reporting S.Mode ℕ)
def simulators (batches queries bitChecks : ℕ) : (S.bitCheckedService H W batches queries bitChecks).Simulators :=
  ⟨fun _ => (S.forBits H W first).toldThrough (fun _ => id) fun _ => [], fun _ => S.forBits H W first⟩
def extractors (batches queries bitChecks : ℕ) : (S.bitCheckedService H W batches queries bitChecks).Extractors :=
  ⟨Iop.Family.extractor (T := S.bitCheckKinds H) S.strings S.spun, Iop.Family.safeguardExtractor (T := S.bitCheckKinds H) S.strings S.spun⟩
end Spun
end KL
