-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Batch.Online
import Proofs.Batch.Opens
import Proofs.Plans.Tape
import Proofs.Writer.Main

/-! From committers and online provers that agree to `Realizes`, for a kernel's committers and any batches. -/

noncomputable section
namespace Proofs.Batch
open Statements Proofs.Prover Proofs.Writer HashCore.F128
open Top (tapeOf)
open FlashProve.Compiler.CodeToy (uniform)

/-- An online prover of the page is the implementation's `entry` and `attempt`, which `verifier` accepts. -/
structure Runs (trees slots : ℕ) (texts : Texts) (online : OnlineProver) {Outcome : Type}
    (Indexed : List Bytes → Bytes → Bytes → Prop) (copies : List Bytes → FlashProve.Iop.Words ℕ)
    (verifier : List Bytes → Bytes → Bytes → Bool → FlashProve.Iop.Verifier ℕ Outcome)
    (entry : ℕ → FlashProve.Compiler.Sealed) (attempt : List Bytes → Bytes → Bytes → Bool → FlashProve.Iop.Prover ℕ Outcome) : Prop where
  entry : ∀ slot < slots, entry slot = ⟨(online.masks [] slot).1, List.replicate 20 0,
    (online.masks [] slot).2, (texts.getD slot ([], [])).1, (texts.getD slot ([], [])).2⟩
  plays : ∀ s second a b, Plays trees (online.prover second s a b []) (attempt s a b second)
  accepts : ∀ s a b, Indexed s a b → ∀ second : Bool, (verifier s a b second).Accepts (¬second) (fun _ _ => True) (attempt s a b second) (copies s)

theorem runs_with {gd : List Bytes → Arrays Scalar} {sh : List Bytes → (List ℕ → Scalar) → Prop} {Φ : Parameters} {p : Φ.BatchLayout} {S : KL.Guarded p128} {mode : S.Mode} {plan : ProverProgram} {H : KL.PairPlans}
    (D : Describes Φ p S mode) (plain : Φ.index = none) (steers : Steers plan S H) (r : ∀ s, Ready (atWith S s (gd s) (sh s)) H)
    (W : ∀ s, (atWith S s (gd s) (sh s)).Witnesses) (x : ∀ s, (atWith S s (gd s) (sh s)).Secrets) (requests) (zero : ∀ s, (W s).model.branch (x s).1 = 0)
    (ruled : 0 < S.batch.rules.length) (met : ∀ s, (atWith S s (gd s) (sh s)).Met H (W s) (x s) mode requests) (t : S.Reel H)
    {Valid : List Token → List Token → Prop} {verdictAt : ℕ → ℕ}
    (valid : ∀ s, ∀ text ∈ KL.System.texts requests, Valid text.1 text.2 ↔ S.relation (x s).1 mode text.1 text.2) (empty : ¬Valid [] [])
    (verdicts : ∀ s, ∀ slot < S.slots, verdictAt slot = (W s).verdict mode (x s) (KL.System.texts requests) slot)
    {format M ρ} (drawn : S.Both H) (c : ∀ s, Copies format M ρ s (atWith S s (gd s) (sh s)) H (x s).1.1 (x s).2.1 drawn)
    {tables : List Bytes → Arrays Scalar} (same : ∀ s, tables s = (atWith S s (gd s) (sh s)).tables (W s) mode (x s) (KL.System.texts requests))
    {trees} (enough : Enough S.toPair trees) :
    Runs trees S.slots (KL.System.texts requests) (onlineOf Φ plan p format M tables Valid verdictAt ρ (tapeOf t) (KL.System.texts requests))
      (fun s => (atWith S s (gd s) (sh s)).Indexed H (x s) drawn) (fun s => (atWith S s (gd s) (sh s)).copies H (x s) drawn)
      (fun s a b second => (S.at s).proofBatch mode (FlashProve.Iop.isSecond [0, second.toUInt8]) a b)
      ((atWith S [] (gd []) (sh [])).entry H (W []) mode (x []) t (KL.System.texts requests))
      fun s a b second => (atWith S s (gd s) (sh s)).attemptBoth H (W s) false mode (x s) drawn t (KL.System.texts requests) a b second where
  entry _ lt := entry_eq D steers (r []) (zero []) ruled (met []) t _ lt
  plays s second a b := by
    refine plays_kernel (prover_eq D plain steers (r s) (zero s) ruled (met s) t (fun slot => ?_) (verdicts s) (c s) (same s) second a b)
      (enough.symm.imp_left fun k => (k.2.2 second).1)
    rw [List.getD_eq_getElem?_getD]
    cases e : (KL.System.texts requests)[slot]? with
    | none => exact iff_of_false empty fun rel => absurd rfl (of_decide_eq_true rel.2.1).1
    | some text => exact valid s text (List.mem_of_getElem? e)
  accepts s a b ind second := by
    rw [show FlashProve.Iop.isSecond [0, second.toUInt8] = second by cases second <;> rfl]
    exact accepts_mono (fun _ _ _ => trivial) _ _ _ ((r s).accepts (zero s ▸ ruled) (met s) ind t second)

theorem runs_kernel {Φ : Parameters} {p : Φ.BatchLayout} {S : KL.Guarded p128} {mode : S.Mode} {plan : ProverProgram} {H : KL.PairPlans}
    (D : Describes Φ p S mode) (plain : Φ.index = none) (steers : Steers plan S H) (r : ∀ s, Ready (S.at s) H)
    (W : ∀ s, (S.at s).Witnesses) (x : ∀ s, (S.at s).Secrets) (requests) (zero : ∀ s, (W s).model.branch (x s).1 = 0)
    (ruled : 0 < S.batch.rules.length) (met : ∀ s, (S.at s).Met H (W s) (x s) mode requests) (t : S.Reel H)
    {Valid : List Token → List Token → Prop} {verdictAt : ℕ → ℕ}
    (valid : ∀ s, ∀ text ∈ KL.System.texts requests, Valid text.1 text.2 ↔ S.relation (x s).1 mode text.1 text.2) (empty : ¬Valid [] [])
    (verdicts : ∀ s, ∀ slot < S.slots, verdictAt slot = (W s).verdict mode (x s) (KL.System.texts requests) slot)
    {format M ρ} (drawn : S.Both H) (c : ∀ s, Copies format M ρ s (S.at s) H (x s).1.1 (x s).2.1 drawn)
    {tables : List Bytes → Arrays Scalar} (same : ∀ s, tables s = (S.at s).tables (W s) mode (x s) (KL.System.texts requests))
    {trees} (enough : Enough S.toPair trees) :
    Runs trees S.slots (KL.System.texts requests) (onlineOf Φ plan p format M tables Valid verdictAt ρ (tapeOf t) (KL.System.texts requests))
      (fun s => (S.at s).Indexed H (x s) drawn) (fun s => (S.at s).copies H (x s) drawn)
      (fun s a b second => (S.at s).proofBatch mode (FlashProve.Iop.isSecond [0, second.toUInt8]) a b)
      ((S.at []).entry H (W []) mode (x []) t (KL.System.texts requests))
      fun s a b second => (S.at s).attemptBoth H (W s) false mode (x s) drawn t (KL.System.texts requests) a b second :=
  runs_with (gd := fun s => (S.at s).guardData) (sh := fun s => (S.at s).Shaped) D plain steers r W x requests zero ruled met t valid empty verdicts drawn c same enough

variable {P : HolographicProtocol} (HP : HonestProvers P) (secrets : P.Secrets)
  (S : KL.Spun p128) (H : KL.PairPlans) (W : S.Witnesses) (x : S.Secrets) (trees : ℕ)
  (tape : S.Both H → HP.Tape) (reel : S.Reel H → HP.BatchTape) (link : S.Both H → HP.LinkTape) (L : KL.PairLinks)

/-- The page's tapes and first committers are the kernel's. -/
structure Hands : Prop where
  begins : Begins S H W
  sample : ∀ hash, HP.sampleTape.run hash = (PMF.uniformOfFintype _).map tape
  sampleBatch : ∀ hash p, (HP.sampleBatchTape p).run hash = (PMF.uniformOfFintype _).map reel
  model : ∀ drawn s, Commits trees P.weights secrets.1 (HP.committers secrets (tape drawn) none).1 (modelProver S H W x drawn) s
  guard : ∀ drawn s, Commits trees P.safeguard secrets.2 (HP.committers secrets (tape drawn) none).2 (S.guardProver H W x drawn.2) s

/-- The page's committers at a renewal are the kernel's. -/
structure LinkHands : Prop where
  begins : Begins S.atLink (S.after H L) (W.atLink S)
  sample : ∀ hash, HP.sampleLinkTape.run hash = (PMF.uniformOfFintype _).map link
  model : ∀ drawn fresh s, Commits trees P.weights secrets.1 (HP.committers secrets (tape drawn) (some (link fresh))).1
    (linked (modelProver S H W x drawn) (S.linkers H W L x drawn fresh).1) s
  guard : ∀ drawn fresh s, Commits trees P.safeguard secrets.2 (HP.committers secrets (tape drawn) (some (link fresh))).2
    (linked (S.guardProver H W x drawn.2) (S.linkers H W L x drawn fresh).2) s

variable {Mode : Type} (batch : Mode → FlashProve.Iop.Online ℕ ℕ) (laid : Mode → FlashProve.Iop.OnlineLayout FlashProve.Compiler.ProofFiles)

abbrev sourceOf : Source (KL.bitCheckTypes Mode S.model.Weights (S.Both H) S.Bare) :=
  ⟨S.Bare, S.index.counts.sum, S.model.scheme, S.indexScheme, batch, ⟨S.index.pieces, S.model.schemeLayout, S.guardLayout, laid⟩⟩

variable (entry : ∀ m : Mode, S.Secrets → S.Reel H → Texts → ℕ → FlashProve.Compiler.Sealed)
  (attempt : ∀ m : Mode, S.Secrets → S.Both H → S.Reel H → Texts → List Bytes → Bytes → Bytes → Bool → FlashProve.Iop.Prover ℕ (batch m).Outcome)

/-- `Spun.workers` and `Troupe.workers` have this form. -/
def workersOf : FlashProve.Iop.Provers (T := KL.bitCheckTypes Mode S.model.Weights (S.Both H) S.Bare) (sourceOf S H batch laid).family
    S.Secrets fun _ => S.Reel H where
  secrets provider w := (w, provider)
  randomness drawn := S.model.tailOf _ drawn.1 0
  committers x drawn := ⟨modelProver S H W x drawn, fun _ h => Option.some.inj h ▸ S.guardProver H W x drawn.2⟩
  holds _ _ _ := ⟨rfl, rfl⟩
  prover m x drawn t texts := ⟨1, entry m x t texts, fun s data data' second => ([0, second.toUInt8], attempt m x drawn t texts s data.1 data'.1 second)⟩
  slot _ i := i

variable (μ : P.BatchLayout → Mode) (Good : P.BatchLayout → Texts → Prop)

/-- At these tapes of the page, its online provers are the implementation's at `drawn`. -/
def Batches (ρ : HP.Tape) (ρ' : Option HP.LinkTape) (drawn : S.Both H) : Prop := ∀ p texts, Good p texts → ∀ t,
  Runs trees (batch (μ p)).slots texts (HP.onlineProver p secrets ρ ρ' (reel t) texts)
    (fun s => (S.at s).Indexed H (W.load s x) drawn) (fun s => (S.at s).copies H (W.load s x) drawn)
    (fun s a b second => (batch (μ p)).online s [0, second.toUInt8] (a, []) (b, [])) (entry (μ p) x t texts) (attempt (μ p) x drawn t texts)

variable {HP secrets S H W x trees tape reel link L batch laid entry attempt μ Good}

theorem follows_of {ρ ρ' a b drawn} (opens : Opens S H W x (Option.isSome ρ') a b drawn)
    (sampleBatch : ∀ hash p, (HP.sampleBatchTape p).run hash = (PMF.uniformOfFintype _).map reel)
    (model : ∀ s, Commits trees P.weights secrets.1 (HP.committers secrets ρ ρ').1 a s)
    (guard : ∀ s, Commits trees P.safeguard secrets.2 (HP.committers secrets ρ ρ').2 b s)
    (runs : Batches HP secrets S H W x trees reel batch entry attempt μ Good ρ ρ' drawn) :
    (sourceOf S H batch laid).Follows HP secrets μ Good trees (fun _ => uniform (S.Reel H)) ρ ρ' a b
      fun m => (workersOf S H W batch laid entry attempt).prover m x drawn where
  work := opens.work
  model s _ := model s
  guard s _ := guard s
  accepts s _ := ⟨⟨fun _ _ => True, opens.model s _ fun _ _ => trivial⟩, fun _ _ => True, opens.guard s _ fun _ _ => trivial⟩
  batch hash p texts good := by
    refine .of_map_left reel (by rw [sampleBatch, Plans.run_uniform]) fun t _ => ?_
    have k := runs p texts good t
    exact ⟨rfl, k.entry, fun _ _ _ _ => rfl, fun s _ second a b _ _ => k.plays s second a b,
      fun s _ => opens.model s _ fun i hi => opens.guard s _ fun j hj => k.accepts s i j ⟨hi, hj⟩⟩

variable (hands : Hands HP secrets S H W x trees tape reel)
  (runs : ∀ drawn, Batches HP secrets S H W x trees reel batch entry attempt μ Good (tape drawn) none drawn)
include hands runs

theorem Hands.first (hash) : Coupled ((sourceOf S H batch laid).FollowsFirst HP secrets μ Good trees (fun _ => uniform (S.Reel H))
    (workersOf S H W batch laid entry attempt) x) (HP.sampleTape.run hash) ((uniform (S.Both H)).run (ruledHash hash)) :=
  .of_map_left tape (by rw [hands.sample, Plans.run_uniform]) fun drawn _ =>
    follows_of (ρ' := none) (hands.begins.opens x drawn) hands.sampleBatch (hands.model drawn) (hands.guard drawn) (runs drawn)

theorem Hands.links (more : LinkHands HP secrets S H W x trees tape link L)
    (runs' : ∀ drawn fresh, Batches HP secrets S H W x trees reel batch entry attempt μ Good (tape drawn) (some (link fresh)) (S.renewBoth H drawn fresh))
    (hash) : Coupled (fun ρ r =>
      (sourceOf S H batch laid).FollowsFirst HP secrets μ Good trees (fun _ => uniform (S.Reel H)) (workersOf S H W batch laid entry attempt) x ρ r ∧
      Coupled (fun ρ' fresh => (sourceOf S H batch laid).FollowsLink HP secrets μ Good trees (fun _ => uniform (S.Reel H))
          (workersOf S H W batch laid entry attempt) x ρ ρ' r (S.linkers H W L x r fresh) (S.renewBoth H r fresh))
        (HP.sampleLinkTape.run hash) ((uniform (S.Both H)).run (ruledHash hash)))
      (HP.sampleTape.run hash) ((uniform (S.Both H)).run (ruledHash hash)) :=
  .of_map_left tape (by rw [hands.sample, Plans.run_uniform]) fun drawn _ =>
    ⟨follows_of (ρ' := none) (hands.begins.opens x drawn) hands.sampleBatch (hands.model drawn) (hands.guard drawn) (runs drawn),
      .of_map_left link (by rw [more.sample, Plans.run_uniform]) fun fresh _ =>
        follows_of (ρ' := some _) (more.begins.opens_link x drawn fresh) hands.sampleBatch (more.model drawn fresh) (more.guard drawn fresh) (runs' drawn fresh)⟩

omit hands runs in
theorem pieces_length (S : KL.Spun p128) : S.index.pieces.length = S.index.counts.sum := by
  simp [KL.Index.pieces, KL.Index.counts]

omit hands runs in
theorem fits_of (some : Nonempty P.BatchLayout)
    (same : ∀ p, P.Matches p (((sourceOf S H batch laid).iop (μ p)).laidOutWithLinks ((sourceOf S H batch laid).laid (μ p))))
    (work : ∀ p options j, ((laid (μ p)).online options).work j ≤ 32)
    (room : trees = 2 ^ 26 ∨ (2 ≤ trees ∧ trees ≤ 2 ^ 26) ∧ ∀ p, P.maxBatchSize p ≤ trees) : (sourceOf S H batch laid).Fits P μ trees :=
  ⟨some, same, pieces_length S, work, by omega, by omega, fun p => room.symm.imp_left (·.2 p)⟩

end Proofs.Batch
