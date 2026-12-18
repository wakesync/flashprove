-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Keys.lean: one copy of the weights under the keys of several safeguards, as one service; what hiding asks; the simulator. Definitions. -/
import KL.Kits
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Kits
open RandomizedOracleAlgorithm (each)
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
abbrev Texts : Type := List (List Token × List Token)
abbrev Data : Type := Bytes × Bytes

/-! ## One commitment -/
/-- A commitment with its honest side, without salts. It reads no string. Fit says which index and values a release may give. -/
structure Store where
  (Secret Root Drawn : Type)
  part : Committed ℕ Secret
  draw : RA Drawn
  committer : Root → Drawn → part.Prover
  blank : Root
  Fit : Root → Drawn → Data → Prop
namespace Store
variable (A : Store) (trees leaves : ℕ)
abbrev stock : Stock := ⟨ℕ, A.Secret, A.Root, A.Drawn, A.part, A.draw, trees, leaves, A.committer, A.blank⟩
/-- The copy that batches open, without salts. -/
def copy (x : A.Root) (d : A.Drawn) : ℕ × TreeShape × Leaves := (A.part.copy.1, A.part.copy.2, (A.committer x d).copy [] 1)
abbrev Made : Type := (A.Drawn × Salts) × Release ℕ
def release (x : A.Root) (d : A.Drawn × Salts) : DA (Release ℕ) := A.part.salted.release [] ((A.committer x d.1).salted d.2)
def make (x : A.Root) : RA A.Made := (withSalts A.draw trees leaves 32).bind fun d => (A.release x d).asExperimentStep.bind fun a => .done (d, a)
structure Good (room : ℕ) (abort : ℝ≥0∞) (once : ProverSizes) where
  stock : (A.stock trees leaves).Good room abort once
  /-- Its proofs begin under other labels than batches, and hash no leaf as a seal's. -/
  labels : ∀ l ∈ [A.part.label, A.part.sampleLabel], Ride.Fit l ∧ l ≠ "batch"
  off : Off A.part.anchor.2 ∧ Off A.part.copy.2 ∧ A.part.sealTree = 0 ∧ ∀ x d s a b second, Aside ((A.committer x d).attempts s a b second).2
  fits : ∀ x d a b second, ((A.committer x d).attempts [] a b second).1.length = 2 ∧ ((A.committer x d).attempts [] a b second).2.Always fun r => A.Fit x d (r.1.1, r.1.2 1) ∧ r.1.1.length = A.part.indexLength ∧ (r.1.2 1).length = A.part.valuesLength
end Store
/-- Index and values, from the files. -/
def dataIn (n : ℕ) (p : Posted) : Data := ((p.2.1.drop 66).take n, p.2.2.drop 36)
def posted (a : Release ℕ) : Posted := (a.commitment, a.weightsFile, a.namesFile 1)

/-! ## Programs of batches -/
/-- Programs and their honest prover, without salts. X holds the secrets, D the draws of the commitments. Q gives first bytes, slots, prompts and outcomes. -/
structure Desk (X D V Report : Type) where
  Mode : Type
  Tape : Mode → Type
  Q : Mode → Protocol Unit Unit V
  rounds : ∀ m, List Bytes → Bytes → Data → Data → Rounds ℕ (Q m).Outcome
  tape : ∀ m, RA (Tape m)
  seat : ∀ m, X → Tape m → Texts → ℕ → Seat
  attempts : ∀ m, X → D → Tape m → Texts → List Bytes → Data → Data → Attempts ℕ (Q m).Outcome
  slot : Mode → ℕ → ℕ
  relation : X → Mode → List Token → List Token → Prop
  reports : X → Mode → List ClientRequest → List Report
  masks : ∀ m, (Q m).Outcome → ℕ → List Token → List Token → Option (Bytes × Bytes)
  verdictMasks : ∀ m, (Q m).Outcome → ℕ → Option V → Bytes
  admits : Mode → List ClientRequest → Prop
/-- At all coins, and whether or not a search finds its number, the strategy makes the moves that the rounds read, and ends in their result. -/
def Tracks {α : Type} : Strategy ℕ (α × Bool) → Rounds ℕ α → Oracles ℕ → Prop
  | .done result, U, _ => U = .accept result.1
  | .message bytes next, U, given => ∃ rest, U = .message bytes.length rest ∧ Tracks next (rest bytes) given
  | .oracle name shape leaves next, U, given => ∃ rest, U = .oracle name shape rest ∧ given.lookup name = none ∧ Tracks next rest ((name, shape, leaves) :: given)
  | .coins count next, U, given => ∃ rest, U = .coins count rest ∧ ∀ coins, Coins count coins → Tracks (next coins) (rest coins) given
  | .draw cells next, U, given => ∃ rest, U = .draw cells rest ∧ ∀ coins, Coins cells.length coins → Tracks (next coins) (rest coins) given
  | .answer names places marked next, U, given => ∃ rest, ∃ opened : List (TreeShape × Leaves), U = .query names places marked rest ∧ names.map (given.lookup ·) = opened.map some ∧
      (∀ o ∈ opened, ∀ place ∈ places, place < o.1.leaves ∧ (o.2 place).2.length = o.1.leafLength) ∧ Tracks next (rest (opened.map fun o => places.map fun place => (o.2 place).2)) given
  | .work bits next, U, given => ∃ rest, U = .work bits rest ∧ bits ≤ 55 ∧ ∀ found, Tracks (next found) rest given
/-- The hash queries for states, coins and tests of work, on every path. -/
def Costs {α : Type} : Rounds ℕ α → ℕ → Prop
  | .accept _, _ | .reject, _ => True
  | .message _ next, q => ∀ x, Costs (next x) q
  | .oracle _ _ next, q => 2 ≤ q ∧ Costs next (q - 2)
  | .coins count next, q => count + 1 ≤ q ∧ ∀ x, Costs (next x) (q - (count + 1))
  | .draw cells next, q => cells.length + 3 ≤ q ∧ ∀ x, Costs (next x) (q - (cells.length + 3))
  | .query _ _ _ next, q => 2 ≤ q ∧ ∀ x, Costs (next x) (q - 2)
  | .work _ next, q => 4 ≤ q ∧ Costs next (q - 4)
namespace Desk
variable {X D V Report : Type} (B : Desk X D V Report) (verdictOf : Report → Option V)
def texts (requests : List ClientRequest) : Texts := requests.map fun r => (r.prompt, r.output)
def told (x : X) (b : Batch B.Mode) : BatchLeak Report := let corrupted := b.members.zipIdx.filter (·.1.2)
  ((corrupted.map fun u => B.relation x b.mode u.1.1.prompt u.1.1.output, corrupted.map fun u => B.slot b.mode u.2), B.reports x b.mode (b.members.map (·.1)))
abbrev prover {W G : Type} (pieces : List Bytes) (a : Committed ℕ W) (g : Committed ℕ G) (m : B.Mode) (x : X) (d : D) (t : B.Tape m) (l : Texts) : (on (B.Q m) (B.rounds m) pieces a g).Prover :=
  ⟨1, zeros, B.seat m x t l, B.attempts m x d t l⟩
/-- All that is fixed before a batch's tape is drawn. -/
structure Before where
  x : X
  d : D
  string : List Bytes
  (a b : Data)
  batch : Batch B.Mode
variable {B} (copies : X → D → Oracles ℕ) (v : B.Before) (t : B.Tape v.batch.mode)
def Before.attempt (second : Bool) := B.attempts v.batch.mode v.x v.d t (texts (v.batch.members.map (·.1))) v.string v.a v.b second
def Before.play (τ : Tosses) := (v.attempt t false).2.play τ (copies v.x v.d) [] []
def Before.view (τ : Tosses) := ((v.attempt t false).1, (v.play copies t τ).moves, (v.play copies t τ).result.1)
/-- As Honest.MasksFollow. -/
def Before.Masked (outcome : (B.Q v.batch.mode).Outcome) : Prop := let m := v.batch.mode; let seat := B.seat m v.x t (texts (v.batch.members.map (·.1)))
  (∀ u ∈ v.batch.members.zipIdx, let r := u.1.1; let slot := B.slot m u.2
    slot < (B.Q m).slots ∧ (∀ other < u.2, B.slot m other ≠ slot) ∧ (B.relation v.x m r.prompt r.output →
      (seat slot).prompt = r.prompt ∧ (seat slot).output = r.output ∧ B.masks m outcome slot r.prompt r.output = some ((seat slot).masks, (seat slot).replyMask))) ∧
  ∀ slot < (B.Q m).slots, (seat slot).verdictMasks = B.verdictMasks m outcome slot ((B.told v.x v.batch).2[slot]?.bind verdictOf)
variable (B)
/-- **What hiding asks of batches**, before all batches that run: a law that knows index, values and the copies at few places; sizes and form. -/
structure Good (Runs : B.Before → Prop) (opens : ℕ) (abort guess : ℝ≥0∞) (sizes : ProverSizes) (trees leaves asks : ℕ) where
  places : B.Mode → List Bytes → Tosses → ℕ → Finset ℕ
  online : ∀ m, List Bytes → Tosses → Data → Data → (ℕ → ℕ → Bytes) → PMF (Bytes × List (Move ℕ) × (B.Q m).Outcome)
  few : ∀ m s τ name, (places m s τ name).card ≤ opens
  hides : ∀ v τ, Runs v → let kept t := (v.play copies t τ).result.2
    Dominated (lawOf (B.tape _)) (kept ·) (v.view copies · τ) (online _ v.string τ v.a v.b fun name place =>
      if place ∈ places v.batch.mode v.string τ name then ((copies v.x v.d).lookup name).elim [] fun o => if place < o.1.leaves then (o.2 place).2 else [] else []) ∧
    Unguessable (lawOf (B.tape _)) (kept ·) (v.view copies · τ) (fun t => (v.play copies t τ).part) (fun t => (v.play copies t τ).Opens) guess ∧
    ∀ t, kept t → v.Masked verdictOf t (v.play copies t τ).result.1
  drops : ∀ v, Runs v → ∑' t, lawOf (B.tape _) t * (v.attempt t false).2.dropped ≤ abort
  quiet : ∀ m, (B.tape m).QueryBound 0
  plain : ∀ m, (B.Q m).label = "batch" ∧ 0 < (B.Q m).slots ∧ (B.Q m).slots ≤ sizes.slots ∧ (B.Q m).slots ≤ trees
  small : ∀ (v : B.Before) t, Attempts.Small (v.attempt t) (copies v.x v.d) sizes ∧ (v.attempt t true).1.length = 2
  sends : ∀ m, ∃ shapes, FitTable shapes trees leaves ∧ ∀ x d t l s a b, (B.attempts m x d t l s a b false).2.Sends shapes
  turn : ∀ m x d t l s a b second, let q := (B.attempts m x d t l s a b second).2; Aside q ∧ ∀ u trees file, Few (q.run u trees file) asks Any
  quick : asks + 1 ≤ sizes.batch
/-- Rounds that every attempt follows. -/
structure Formed (asks : ℕ) where
  form : ∀ m, List Bytes → Bytes → Data → Data → Rounds ℕ (B.Q m).Outcome
  tracks : ∀ (v : B.Before) t second, Tracks (v.attempt t second).2 (form _ v.string (v.attempt t second).1 v.a v.b) (copies v.x v.d)
  costs : ∀ m s o a b, Costs (form m s o a b) asks
end Desk

/-! ## One model, several safeguards -/
structure _root_.FlashProve.Compiler.Keys (V Report : Type) where
  n : ℕ
  model : Store
  guard : Fin n → Store
  desk : ∀ k, Desk (model.Root × (guard k).Root) (model.Drawn × (guard k).Drawn) V Report
  verdictOf : Report → Option V
  pieces : List Bytes
  /-- The name of the safeguards' copies. -/
  second : ℕ
  (trees leaves : ℕ)
variable {V Report : Type} (K : Keys V Report)
/-- A mode names the safeguard. -/
abbrev Mode : Type := Σ k, (K.desk k).Mode
abbrev Secrets : Type := K.model.Root × ∀ k, (K.guard k).Root
abbrev Outcome : Type := Σ m : K.Mode, ((K.desk m.1).Q m.2).Outcome
abbrev face : Interface := proofsOnly K.Mode (Posted × (Fin K.n → Posted)) Report
abbrev protocol (m : K.Mode) := (on ((K.desk m.1).Q m.2) ((K.desk m.1).rounds m.2) K.pieces K.model.part (K.guard m.1).part).salted
def blank : K.Secrets := (K.model.blank, fun k => (K.guard k).blank)
abbrev Kept : Type := List Bytes × K.model.Made × ∀ k, (K.guard k).Made
/-- Each commitment is made once. -/
def begin (x : K.Secrets) : RA K.Kept := (K.model.make K.trees K.leaves x.1).bind fun a => (each fun k => (K.guard k).make K.trees K.leaves (x.2 k)).bind fun b =>
  (drawString K.pieces).asExperimentStep.bind fun s => .done (s, a, b)
variable {K} in
def Kept.shown (y : K.Kept) : Commitment × Posted × (Fin K.n → Posted) := (y.2.1.2.commitment, posted y.2.1.2, fun k => posted (y.2.2 k).2)
def lengths (k : Fin K.n) : ℕ × ℕ := (K.model.part.indexLength, (K.guard k).part.indexLength)
def reel (m : K.Mode) : RA ((K.desk m.1).Tape m.2 × Salts) := withSalts ((K.desk m.1).tape m.2) K.trees K.leaves 40
def prover (x : K.Secrets) (y : K.Kept) (m : K.Mode) (t : (K.desk m.1).Tape m.2 × Salts) (l : Texts) : (K.protocol m).Prover :=
  ((K.desk m.1).prover K.pieces K.model.part (K.guard m.1).part m.2 (x.1, x.2 m.1) (y.2.1.1.1, (y.2.2 m.1).1.1) t.1 l).salted t.2
def told (x : K.Secrets) (b : Batch K.Mode) : BatchLeak Report := (K.desk b.mode.1).told (x.1, x.2 b.mode.1) ⟨b.mode.2, b.members⟩
def admits (m : K.Mode) : List ClientRequest → Prop := (K.desk m.1).admits m.2
/-- **The service**: Honest.service, each batch on the model's copy and that of the safeguard which its mode names. -/
def service (x : K.Secrets) : Service K.face where
  State := K.Kept × List (ProofFiles × List Bytes × List Report)
  start := (K.begin x).bind fun y => .done (y.shown.1, y.shown.2, y, [])
  batch := fun (y, bitChecks) m requests => (K.reel m).bind fun t => let l := Desk.texts requests; let B := K.desk m.1
    (proveOn (K.protocol m) (K.lengths m.1) (y.2.1.2, (y.2.2 m.1).2) y.1 (K.prover x y m t l)).asExperimentStep.bind fun files =>
    let shared := { (files 0).1 with client := [] }
    let seals (slot : ℕ) := if slot < (B.Q m.2).slots then (digestIn (files slot).2 4, digestIn (files slot).2 36, digestIn (files slot).1.client 37) else default
    let own (i : ℕ) := (B.slot m.2 i, if ∃ text ∈ l[i]?, B.relation (x.1, x.2 m.1) m.2 text.1 text.2 then some (files (B.slot m.2 i)).1.client else none)
    .done ((shared, (shared.batch.drop 2).take 32, seals), own, y, bitChecks ++ [(shared, (List.range (B.Q m.2).slots).map fun slot => (files slot).2, B.reports (x.1, x.2 m.1) m.2 requests)])
  part := fun (y, bitChecks) batch _ => .done (bitChecks[batch]?, y, bitChecks)
/-- The draft of Honest.drafter at the secrets z, on kept releases. -/
def draft (z : K.Secrets) (y : K.Kept) (m : K.Mode) : RA (Draft K.Outcome) := let slots := (K.protocol m).slots
  (K.reel m).bind fun t => (drawList (4 * slots) 32).bind fun drawn =>
  let sealAt (slot kind : ℕ) := digestIn (drawn (4 * slot + kind)) 0; let prover := K.prover z y m t []
  (writeOn (K.protocol m) (K.lengths m.1) (y.2.1.2, (y.2.2 m.1).2) y.1 prover ((List.range slots).map fun slot => (List.range 3).flatMap fun kind => digestBytes (sealAt slot kind)) false).asExperimentStep.bind fun u =>
    .done ⟨u.1, top u.2.1, ⟨m, u.2.2⟩, fun slot => ⟨sealAt slot 0, sealAt slot 1, sealAt slot 2, sealAt slot 3, (prover.seat slot).salt, (prover.seat slot).replySalt, neighbours u.2.1 [slot]⟩⟩
/-- How files are fitted to a draft. -/
def core : Drafter K.Mode Unit K.Outcome V Report K.verdictOf where
  Kept := Unit
  start := .done (default, (), ())
  draft _ m := (K.begin K.blank).bind (K.draft K.blank · m)
  bitChecked o := (K.protocol o.1).slots
  salts d := let slots := (K.protocol d.outcome.1).slots
    (drawList slots 32).bind fun salts => (drawList slots 32).bind fun unshown => .done (salts, (List.range slots).map fun slot => (tagged 26 (unshown slot ++ littleEndian 32 0), (d.slot slot).nameSeal))
  prompts m := (K.protocol m).prompts
  masks _ o := (K.desk o.1.1).masks o.1.2 o.2
  verdictMasks o := (K.desk o.1.1).verdictMasks o.1.2 o.2
abbrev Drafts : Type := VerifiableInference.Table × List (Draft K.Outcome × Option (List Bytes))
/-- What a batch shows of its draft, and the seals that are laid. -/
def fitting (σ : K.Drafts) (m : K.Mode) (d : Draft K.Outcome) (requests : List ClientRequest) (told : List Bool × List ℕ) : K.face.BatchFile × (ℕ → K.face.Package) × K.Drafts :=
  let fitted := ((requests.zip told.1).zip (told.2.filter (· < (K.protocol m).slots))).map fun ((r, passes), slot) => (slot, if passes then K.core.fit m d slot r.prompt r.output else none)
  ((d.files, d.root, fun slot => let leaf := d.slot slot; (leaf.requestSeal, leaf.nameSeal, leaf.verdictSeal)), fun i => (fitted.getD i default).map id (·.map (·.1)),
    programAll σ.1 ((List.range (K.protocol m).slots).flatMap fun slot => ((fitted.lookup slot).join.map (·.2)).getD []), σ.2 ++ [(d, none)])
def opening (σ : K.Drafts) (batch : ℕ) (reports : List Report) : RA (Option K.face.Part × K.Drafts) := match σ.2[batch]? with
  | none => .done (none, σ)
  | some (d, some files) => .done (some (d.files, files, reports), σ)
  | some (d, none) => (K.core.salts d).bind fun z =>
    let opened := (List.range (K.core.bitChecked d.outcome)).map fun slot => K.core.open d (z.1 slot) slot (reports[slot]?.bind K.verdictOf)
    .done (some (d.files, opened.map (·.1), reports), programAll σ.1 (opened.map (·.2) ++ z.2), σ.2.set batch (d, some (opened.map (·.1))))
/-- **The simulator's program** at the secrets z; the simulator takes the blank ones. -/
def program (z : K.Secrets) : Program K.face (List Bool × List ℕ) (List Report) where
  State := K.Kept × K.Drafts
  laid σ := σ.2.1
  start := (K.begin z).bind fun y => .done (y.shown.1, y.shown.2, y, fun _ => none, [])
  batch σ m requests told := (K.draft z σ.1 m).bind fun d => let u := K.fitting σ.2 m d requests told; .done (u.1, u.2.1, σ.1, u.2.2)
  part σ t _ reports := (K.opening σ.2 t reports).bind fun u => .done (u.1, σ.1, u.2)
abbrev simulator := (K.program K.blank).simulator

/-! ## What is asked -/
def copies (k : Fin K.n) (x : K.model.Root × (K.guard k).Root) (d : K.model.Drawn × (K.guard k).Drawn) : Oracles ℕ := [K.model.copy x.1 d.1, (K.guard k).copy x.2 d.2]
/-- A batch is admitted at the secrets, or empty at blank weights beside the safeguard or its blank; index and values fit. -/
def Runs (x : K.Secrets) (k : Fin K.n) (v : (K.desk k).Before) : Prop :=
  (v.x = (x.1, x.2 k) ∧ (K.desk k).admits v.batch.mode (v.batch.members.map (·.1)) ∨ (v.x = (K.model.blank, x.2 k) ∨ v.x = (K.model.blank, (K.guard k).blank)) ∧ v.batch.members = []) ∧
  Coins K.pieces.length v.string ∧ K.model.Fit v.x.1 v.d.1 v.a ∧ (K.guard k).Fit v.x.2 v.d.2 v.b
structure Good (x : K.Secrets) (bounds : HidingBounds) (sizes once : ProverSizes) (asks : ℕ) where
  model : K.model.Good K.trees K.leaves (bounds.opens * bounds.serves) bounds.abort once
  guard : ∀ k, (K.guard k).Good K.trees K.leaves (bounds.opens * bounds.serves) bounds.abort once
  names : K.second ≠ K.model.part.copy.1 ∧ ∀ k, (K.guard k).part.copy.1 = K.second
  desk : ∀ k, (K.desk k).Good K.verdictOf (K.copies k) (K.Runs x k) bounds.opens bounds.abort bounds.guess sizes K.trees K.leaves asks
  formed : ∀ k, (K.desk k).Formed (K.copies k) asks
  pieces : K.pieces.length ≤ once.start
  some : ∀ k, Nonempty (K.desk k).Mode

/-! ## For the proof: one commitment alone, beside one that holds nothing -/
abbrev deaf {S : Type} (P : Committed ℕ S) : Committed ℕ S := { P with leaf _ := P.leaf [], answer _ := P.answer [], rounds _ := P.rounds [] }
abbrev hollowShape : TreeShape := ⟨1, 0, .salted 1 false, false⟩
abbrev hollow (name : ℕ) : Committed ℕ Unit :=
  ⟨[], [], [], "", (name, hollowShape), (name, hollowShape), 1, 0, 0, Unit, fun _ _ _ _ => ([], []), "", [], name + 1, 0, 0, fun _ _ _ _ => ([], []), fun _ _ => .reject, fun _ _ _ => true⟩
def hollowProver (name : ℕ) : (hollow name).Prover := ⟨(), (), fun _ _ _ => ([], []), fun _ _ _ _ => ([0, 0], .done (([], fun _ => []), true))⟩
abbrev empty (name : ℕ) : Store := ⟨Unit, Unit, Unit, hollow name, .done (), fun _ _ => hollowProver name, (), fun _ _ a => a = ([], [])⟩
/-- One commitment that holds something. -/
abbrev lone (A : Store) (name : ℕ) (B : Desk (A.Root × Unit) (A.Drawn × Unit) V Report) (verdictOf : Report → Option V) (pieces : List Bytes) (trees leaves : ℕ) : Keys V Report :=
  ⟨1, A, fun _ => empty name, fun _ => B, verdictOf, pieces, name, trees, leaves⟩
/-- What the compiler's theorem asks of it, at a secret x and the simulator's z. -/
structure LoneGood (A : Store) (name : ℕ) (B : Desk (A.Root × Unit) (A.Drawn × Unit) V Report) (verdictOf : Report → Option V) (pieces : List Bytes) (trees leaves : ℕ) (x z : A.Root)
    (bounds : HidingBounds) (sizes once : ProverSizes) (asks : ℕ) where
  store : A.Good trees leaves (bounds.opens * bounds.serves) bounds.abort once
  desk : B.Good verdictOf ((lone A name B verdictOf pieces trees leaves).copies 0) (fun v => (v.x.1 = x ∧ B.admits v.batch.mode (v.batch.members.map (·.1)) ∨ v.x.1 = z ∧ v.batch.members = []) ∧
    Coins pieces.length v.string ∧ A.Fit v.x.1 v.d.1 v.a ∧ v.b = ([], [])) bounds.opens bounds.abort bounds.guess sizes trees leaves asks
  plain : name ≠ A.part.copy.1 ∧ pieces.length ≤ once.start ∧ Nonempty B.Mode
/-- The openings of one tree are left out. -/
def erase {α : Type} (g : ℕ) : Strategy ℕ α → Strategy ℕ α
  | .done r => .done r
  | .message bytes next => .message bytes (erase g next)
  | .oracle name shape leaves next => .oracle name shape leaves (erase g next)
  | .coins count next => .coins count fun v => erase g (next v)
  | .draw cells next => .draw cells fun v => erase g (next v)
  | .answer names places marked next => .answer (names.filter (· ≠ g)) places marked (erase g next)
  | .work bits next => .work bits fun v => erase g (next v)
section
variable {X D Z F P : Type}
/-- One commitment is public: the mode holds it, its statement stands behind the first bytes, and its copy, named g, isn't opened. -/
def Desk.fixing (B : Desk Z F V Report) (g : ℕ) (join : P → X → Z) (draw : P → D → F) (data : P → Data → Data × Data) (head : P → Bytes) (admits : B.Mode → List ClientRequest → Prop) : Desk X D V Report where
  Mode := B.Mode × P
  Tape m := B.Tape m.1
  Q m := { B.Q m.1 with configuration := (B.Q m.1).configuration ++ head m.2 }
  rounds _ _ _ _ _ := .reject
  tape m := B.tape m.1
  seat m x := B.seat m.1 (join m.2 x)
  attempts m x d t l s a _ second := (B.attempts m.1 (join m.2 x) (draw m.2 d) t l s (data m.2 a).1 (data m.2 a).2 second).map id (erase g)
  slot m := B.slot m.1
  relation x m := B.relation (join m.2 x) m.1
  reports x m := B.reports (join m.2 x) m.1
  masks m := B.masks m.1
  verdictMasks m := B.verdictMasks m.1
  admits m := admits m.1
def Desk.Before.back {B : Desk Z F V Report} {g} {join : P → X → Z} {draw : P → D → F} {data head admits} (v : (B.fixing g join draw data head admits).Before) : B.Before :=
  let π := v.batch.mode.2; ⟨join π v.x, draw π v.d, v.string, (data π v.a).1, (data π v.a).2, ⟨v.batch.mode.1, v.batch.members⟩⟩
/-- Several desks as one. -/
def Desk.all {ι : Type} (B : ι → Desk X D V Report) : Desk X D V Report where
  Mode := Σ i, (B i).Mode
  Tape m := (B m.1).Tape m.2
  Q m := (B m.1).Q m.2
  rounds m := (B m.1).rounds m.2
  tape m := (B m.1).tape m.2
  seat m := (B m.1).seat m.2
  attempts m := (B m.1).attempts m.2
  slot m := (B m.1).slot m.2
  relation x m := (B m.1).relation x m.2
  reports x m := (B m.1).reports x m.2
  masks m := (B m.1).masks m.2
  verdictMasks m := (B m.1).verdictMasks m.2
  admits m := (B m.1).admits m.2
end
end FlashProve.Compiler.Keys
