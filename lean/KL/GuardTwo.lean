-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardTwo.lean: several programs on one pair of commitments and one copy. A batch's mode names the program. -/
import KL.GuardModes
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference Counted CodeToy.Argument
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p]

/-- All that only a batch reads. -/
structure Shift (p : ℕ) where
  (slots classes verdicts told : ℕ)
  maskShape : List ℕ
  batch : Part
  online : Bool → List Move
  cards : List ℕ
  certs : List Cert
  mute : List ℕ × List ℕ
  /-- But for the names of the string, and for the claims on the second word with their rows, which all programs share. -/
  index : Index
  gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p
  Mode : Type
  describe : Mode → Bytes
  batchData : Mode → Leaves (ZMod p)
  inputs : Mode → (prompt output : List Token) → Option ((slot : ℕ) → Leaves (ZMod p))
  claim : Mode → (weights : List ℕ → ZMod p) → (prompt output : List Token) → Prop
  unveil : Mode → (slot : ℕ) → Leaves (ZMod p)
  IsRight : Mode → (weights safeguard : List ℕ → ZMod p) → (prompt output : List Token) → ℕ → Prop
def Guarded.swap (S : Guarded p) (B : Shift p) : Guarded p :=
  { B, S with
    guard := { S.guard with slots := B.slots, maskShape := B.maskShape, classes := B.classes, batch := B.batch, online := B.online, cards := B.cards, certs := B.certs }
    index := { B.index with labels := S.index.labels, carried := S.index.carried, spare := S.index.spare } }
def Guarded.shift (S : Guarded p) : Shift p := { S with }
/-- The batch's plans of K on tapes of the sizes of H. -/
def PairPlans.fit (K H : PairPlans) : PairPlans := { K with slots := H.slots, size := H.size, guard := { K.guard with slots := H.guard.slots, size := H.guard.size } }

structure Guarded.Firm (S : Guarded p) : Prop where
  passes : S.passes
  settled : S.Settled
  fed : S.Fed
  rights : S.Rights
/-- The plans of the one-time proofs. -/
structure Guarded.Begun (S : Guarded p) (H : PairPlans) (W : S.Witnesses) (certs : List TailCert) (tails : PairTails) : Prop where
  plans : H.passes S.toPair
  hopes : H.hopeful S.toPair certs tails
  light : ∀ second, S.toils second 32
  once : S.model.Total (S.plansOf H false) W.model ∧ S.safe.Total (S.plansOf H true) W.safe
  overflow : Tailed S.toGround certs

/-- The programs. S gives the commitments. -/
structure Cast (p : ℕ) [Big p] (I : Type) where
  S : Guarded p
  shift : I → Shift p
namespace Cast
variable {I : Type} (C : Cast p I)
abbrev Mode : Type := Σ i, (C.shift i).Mode
abbrev «at» (i : I) : Guarded p := C.S.swap (C.shift i)
def family : Iop.Family C.Mode C.S.model.Weights C.S.safe.Weights ℕ := { C.S.bitChecked with batch := fun m => (C.at m.1).bitChecked.batch m.2 }
def laid : Iop.FamilyLayout C.Mode ℕ ProofFiles := { C.S.laid with batch := fun m => (C.at m.1).laid.batch m.2 }
end Cast
/-- With their plans, and the honest side's tables and verdicts. -/
structure Crew (p : ℕ) [Big p] (I : Type) extends Cast p I where
  H : PairPlans
  W : S.Witnesses
  plans : I → PairPlans
  tables : (Σ i, (shift i).Mode) → S.Secrets → Texts → Leaves (ZMod p)
  verdict : (Σ i, (shift i).Mode) → S.Secrets → Texts → ℕ → ℕ
  /-- The slots that all programs have. -/
  seats : ℕ
namespace Crew
variable {I : Type} (C : Crew p I)
abbrev plan (i : I) : PairPlans := (C.plans i).fit C.H
def wit (i : I) : (C.at i).Witnesses :=
  ⟨⟨C.W.model.branch, C.W.model.once, nofun, nofun, C.W.model.blank, nofun, nofun⟩, ⟨C.W.safe.branch, C.W.safe.once, nofun, nofun, C.W.safe.blank, nofun, nofun⟩,
    fun m => C.tables ⟨i, m⟩, fun _ _ => False, fun m => C.verdict ⟨i, m⟩⟩
/-- The tables meet the rules and promises of the program that the mode names. -/
def Met (x : C.S.Secrets) (m : C.Mode) (requests : List ClientRequest) : Prop := (C.at m.1).Met (C.plan m.1) (C.wit m.1) x m.2 requests
abbrev kinds (R : Type) : ServiceTypes := bitCheckTypes C.Mode C.S.model.Weights R C.S.safe.Weights
def workers : Iop.Provers (T := C.kinds (C.S.Both C.H)) C.family C.S.Secrets fun _ => C.S.Reel C.H where
  secrets provider w := (w, provider)
  randomness drawn := C.S.model.tailOf _ drawn.1 0
  committers x drawn := ⟨⟨x.1, C.S.model.tailOf _ drawn.1 0, fun _ _ => column C.S.model.rows (C.S.model.wordOf (C.S.model.tailOf _ drawn.1 1) x.1.1),
    fun _ => C.S.model.attemptOnce _ C.W.model false x.1 drawn.1⟩, fun _ h => Option.some.inj h ▸ C.S.guardProver C.H C.W false x.2 drawn.2⟩
  holds _ _ _ := ⟨rfl, rfl⟩
  prover m x drawn tape texts := ⟨1, (C.at m.1).entry (C.plan m.1) (C.wit m.1) m.2 x tape texts,
    fun _ data data' second => ([0, second.toUInt8], (C.at m.1).attemptBoth (C.plan m.1) (C.wit m.1) false m.2 x drawn tape texts data.1 data'.1 second)⟩
  slot _ i := i
def relation (x : C.S.model.Weights) (m : C.Mode) := (C.at m.1).relation x m.2
variable (first : C.Mode) (blank : C.S.Secrets)
def customs (Valid : C.S.Secrets → Prop) : Iop.Hiding C.workers ℕ where
  sample := PMF.uniformOfFintype (C.S.Both C.H)
  tape _ := PMF.uniformOfFintype (C.S.Reel C.H)
  first := first
  relation x := C.relation x.1
  reports x m requests _ := (C.at m.1).reports (C.wit m.1) x m.2 requests
  verdictOf := some
  Valid := Valid
  blank := blank
  masks m outcome slot prompt output := ((C.at m.1).input m.2 slot prompt output).map fun mine => ((C.at m.1).unsealed (C.plan m.1) outcome mine, List.replicate 20 0)
  verdictMasks m outcome slot verdict := (C.at m.1).unsealed (C.plan m.1) outcome ((C.at m.1).reading m.2 slot (verdict.getD 0))
def even (Valid) : (C.customs first blank Valid).honest.Draws := ⟨CodeToy.uniform (C.S.Both C.H), fun _ => CodeToy.uniform (C.S.Reel C.H), CodeToy.map_uniform _, fun _ => CodeToy.map_uniform _⟩
/-- What the kernel's checks give: of the commitments' side and of each program, with common bounds on moves, hashes, guesses and drops. -/
structure Steady (w b s : ℕ) (g ε : ℝ≥0∞) : Prop where
  base : C.S.Firm ∧ ∃ certs tails, C.S.Begun C.H C.W certs tails ∧ up tails.count ≤ ε
  each : ∀ i, (C.at i).Firm
  plans : ∀ i, (C.plan i).passes (C.at i).toPair ∧ (∀ second, (C.at i).toils second 32) ∧ ∃ certs tails, (C.plan i).hopeful (C.at i).toPair certs tails ∧ Tailed (C.at i).toGround certs ∧ up tails.count ≤ ε
  small : C.S.widest ≤ w ∧ ∀ i, ((0 < (C.at i).slots ∧ (C.at i).slots ≤ s) ∧ (C.at i).widest ≤ w ∧ C.seats ≤ (C.at i).slots) ∧ (C.at i).proverSizes.batch ≤ b ∧ (C.at i).guess (C.plan i) ≤ g ∧ (C.plan i).opens ≤ C.H.opens
def sizes (w b s : ℕ) : ProverSizes := ⟨2 * w + 1, 4 * w + 2, w, s, C.S.toPair.sizes.start, b⟩
/-- **Some tables meet the rules and promises of the mode's program**, for all clients in the relation and all bit checks. -/
def Fits (x : C.S.Secrets) (m : C.Mode) (requests : List ClientRequest) : Prop := ∃ ω, Met { C with tables := fun _ _ _ => ω } x m requests
end Crew
end KL
