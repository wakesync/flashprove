-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Family.lean: soundness where the prover picks the batch's schedule, data, slots and parts in its proof, after it has queried the hash function. -/
import KL.Top
set_option linter.unusedSectionVars false
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat

/-- All of a system that only a batch reads. -/
structure Batch (p : ℕ) where
  (slots classes : ℕ)
  batch : Part
  online : Bool → List Move
  cards : List ℕ
  Mode : Type
  describe : Mode → Bytes
  batchData : Mode → Leaves (ZMod p)
  inputs : Mode → (prompt output : List Token) → Option ((slot : ℕ) → Leaves (ZMod p))
  claim : Mode → (weights : List ℕ → ZMod p) → (prompt output : List Token) → Prop

variable {p : ℕ} [Big p] (S : System p)
/-- The system with the commitment's side of S (code, rows, tail, masks' shape, check matrices, one-time and link programs, ground) and this batch. -/
def System.swap (B : Batch p) : System p := { B, S with }
def System.side : Batch p := { S with }

variable {I : Type} (B : I → Batch p) (T : ServiceTypes) (proof : T.Package → ProofFiles) {round total : ℚ≥0} {Q n : ℕ}
abbrev Member : Type := Σ i, (B i).Mode
namespace System
abbrev pairTypes : ServiceTypes := { T with Mode := Member B, Weights := S.Weights, Proof := ProofFiles, proof }
def pairLayout : Iop.FamilyLayout (Member B) ℕ ProofFiles := { S.layout with batch := fun m => (S.swap (B m.1)).layout.batch m.2 }
/-- The price of a batch is what the total leaves. -/
def _root_.KL.Programs.left (S : Programs) (total : ℚ≥0) : FileKind → ℚ≥0
  | .online => total - (2 * S.price .sample + (S.price .offline + S.price .link))
  | kind => S.price kind

variable {S B} (base : Top.Checked S round total) (each : ∀ i, Top.Checked (S.swap (B i)) round total)
include base each

/-! ## The proof names member and mode -/

omit base each in
theorem exists_spelling {M : Type} {d : M → Bytes} (apart : Injective d) : ∃ (spell : Option M → List Token → List Token) (read : List Token → Option (Option M × List Token)),
    ∀ m l, read (spell m l) = some (m, l) := by
  let bytes (m : Option M) : List ℕ := m.elim [] fun m => 0 :: (d m).map (·.toNat)
  have inj : Injective fun q : Option M × List Token => (bytes q.1).length :: (bytes q.1 ++ q.2) := fun ⟨m, l⟩ ⟨m', l'⟩ h => by
    obtain ⟨a, b⟩ := List.cons.inj h
    obtain ⟨c, rfl⟩ := List.append_inj b a
    cases m <;> cases m'
    exacts [rfl, (nomatch c), (nomatch c), by rw [apart (List.map_injective_iff.2 (fun _ _ => UInt8.toNat_inj.1) (List.cons.inj c).2)]]
  exact ⟨fun m l => (bytes m).length :: (bytes m ++ l), partialInv _, fun m l => partialInv_left inj (m, l)⟩
end System

/-- The system whose proofs carry more than files and links, with any honest prover. -/
abbrev carrying (one : ArgumentSystem) (X : Type) (prove : one.Weights → one.CommitmentRandomness → List Token → List Token → RandomizedOracleAlgorithm (X × ProofFiles × LinkFiles))
    (verify : X → Commitment → List Token → List Token → ProofFiles × LinkFiles → DeterministicOracleAlgorithm Bool) : ArgumentSystem :=
  { one with Proof := X × ProofFiles × LinkFiles, prove, verify commitment prompt output π := verify π.1 commitment prompt output π.2 }

abbrev refuse (_ : Commitment) (_ _ : List Token) (_ : ProofFiles × LinkFiles) : DeterministicOracleAlgorithm Bool := .done false

/-! ## The proof brings the schedule -/

/-- What the prover may pick: the moves of both attempts, the rules of the trees, and the number of slots. -/
structure Schedule where
  (first second : List Move)
  cards : List ℕ
  slots : ℕ

/-- A text whose end is found, before further bytes. -/
def framed (text rest : Bytes) : Bytes := text.foldr (1 :: · :: ·) (0 :: rest)

namespace System
/-- The function under this schedule; a batch hashes the text that spells it. -/
def under (text : Bytes) (s : Schedule) : System p :=
  { S with online second := if second then s.second else s.first, cards := s.cards, slots := s.slots, describe mode := framed text (S.describe mode) }
/-- The kernel's yes and counts. -/
noncomputable def admits (round total : ℚ≥0) (Q : ℕ) (text : Bytes) (s : Schedule) : Bool := let P := (S.under text s).toPrograms
  P.accepts ∧ P.within round total ∧ P.queries ≤ Q ∧ s.slots ≤ S.slots
end System
end KL
