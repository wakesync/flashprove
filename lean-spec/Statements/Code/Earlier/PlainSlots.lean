-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Common
import Statements.CommittedMatrices
import Statements.Code.Earlier.PlainRunning
import Statements.RequestPieces
import Statements.ScoredRecords
import Statements.Slots
import Statements.SlotsLater
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The encoding of all matrices.** Take a matrix size. The _row evaluations_ of $M$ at a scalar $x$ from column $j$ on are the sums $\sum_{j \le k < n} M_{rk} x^k$ for $r = 0, \dots, m - 1$, written in $16$ bytes each (`littleEndian`).
An encoding $S$ (`Encoding`) gives an _encoding of all matrices_, which uses no randomness and otherwise differs from $S$ in two ways.

- Symbol $i$ of the codeword of $M$ consists of the row evaluations of $M$ at point $i$ of the code (`codePoint`) from column $0$ on.
- The honest evaluations at a byte string are the row evaluations of $M$ from column $n_0$ on at two scalars, one after the other. The scalars are the first $16$ bytes and the rest, read as little-endian values modulo $q$ (`number`). -/
def Encoding.ofMatrices {Secret : Type} (S : Encoding Secret)
    (size : MatrixSize) : Encoding (ℕ → ℕ → Scalar) :=
  let values (M : ℕ → ℕ → Scalar) (j : ℕ) (x : Scalar) : Bytes :=
    let value (r : ℕ) :=
      littleEndian 16 (∑ k ∈ .Ico j size.columns, M r k * x ^ k).val
    (List.range size.rows).flatMap value
  { S with
    EncodingRandomness := Unit
    encode _ M _ i := values M 0 (codePoint i)
    honestOutOfDomainAnswer _ M _ point :=
      values M size.skipped (number (point.take 16) : ℕ) ++
        values M size.skipped (number (point.drop 16) : ℕ) }

/-! **Secrets encoded as a matrix.** At a random string (`Encoding`), a secret with randomness is _encoded as_ $M$ if it has the codeword and the honest evaluations that $M$ has in the encoding of all matrices. -/
def Encoding.HasMatrix {Secret : Type} (S : Encoding Secret)
    (size : MatrixSize) (secret : Secret) (randomness : S.EncodingRandomness)
    (M : ℕ → ℕ → Scalar) (string : List Bytes) : Prop :=
  let S' := S.ofMatrices size
  S.encode string secret randomness = S'.encode string M () ∧
    S.honestOutOfDomainAnswer string secret randomness =
      S'.honestOutOfDomainAnswer string M ()

/-! **Commit strings passing on a matrix.** A commit string with a commit key _passes on_ $M$ for a digest if it passes for the digest (`Encoding.passes`), and $M$ with given salts opens the digest in the encoding of all matrices (`Encoding.scheme`). -/
def Encoding.passesOnMatrix {Secret : Type} (S : Encoding Secret)
    (size : MatrixSize) (ofSafeguard : Bool)
    (drawString : DeterministicAlgorithm (List Bytes)) (C : Commitment) :
    (IndexKey × Bytes) × (ℕ → ℕ → Scalar) × Salts →
      DeterministicAlgorithm Bool
  | ((key, proofString), M, salts) => do
    pure ((← S.passes ofSafeguard drawString C (key, proofString)) &&
      (← ((S.ofMatrices size).scheme ofSafeguard drawString).opens
        key (C, []) M ((), salts)))

/-! **Explicit verifiers with requests by slot.** An _explicit verifier with requests by slot_ takes the inputs of an explicit verifier (`ExplicitVerifier`) and a list of requests by slot (`SlotRequest`). It returns two lists of decisions. -/
abbrev SlotVerifier : Type :=
  (logging : Bool) → (variant : ℕ) → (batchLayout : Option Bytes) →
    IndexKey → Commitment → ProofStrings →
    List (ProofRequest × Bytes × Bytes) → List SlotRequest →
    List Bool × List Bool

/-! **The slot-opening prover.** Let $Z$ be a bound-enforcing batch prover (`HolographicProtocol.boundEnforcingProver`). The following prover, with the secrets and start of $Z$, is the _slot-opening prover_ of $Z$, which opens slots later. An instance is an instruction (`BatchInstruction`) or an _opened slot_, which here consists of the position of a proving step, a batch layout, a slot and safeguard bits.
$Z$ answers instructions. An opened slot gets the response that a disclosure instruction for a request at this proving step and slot would get, without the client string.
An instruction is admitted if $Z$ admits it after the earlier instructions. An opened slot is admitted if the following conditions hold.

- Its proving step is an earlier batch step at the stated batch layout, which $Z$ admits as a first instruction.
- Its slot is one of the batch layout's.
- Its safeguard bits are those that the IOP has at this slot (`HolographicProtocol`), for the secrets and the requests of the batch number. -/
def HolographicProtocol.slotOpeningProver (P : HolographicProtocol)
    (IsValid : P.Secrets → ProofRequest → Prop)
    (H : HonestProvers P) (bound : ChosenProofBound)
    (secrets : Set P.Secrets) (t : ℕ) :
    StatefulProver P.Keys Publication
      (BatchInstruction P ⊕ ℕ × P.BatchLayout × ℕ × ℕ)
      (Option (StepAnswer × Bytes)) :=
  let Z := P.boundEnforcingProver IsValid H bound secrets t
  { Z with
    prove := fun keys state y u =>
      match y with
      | .inl instruction => Z.prove keys state instruction u
      | .inr (n, p, slot, bits) => do
        let (answer, state) ←
          Z.prove keys state (.inr (n, p, slot, ⟨[], [], 0, bits⟩)) u
        pure (answer.map fun ((strings, own), rest) =>
          ((strings, own.map fun (_, opening) => ([], opening)), rest), state)
    Admits := fun (x, named) earlier y u =>
      let instructions := earlier.filterMap Sum.getLeft?
      match y with
      | .inl instruction => Z.Admits (x, named) instructions instruction u
      | .inr (n, p, slot, bits) => ∃ name,
        (instructions.filterMap Sum.getLeft?)[n]? = some (some (p, name)) ∧
        Z.Admits (x, named) [] (.inl (some (p, name))) u ∧
        slot < P.maxBatchSize p ∧
        bits = P.bitsAt p x.val.weights x.val.safeguard
          ((named name).map fun r => (r.score :: r.prompt, r.output)) slot }

end Statements
