-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Index.lean: the proofs read a public random string, and the second word holds an index behind the safeguard's rows. -/
import KL.Guard
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat

/-- The most that the string may err. -/
abbrev strung : ℚ≥0 := 1 / 2 ^ 124
/-- The most that a check may err, with work credited. -/
abbrev perCheck : ℚ≥0 := 23 / 2 ^ 124
def Pair.risk (S : Pair) : ℚ≥0 := (S.index.far.map fun f => (S.index.risk S.config f).getD 0).sum
noncomputable def Pair.odds (S : Pair) : Iop.Errors := { S.chances with string := up S.risk }
/-- A bound on the hash queries of a check and of the committers. -/
def Pair.calls (S : Pair) : ℕ := S.asks + 2 * S.index.counts.sum

namespace Guarded
variable {p : ℕ} [Big p] (S : Guarded p)
/-- The data beside the leaves that the string makes. -/
def feed (string : List Bytes) : Leaves (ZMod p) → Leaves (ZMod p) := make S.toGround (rawOf S.index.counts string) S.index.made
/-- The system at a string. The format of the second word holds the index. -/
def «at» (string : List Bytes) : Guarded p :=
  { S with batchData mode := S.feed string (S.batchData mode), guardData := S.feed string S.guardData, Shaped rows := S.Shaped rows ∧ S.Carries (S.feed string S.guardData) rows }
/-- The facts granted to a batch hold, and both programs have the same data where the index reads them. -/
def Granted : Prop := ∀ mode, (∀ string, ∀ f ∈ S.index.granted, f.Says S.toGround (S.feed string (S.batchData mode)) 0) ∧ ∀ i ∈ S.index.reads, S.batchData mode i = S.guardData i
/-- Format and verdicts read the safeguard's own rows alone. -/
def Blind : Prop := ∀ rows, clip S.guard.shape rows = rows → (S.Shaped (clip S.bare rows) ↔ S.Shaped rows) ∧ ∀ mode w, S.IsRight mode w (clip S.bare rows) = S.IsRight mode w rows
def Bare : Type := {s : List ℕ → ZMod p // clip S.bare s = s ∧ S.Shaped s}
/-- The safeguard's rows, and the index behind them. -/
def full (s index : List ℕ → ZMod p) : List ℕ → ZMod p := clip S.guard.shape fun l => if In l S.bare then s l else index l
open Classical in
/-- The index belongs to the commitment's random choices. -/
noncomputable def indexScheme : Iop.Scheme ℕ S.Bare :=
  { S.guardScheme with
    Randomness := (List ℕ → ZMod p) × (List Bytes → List ℕ → ZMod p)
    encode string s r := column S.safe.rows (S.safe.wordOf r.1 (S.full s.1 (r.2 string)) false)
    answer string s r point := writeLeaf [1, S.safe.rows - 1] (answersF S.safe.code S.safe.rows (samplePoints p point) (S.safe.rowsOf r.1 (S.full s.1 (r.2 string))))
    decode point answer word :=
      let s := clip S.bare (S.safe.payload (valueF S.pt (oracleLeaf S.safe.code.n S.safe.rows word) (readLeaf [1, S.safe.rows - 1] answer) (samplePoints p point) S.safe.rows S.safe.code))
      if h : clip S.bare s = s ∧ S.Shaped s then some ⟨s, h⟩ else none
    offline string := (S.at string).safe.scheme.offline string
    link string := (S.at string).safe.scheme.link string }
noncomputable def strings : Iop.Family S.Mode S.model.Weights S.Bare ℕ where
  Name := ℕ
  stringLength := S.index.counts.sum
  model := S.model.scheme
  safeguard := some S.indexScheme
  batch mode := { S.bitChecked.batch mode with online string := ((S.at string).bitChecked.batch mode).online string }
def spun : Iop.FamilyLayout S.Mode ℕ ProofFiles := { S.laid with randomString := S.index.pieces }
/-- What soundness asks: that of the guarded system at every string, but for what the index tells. -/
structure Vouched (round all : ℚ≥0) : Prop where
  passes : S.passes
  count : S.bounded round all ∧ S.risk ≤ strung
  settled : ∀ string, (S.at string).Settled
  forces : ∀ string, (S.at string).Forces
  distance : { S with index := {} }.Grounded
  granted : S.Granted
  blind : S.Blind
end Guarded
end KL
