-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The IOP of the text with its keys. -/
import Top.TwinIop
import Statements.Code.DescriptionBoxes
noncomputable section
open scoped Classical
namespace Readable
open Statements
variable {last : ℕ} (Φ : Fin (last + 1) → Statements.Parameters)
/-- With the reading of layouts, keys and tensors, as translate of the statements. It names no prover. -/
def translatedOf (shared : Fin (last + 1) → Bool) (indexCommitments : Fin (last + 1) → ByteArray) (laid : List KL.Bridge.Entry) :
    KeyedIOP ProverDescription :=
  let keys i : RawVerifierDescription := ⟨fun _ => none, .empty, none, "", ⟨[], [], []⟩, [], [], indexCommitments i⟩
  { iop := iopOf Φ
    batchLayout n bytes := let i := Fin.ofNat (last + 1) n
      if n ≤ last ∧ bytes.isSome = shared i then
        (chosen fun p => shared i → ((Φ i).describe p).2 = bytes.getD []).map (⟨i, ·⟩) else none
    key p := (keys p.1).key p, commitKey p := (keys p.1).commitKey p
    weights w := tensorsOf laid (arrayOf w.1), safeguard g := safeguardTensorsOf laid (arrayOf g.1), provers _ _ := ∅ }
omit Φ in
/-- The same for a twin, as translateSameWeights. -/
def twinOf (Φ : Statements.Parameters) (p : Φ.BatchLayout) (indexCommitment : Bytes) (laid laid' : List KL.Bridge.Entry) :
    KeyedIOP (ProverDescription × KL.Klv.Scrolls) where
  iop := { twinIop Φ p with ValidOutput _ _ _ := False }
  batchLayout i bytes := if i = 0 ∧ bytes = none then some () else none
  key _ := {}
  commitKey _ root := if root then {} else ⟨indexCommitment.take 32, indexCommitment.drop 64⟩
  weights w := tensorsOf laid (arrayOf w.1)
  safeguard m := tensorsOf laid' (arrayOf m.1)
  provers _ _ := ∅
end Readable
