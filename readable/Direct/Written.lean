-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The protocol that keys of the text make up. -/
import Top.Iop
import Statements.Code.Earlier.Explicit
import Statements.Code.FlashProveInterpreter
noncomputable section
namespace Readable
open Statements

/-- What no verifier reads: the honest provers, and the outputs and bits that they claim. -/
structure Proving (I : HolographicProtocol) where
  nextToken : type_of% I.nextToken
  ValidOutput : type_of% I.ValidOutput
  bits : type_of% I.bits
  bitsAt : type_of% I.bitsAt
  provers : Set (JoiningProvers { I with nextToken, ValidOutput, bits, bitsAt })
/-- One key for each length, with its labels and files. The layout says where tensors lie in the committed rows. -/
structure Writing where
  last : ℕ
  keys : Fin (last + 1) → Key
  (weights safeguard : Named) (batchLabel indexLabel : Fin (last + 1) → Bytes) (files : Fin (last + 1) → ℕ → ByteArray)
  laid : List KL.Bridge.Entry
variable (w : Writing)
def Writing.parameters (i : Fin (w.last + 1)) : Statements.Parameters :=
  (w.keys i).seen.parameters ⟨w.weights, w.safeguard, w.batchLabel i, w.indexLabel i, w.files i, .empty⟩
/-- **The protocol.** -/
def Writing.protocol (claim : ProtocolClaim) (Φ : Fin (w.last + 1) → _ := w.parameters) (p : Proving (iopOf Φ)) : ExplicitProtocol claim :=
  { iop := { p, iopOf Φ with }, provers := p.provers
    model x := tensorReaders.model claim.spec (tensorsOf w.laid (arrayOf x.1))
    constraints x := tensorReaders.constraints claim.spec (safeguardTensorsOf w.laid (arrayOf x.1)) }
end Readable
