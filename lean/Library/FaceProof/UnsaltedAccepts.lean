-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/UnsaltedAccepts.lean: two lemmas on salts (Strategy.always_salted, length_zeroSalts).
-/
import FaceProof.UnsaltedTable

set_option autoImplicit false
noncomputable section

namespace FlashProve.Compiler
open VerifiableInference

variable {Name α β Secret Weights Safeguard Verdict : Type} [DecidableEq Name]

omit [DecidableEq Name] in
theorem Strategy.always_salted {property : β → Prop} : ∀ (strategy : Strategy Name β) (salts), (strategy.salted salts).Always property ↔ strategy.Always property
  | .done _, _ => .rfl
  | .message _ next, _ | .oracle _ _ _ next, _ | .answer _ _ _ next, _ => always_salted next _
  | .coins _ next, _ | .draw _ next, _ => forall₂_congr fun values _ => always_salted (next values) _
  | .work _ next, _ => forall_congr' fun found => always_salted (next found) _

variable {salts salts' : Salts} (same : ∀ index, (salts index).length = (salts' index).length)
include same

omit same
variable {T : ServiceTypes} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {Secrets Report : Type} {Tape : T.Mode → Type}

theorem length_zeroSalts {trees leaves first table} (mem : table ∈ (saltLaw trees leaves first).support) (index) :
    (zeroSalts first index).length = (table index).length := (by simp [zeroSalts, littleEndian] : _ = _).trans (length_tableOver mem).symm

end FlashProve.Compiler
