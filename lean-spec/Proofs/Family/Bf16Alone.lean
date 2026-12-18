-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf16.Spares
import Sets.Bf168KAlone.Root
import Sets.Bf16Alone.Root
import Proofs.Family.Afloat

/-! The sets on the weights in bf16 that serve no long requests. -/
noncomputable section
namespace Sets
open KL Readable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def Bf16Alone.fleet : OpenFamily.Fleet :=
  { mark := "f88414ecc176c08c3999330cf51d58d07abb423eb80a167b02a7476984915435".toUTF8.toList, root := Bf16Alone.rooted, proofs := 10341
    sizes g := bif g then [2 ^ 28, 2 ^ 23, 2 ^ 20, 8] else [2 ^ 32, 57 * 2 ^ 24, 2 ^ 20, 5760]
    head _ := Bf16Alone.family, model _ := Bf16Alone.floats 0
    free := Floats.spares _ (.tail _ (.head _)), marked := by rw [digest_eq]; decide +kernel }
theorem Bf16Alone.sails : Bf16Alone.family.Sails (Bf16Alone.floats 0) Bf16Alone.fleet ⟨15, 2, 5, 2⟩ :=
  ⟨Bf16Alone.owes.afloat, Bf16Alone.weighs, Bf16Alone.named, fun _ => Bf16Alone.roots _, Bf16Alone.wholes 0 (by decide), by kern⟩
theorem Bf168KAlone.sails : Bf168KAlone.family.Sails (Bf168KAlone.floats 0) Bf16Alone.fleet ⟨16, 2, 5, 2⟩ :=
  ⟨Bf168KAlone.owes.afloat, Bf168KAlone.weighs, Bf168KAlone.named, fun _ => Bf168KAlone.roots _, Bf168KAlone.wholes 0 (by decide), by kern⟩
end Sets
