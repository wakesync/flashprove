-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf1616K128KTotals.Family
import Proofs.Family.Bf16

/-! Long requests on the weights in bf16. -/
open Readable
theorem Readable.OpenFamily.Long.afloat {F : OpenFamily} {M} (h : F.Long M) (s : @Bfloat.supported (M 0).toBfloat) : F.Afloat (M 0).toBfloat :=
  let ⟨⟨_, _, u⟩, _⟩ := h.inputs 0; let _ := M 0; let ⟨_, _, t⟩ := u.texts
  ⟨⟨⟨_, _, t.1⟩, t.2⟩, ⟨_, _, _, .inr ⟨_, u.1.1⟩⟩, ⟨u.2.1, s⟩, h.asked, fun _ _ => by rw [h.job.1]; exact congrArg (·.2) (h.job.2 ..), h.done certificates⟩
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Sets.Bf1616K128K.sails : family.Sails (shape 0).toBfloat Bf16.fleet ⟨14, 1, 3, 2⟩ :=
  ⟨owes.afloat supported, weighs, named, roots, wholes 0 (by decide), by kern⟩
namespace Sets.Bf1616K128KTotals
theorem sails : family.Sails (Bf1616K128K.shape 0).toBfloat Bf16.fleet ⟨14, 1, 3, 2⟩ := have h := Bf1616K128K.sails
  ⟨owes.afloat Bf1616K128K.supported, h.weighs, h.named, fun _ => h.roots _, h.whole, h.tests⟩
theorem repeats : sails.entrant.Repeats Bf1616K128K.sails.entrant := fun x y _ i j e => by
  obtain rfl : i.castLE (by decide) = j := Fin.ext e
  exact @OpenFamily.Done.variant_eq _ x _ _ y (@sails.done x _) (@Bf1616K128K.sails.done y _) _ _ _ ⟨rfl, rfl, rfl⟩
end Sets.Bf1616K128KTotals
