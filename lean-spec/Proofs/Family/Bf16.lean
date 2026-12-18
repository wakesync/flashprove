-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf16.Root
import Sets.Bf16.Spares
import Sets.Bf164KClassifier.Root
import Sets.Bf168K.Root
import Sets.Bf168KPacked.Root
import Sets.Bf16Classifier.Root
import Sets.Bf16Packed.Root
import Proofs.Family.Afloat

/-! The sets on the weights in bf16. -/
noncomputable section
namespace Sets
open KL Readable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def Bf16.fleet : OpenFamily.Fleet :=
  { mark := "39b3bb9138c64e47c6402c8ca714fe70c8b0458ce5045c9ce3f4eaec26f86bd9".toUTF8.toList, root := Bf16.rooted, proofs := 10341
    sizes g := bif g then [2 ^ 28, 2 ^ 23, 2 ^ 20, 8] else [2 ^ 32, 57 * 2 ^ 24, 2 ^ 20, 5760]
    head k := if k = 4 then Bf16Classifier.family else Bf16.family, model k := if k = 4 then Bf16Classifier.floats 0 else Bf16.floats 0
    free := Floats.spares _ (.head _), marked := by rw [digest_eq]; decide +kernel }
theorem Bf16.sails : Bf16.family.Sails (Bf16.floats 0) Bf16.fleet ⟨8, 1, 3, 2⟩ :=
  ⟨Bf16.owes.afloat, Bf16.weighs, Bf16.named, fun _ => Bf16.roots _, Bf16.wholes 0 (by decide), by kern⟩
theorem Bf16Packed.sails : Bf16Packed.family.Sails (Bf16Packed.floats 0) Bf16.fleet ⟨9, 1, 3, 2⟩ :=
  ⟨Bf16Packed.owes.afloat, Bf16Packed.weighs, Bf16Packed.named, fun _ => Bf16Packed.roots _, Bf16Packed.wholes 0 (by decide), by kern⟩
theorem Bf16Classifier.sails : Bf16Classifier.family.Sails (Bf16Classifier.floats 0) Bf16.fleet ⟨10, 1, 4, 3⟩ :=
  ⟨Bf16Classifier.owes.afloat, Bf16Classifier.weighs, Bf16Classifier.named, fun _ => Bf16Classifier.roots _, Bf16Classifier.wholes 0 (by decide), by kern⟩
theorem Bf168K.sails : Bf168K.family.Sails (Bf168K.floats 0) Bf16.fleet ⟨11, 1, 3, 2⟩ :=
  ⟨Bf168K.owes.afloat, Bf168K.weighs, Bf168K.named, fun _ => Bf168K.roots _, Bf168K.wholes 0 (by decide), by kern⟩
theorem Bf168KPacked.sails : Bf168KPacked.family.Sails (Bf168KPacked.floats 0) Bf16.fleet ⟨12, 1, 3, 2⟩ :=
  ⟨Bf168KPacked.owes.afloat, Bf168KPacked.weighs, Bf168KPacked.named, fun _ => Bf168KPacked.roots _, Bf168KPacked.wholes 0 (by decide), by kern⟩
theorem Bf164KClassifier.sails : Bf164KClassifier.family.Sails (Bf164KClassifier.floats 0) Bf16.fleet ⟨13, 1, 4, 3⟩ :=
  ⟨Bf164KClassifier.owes.afloat, Bf164KClassifier.weighs, Bf164KClassifier.named, fun _ => Bf164KClassifier.roots _, Bf164KClassifier.wholes 0 (by decide), by kern⟩
end Sets
