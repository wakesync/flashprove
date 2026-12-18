-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a page. -/
import Direct.Twins.BinaryClaim
import Direct.TensorRules
import Protocol.Fingerprint
noncomputable section
namespace Readable.Direct
open KL
section
variable [Setting] {ω : World} {α β α' β' : Type} [Sem α β] [Sem α' β'] {k : Factors α} {l : Factors β}
instance : Sem (Factors α) (Factors β) := ⟨fun ω k l => den ω (k.b1, k.b2, k.d, k.c1, k.c2) (l.b1, l.b2, l.d, l.c1, l.c2), Sem.mono⟩
@[den] theorem den_fiveFactors {a b c d e : α} {a' b' c' d' e' : β} : den ω a a' → den ω b b' → den ω c c' → den ω d d' → den ω e e' →
    den ω (Factors.mk a b c d e) ⟨a', b', c', d', e'⟩ := fun a b c d e => ⟨a, b, c, d, e⟩
@[den] theorem den_b1 : den ω k l → den ω k.b1 l.b1 := (·.1)
@[den] theorem den_b2 : den ω k l → den ω k.b2 l.b2 := (·.2.1)
@[den] theorem den_d : den ω k l → den ω k.d l.d := (·.2.2.1)
@[den] theorem den_c1 : den ω k l → den ω k.c1 l.c1 := (·.2.2.2.1)
@[den] theorem den_c2 : den ω k l → den ω k.c2 l.c2 := (·.2.2.2.2)
@[den] theorem den_foldrM {f : α → α' → P α'} {g a b} {l : List α} {m : List β} (h : den ω f g) (u : den ω a b) (v : den ω l m) :
    den ω (l.foldrM f a) (m.foldrM g b) := by unfold List.foldrM; twin
def _root_.Readable.Factors.mapV (k : Factors β) (f : β → V β') : V (Factors β') :=
  return ⟨← f k.b1, ← f k.b2, ← f k.d, ← f k.c1, ← f k.c2⟩
@[den] theorem den_factorsMapM {f : α → P α'} {g} (h : den ω k l) (u : den ω f g) : den ω (k.mapM f) (l.mapV g) := by
  unfold Factors.mapM Factors.mapV; twin
end
twin_structure Printed
twin_structure Fingerprint
end Readable.Direct
