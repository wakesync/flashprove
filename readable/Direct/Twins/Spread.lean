-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twin of the seating of long requests. -/
import Direct.Twins.Seating
import Protocol.Long.Batch
noncomputable section
namespace Readable.Direct
open Model Long
@[den] theorem den_seating [Setting] {ω a b c d d' e e' f f' g g' h h' i i' j j' k k' l} : den ω d d' → den ω e e' → den ω f f' → den ω g g' →
    den ω h h' → den ω i i' → den ω j j' → den ω k k' → den ω (Seating.mk a b c d e f g h i j k l) ⟨a, b, c, d', e', f', g', h', i', j', k', l⟩ :=
  fun d e f g h i j k => ⟨den_refl .., den_refl .., den_refl .., d, e, f, g, h, i, j, k, rfl, trivial⟩
twin spread
end Readable.Direct
