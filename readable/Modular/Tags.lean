-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules for tags. -/
import Modular.Assoc
noncomputable section
namespace Readable.Direct.Mod
variable [Setting] {ω : World}
def TagV.Same (s t : TagV) : Prop := s.number = t.number ∧ (s.number ≠ none → s.meant = t.meant)
@[denM] theorem den_noTag : den ω (Tag.mk none) ⟨none, 0⟩ := ⟨rfl, nofun⟩
@[denM] theorem den_tagNumber {s : Tag} {t} : den ω s t → den ω s.number t.number := fun h => Same.iff.2 h.1
open Classical in
@[denM] theorem den_tagEq {s s' : Tag} {t t'} : den ω s t → den ω s' t' → den ω (s == s') (decide (t.Same t')) := fun h g => by
  obtain ⟨s⟩ := s; obtain ⟨s'⟩ := s'
  refine Bool.eq_iff_iff.2 (beq_iff_eq.trans (.trans ⟨fun e => ?_, fun e => congrArg _ (h.1.trans (e.1.trans g.1.symm))⟩ decide_eq_true_iff.symm))
  cases e; refine ⟨h.1.symm.trans g.1, fun e => ?_⟩
  obtain ⟨n, e⟩ := Option.ne_none_iff_exists'.1 (h.1 ▸ e); exact (h.2 n e).one (g.2 n e)
end Readable.Direct.Mod
