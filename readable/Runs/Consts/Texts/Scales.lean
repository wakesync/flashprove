-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Scales are private just if an entry of the constants is. -/
import Consts.Texts.Copies
namespace Texts
open KL.Dsl
def hides (x : Value) : Bool := x.parts.any fun | .atom (.text s) => s = "private" | _ => false
theorem hides_eq (x : Value) : decide (.atom (.text "private") ∈ x.parts) = hides x := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, hides, List.any_eq_true]
  exact ⟨fun m => ⟨_, m, rfl⟩, fun ⟨y, m, e⟩ => by split at e; exacts [of_decide_eq_true e ▸ m, nomatch e]⟩
def scaledBy (f : List (String × Value) → Bool) (s : Spec) (contents : List (String × Value)) : Bool := s.families.all fun family => let m := s.proves.elim family family.variant
  (m.field "scales" = .secret : Bool) = (m.field "constants").keys.any fun d => f ((contents.lookup d).elim [] (·.fields))
abbrev scaled := scaledBy (·.any (.atom (.text "private") ∈ ·.2.parts))
theorem scaled_eq : scaled = scaledBy (·.any (hides ·.2)) := by simp only [scaled, hides_eq]
#lift hides scaledBy
end Texts
