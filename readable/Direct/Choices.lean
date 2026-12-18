-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Whole lists of choices. -/
import Direct.Transcript
import Direct.Quiet
noncomputable section
namespace Readable.Direct
def V.choicesOf : V (List (List ℕ)) := V.choice >>= fun l => pure (Denumerable.ofNat _ l.sum)
theorem makes_choice : Makes V.choice fun _ => True := fun _ => .choice
theorem makes_fresh : Makes V.fresh fun _ => True := fun _ => Gives.fresh.mono fun _ _ _ _ => trivial
theorem makes_choicesOf : Makes V.choicesOf fun _ => True := makes_choice.bind fun _ _ => .pure trivial
theorem makes_know {P} : Makes (V.know P) fun _ => P := fun n s _ e => .given fun _ h => .leaf ⟨(), n, le_rfl, h.1, by subst e; rfl⟩
variable [Setting] {ω : World}
@[den] theorem den_choicesOf {k} : den ω (choicesOf k) V.choicesOf := fun _ _ s _ _ _ _ _ _ means run go => by
  cases run; exact .any [Encodable.encode (s.choices.getD k [])] (go _ le_rfl _ _ (Same.iff.2 (by simp)) means)
@[den] theorem den_setChoices {k x} : den ω (setChoices k x) (pure ()) := fun _ _ _ _ _ _ _ _ _ means run go => by
  cases run; exact go _ le_rfl _ _ rfl { means with }
@[den] theorem den_choicesAhead {name} : den ω (choicesAhead name) V.choice :=
  fun _ _ _ _ _ _ _ _ _ means run go => by cases run; exact .any _ (go _ le_rfl _ _ (den_refl ..) means)
end Readable.Direct
