-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the descent. -/
import Prover.Descent
noncomputable section
namespace Readable.Direct
variable [Setting] {ω : World}
@[den] theorem den_notLate {α β} [Sem α β] {x : P α} {v} : den ω x v → den ω (notLate x) v := fun h =>
  den_read fun _ le _ _ m => ⟨v, by rw [m.plain.1]; exact Sem.mono le h, fun _ => rfl⟩
@[den] theorem den_scriptKey : den ω scriptKey V.fresh := den_read fun _ _ _ _ m => ⟨_, by rw [m.plain.1]; exact den_fresh, fun _ => rfl⟩
@[den] theorem den_numeral {α β} [Sem α β] {a n : ℕ} {x y : α} {u v} {_ : Decidable (a = n)} : den ω x u → den ω y v →
    den ω (dite (a = n) (Eq.ndrec_symm (motive := fun _ => α) x) fun _ => y) (if a = n then u else v) := by
  intro h g; by_cases e : a = n
  · subst e; simpa [Eq.ndrec_symm] using h
  · simpa [e] using g
twin Descent.empty
twin Registered.tree Registered.kept registerRows Tree.register
twin takeRows claimRows closeRows
twin isLarge
twin heldBack
twin unevaluated
twin addTerms
twin takeTerms
twin newDraw
twin Atom.plural batchInWholes
twin batchIn
twin tellUnder tell
twin summedUp
twin addAlike
twin TermOf.vector
twin TermOf.parted
twin sharedRowValues claimForm
twin handOn
twin planMove
twin age
twin moveAll
def V.endToss : V Unit := fun k s => k () { s with unread := none }
@[den] theorem den_endToss : den ω endToss V.endToss := acts fun _ _ _ _ _ _ m run => by
  cases run; exact ⟨rfl, _, _, by exact rfl, by exact { m with unread := ⟨m.unread.1, m.unread.2.1, rfl, m.unread.2.2.2⟩ }, fun _ => .inl rfl⟩
twin followLine follow
twin followChosen descend
twin TermOf.largest
twin closeLarge
end Readable.Direct
