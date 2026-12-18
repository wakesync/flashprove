-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the descent. -/
import Prover.Modular.Descent
noncomputable section
namespace Readable.Direct.Mod
twinM Table.newRowValues keep rowValues
variable [Setting] {ω : World}
@[denM] theorem den_formWeights {f : Form} {n} : den ω (f.weights n) (Form.exactWeights.V f n) :=
  den_congr (den_app (den_app Form.exactWeights.den (den_refl ω _)) (den_refl ω _) :) fun _ _ _ ⟨_, _, i⟩ => by
    simp [Form.weights, lateFactors, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, i.late.1]
@[denM] theorem den_scriptKey : den ω scriptKey (pure (2 ^ 40 + Setting.number)) :=
  den_read fun _ _ _ _ ⟨_, _, i⟩ => ⟨_, by rw [i.late.1, ← i.q.1]; exact den_pure rfl, fun _ => rfl⟩
@[denM] theorem den_noWholes {a b} : den ω (batchInWholes a b) fun _ _ _ _ _ _ => V.fail :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => fun _ _ s _ _ _ _ _ _ ⟨_, _, i⟩ run => by
    have e : notLate cards s = .error "not in a late claim" s := by simp [notLate, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, i.late.1]; rfl
    simp only [batchInWholes, liftM, monadLift, MonadLift.monadLift, bind, StateT.bind, StateT.lift, EStateM.bind, e] at run; cases run
@[denM] theorem den_numeral {α β} [Sem α β] {a n : ℕ} {x y : α} {u v} {_ : Decidable (a = n)} : den ω x u → den ω y v →
    den ω (dite (a = n) (Eq.ndrec_symm (motive := fun _ => α) x) fun _ => y) (if a = n then u else v) := by
  intro h g; by_cases e : a = n
  · subst e; simpa [Eq.ndrec_symm] using h
  · simpa [e] using g
twinM Descent.empty
twinM claimRows
twinM isLarge
twinM heldBack
twinM unevaluated
twinM addTerms
twinM takeTerms
twinM newDraw
twinM batchIn
twinM TermOf.weights summedUp
twinM addAlike
twinM TermOf.vector
twinM TermOf.parted
twinM sharedRowValues claimForm
twinM Atom.plural handOn
twinM planMove
twinM age
twinM moveAll
twinM followLine follow
twinM followChosen
end Readable.Direct.Mod
