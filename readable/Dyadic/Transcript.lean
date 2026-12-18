-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules for the quiet steps of the transcript. -/
import Dyadic.Tags
import Direct.Choices
noncomputable section
namespace Readable.Direct.Dy
open KL
inheritD parameters cards choice require fresh inClass choicesOf setChoices foretell
variable [Setting] {ω : World} {name : String} {shape : List ℕ} {α β γ : Type}
/-- A step with the meaning of its result turned. -/
theorem den_turn [Direct.Sem α β] [Sem α γ] {m : P α} {v : V β} (f : β → γ) (h : Direct.den ω m v)
    (g : ∀ ω (a : α) b, Direct.den ω a b → den ω a (f b)) : den ω m (v >>= fun b => pure (f b)) :=
  fun ω' le s st a s' _ last result means run go => h ω' le s st a s' _ last result means run fun _ l _ _ d n => go _ l _ _ (g _ _ _ d) n
@[denD] theorem den_throw [Sem α β] : den ω (EStateM.throw name : P α) V.fail := @Direct.den_throw _ _ _ _ _ (Sem.out _)
@[denD] theorem den_classOnly [Sem α β] {m : P α} {v : V β} : den ω m v → den ω (classOnly m) (V.classOnly v) :=
  @Direct.den_classOnly _ _ _ _ (Sem.out _) _ _
theorem den_hint {a : α} {f} : den ω (hint name a) (V.ghost f) := Direct.den_hint
def V.given (shape : List ℕ) (x : Main.Given) : V LeafV := Direct.V.given shape x >>= fun y => pure (.of y)
@[denD] theorem den_given {u} : den ω (given name shape u) (V.given shape u) := den_turn _ Direct.den_given fun _ _ _ => den_of
theorem makes_given {u} : Makes (V.given shape u) (· = .of ⟨⟨shape, listed shape u⟩, none⟩) :=
  fun n _ _ e => .given fun _ h => .leaf ⟨_, n, le_rfl, rfl, by subst e h; rfl⟩
def ArrV.toP (a : ArrV) : Direct.ArrV := ⟨a.shape, Dya.into _ ∘ a⟩
theorem den_entryP {e : List Ix → Ex} {f} (h : den ω e f) : Direct.den ω e (Dya.into _ ∘ f) := fun _ l _ _ g => (h _ l _ _ g).toP _
theorem den_arrP {a : Arr} {b} (h : den ω a b) : Direct.den ω a b.toP := ⟨h.1, den_entryP h.2⟩
/-- Definitions are over the prime. -/
def V.define (a : ArrV) : V LeafV := pure (.of ⟨⟨a.shape, clip (tops a.shape) a.toP⟩, none⟩)
@[denD] theorem den_define {a b} (h : den ω a b) : den ω (define name a) (V.define b) :=
  den_turn (m := monadLift (define name a)) LeafV.of (Direct.den_define (den_arrP h)) fun _ _ _ => den_of
def V.newTag (x : Values → Values) : V TagV := V.fresh >>= fun n => pure ⟨some n, x⟩
theorem den_newTag (u) : den ω newTag (V.newTag u) := fun _ _ _ _ _ _ _ _ _ m run go =>
  tagged_by (note u) m run fun _ l i _ e n => go _ l ⟨i, u⟩ _ (by rw [e.1]; exact ⟨rfl, by rintro _ ⟨⟩; exact e.2⟩) n
instance [Sem α β] : Sem (Exactly α) β := ⟨fun ω a => den ω a.get, Sem.mono⟩
instance [Sem α β] [Inhabited α] [Inhabited β] [Defaults α] : Defaults (Exactly α) := ⟨Defaults.den (α := α)⟩
@[denD] theorem den_exactly [Sem α β] {a : α} {b} : den ω a b → den ω (Exactly.mk a) b := id
@[denD] theorem den_exactlyGet [Sem α β] {a : Exactly α} {b} : den ω a b → den ω a.get b := id
inheritD digits
twinD Arr.size Arr.padded constants
end Readable.Direct.Dy
