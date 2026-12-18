-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of a batch of long requests, from empty states. -/
import Chain.Twins
import Direct.Twins.Short
noncomputable section
namespace Readable.Chain
open Direct
@[den] theorem den_seating [Setting] {ω a b c d d' e e' f f' g g' h h' i i' j j' k k' l} :
    den ω d d' → den ω e e' → den ω f f' → den ω g g' →
    den ω h h' → den ω i i' → den ω j j' → den ω k k' →
    den ω (Seating.mk a b c d e f g h i j k l) ⟨a, b, c, d', e', f', g', h', i', j', k', l⟩ :=
  fun d e f g h i j k => ⟨den_refl .., den_refl .., den_refl .., d, e, f, g, h, i, j, k, rfl, trivial⟩
twin Chain.seating
variable [M : Far]
def body [Seating] (own : String → Own) : F (List OwnCheck) := (stages own).run' ({}, {}) |>.run' {}
variable [Setting] (Q : Seating.V)
def body.V (own : String → Own) : FV (List OwnCheck.V) := (Dy.Chain.stages.V Q own).run'
  (⟨#[], [], [], [⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩], [], [], [], []⟩, ⟨[], #[], [], [], []⟩) |>.run' ⟨[], [], [], [], [], [], ()⟩
theorem body.den {ω} : den ω (@body _) body.V := fun _ _ _ _ q _ l _ _ e =>
  den_run' (Dy.den_run' (Dy.Chain.stages.den _ le_rfl _ _ q _ l _ _ e) (by twinD)) ⟨.nil, .nil, .nil, .nil, .nil, .nil, rfl, rfl⟩
end Readable.Chain
