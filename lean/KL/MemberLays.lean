-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberLays.lean: what each road of the walk owes for its members. -/
import KL.ReadTop
import KL.MemberKit
import KL.MemberLaid
namespace KL.Eval
open Spec (Tensors Twins prime)
/-- The tensors hold a model that runs as M does. -/
def Runs (spec : Dsl.Spec) (w : Tensors) (M : LanguageModel) : Prop := ∃ read ∈ spec.opened w, (eval spec read).Equivalent (eval spec M)
/-- **Each member has tensors in the format**, with what else a layout asks. Their copies on the layout run as it does. -/
def Lays (spec : Dsl.Spec) (Format More : Tensors → Prop) (s : Bridge.Shapes) : Prop :=
  ∀ M, IsMember spec M → ∃ w, ((∀ i k l, 2 * |w i k l| < prime) ∧ Format w ∧ More w) ∧ ∀ w', Format w' → s.Same w' w → (s.Hold w → Twins w' w) → Runs spec w' M
end KL.Eval
