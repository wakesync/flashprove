-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What outputs say, modulo the prime. -/
import Chain.TurnsFit
import Chain.Told
import Dyadic.Twins.Schedule
noncomputable section
namespace Readable.Direct.Dy.Turns
open Readable.Chain
variable [M : Far] [Setting] {y : Model.Output.V}
/-- SaidBy, of tables and arrays. -/
def _root_.Readable.Chain.SaidAt (y : Model.Output.V) (θ : Tabs Dya) (o : String → List ℕ → Dya) : Prop := ∀ p ∈ y.parts, ∀ η, InRange η →
  Vanishes (lack (o y.holder) (o p.1) (p.2.2.val θ) y.first y.groups.flatten p.2.1 η)
theorem _root_.Readable.Chain.SayableBy.toP (h : SayableBy y) : Sayable y.toP :=
  ⟨by simpa [Model.Output.V.toP, Function.comp_def] using h.1, List.forall_mem_map.2 fun p m => (h.2 p m).toP⟩
theorem _root_.Readable.Chain.said_toP (h : SayableBy y) {θ} {o : Arrays} : Said y.toP (tabsP θ) o ↔ SaidAt y θ fun k l => .lift (o k l) := by
  refine List.forall_mem_map.trans (forall₂_congr fun p m => ?_)
  simp only [Vanishes, map_lack, Dya.into_lift, ← tensorVal_toP _ (h.2 p m)]; rfl
end Readable.Direct.Dy.Turns
