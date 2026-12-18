-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The texts of batches have twins. -/
import Direct.TidyKey
import Direct.IndexStart
import Direct.Twins.Batch
import Direct.Twins.Long
import Direct.Twins.Spread
noncomputable section
namespace Readable.Direct
open KL Model
section
variable [M : Outline] {f : Frame} {width file : ℕ} {seating : P Seating} {stages : [Seating] → (String → Own) → Readable.F (List OwnCheck)}
theorem batch_twin [Setting] {g : Frame} {width' limbs u v} (h : Starts f 1) (h' : Starts g 8) (z : indexZ ∈ Setting.shown) (a : den .bare seating u) (b : den .bare @stages v) :
    den .bare (checkedByReaders (proveBatch (f.stack 1 width) (g.stack 8 width') (startIndex file) seating @stages file none limbs))
      (checkedByReaders.V (proveBatch.V (f.stackV 1 width) (g.stackV 8 width') (startIndex.V file ⟨⟨[2], Setting.start indexZ⟩, none⟩) u v file none limbs)) := by
  have i := startIndex.den .bare le_rfl file file rfl _ le_rfl _ _ (den_start (ns := [2]) z (by decide))
  exact den_app checkedByReaders.den (den_app (den_app (den_app (den_app (den_app (den_app (den_app (den_app proveBatch.den (den_stack h)) (den_stack h')) i) a) b) (den_refl ..))
    (show den _ (none : Option (Leaf × Kept)) none by twin)) (den_refl ..))
theorem batchOf_twinned {queryWork work lanesWork g} (h : ∀ [Setting], (∃ u, den .bare seating u) ∧ ∃ v, den .bare @stages v) :
    BatchTwinned (batchOf f width seating @stages queryWork file work lanesWork none 1 g) f.copy g.copy :=
  ⟨_, rfl, fun _ _ _ run e => e ▸ readers_own run, fun a b z => let ⟨⟨_, u⟩, _, v⟩ := h; ⟨_, batch_twin a b (z rfl) u v⟩⟩
end
theorem long_twinned [Model] {plan n queryWork file} : BatchTwinned (Long.batchText plan n queryWork file) modelFrame.copy guardFrame.copy :=
  batchOf_twinned (M := _) ⟨⟨_, by twin⟩, _, by twin⟩
end Readable.Direct
