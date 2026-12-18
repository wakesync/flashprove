-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A batch in bf16: what its seating and function have to be. -/
import Floats.Computes
import Floats.Heard
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge Direct Roll Model Bfloat
variable [M : Bfloat]
@[reducible] instance : Stored := ⟨stackFrame, 1024, 4, 3, true, 2048⟩
/-- **The function's stages are the job's rules.** -/
structure FloatKind (recv : Receiving) (L : Bridge.Setup) (J : Roll.Job) : Prop where
  (laid : L.toLayout = Bfloat.laidOut kinds [] oracles) (fit : Bfloat.Fit ∧ guardFits) (format : ∀ w, J.b.Format w →
  Dy.whole.Format w)
  (lines : Dy.whole.ends.lines = volume embeddingLines) (even : M.terms.prompted.isSome → 2 ∣ M.slots)
  (cut : 8 * 4 * 1024 ∣ M.rowLength)
  twins : ∀ [Setting] m, Setting.layout = J.lay m → Makes seating.V fun Q => Q.Like names position recv ∧ ∃ G T, Relays Q G T ∧
    Dy.Computes { J.b with data := J.b.data ++ J.E m } J.met J.kept {} G T Dy.Bfloat.function.V
theorem Bfloat.seats : RunsTo seating fun Q => Q.names = names ∧ Q.rows = position ∧ Q.parts = 1 := by
  unfold seating names; split
  exacts [fun _ _ _ e => let ⟨_, _, e⟩ := ok_map.1 e; e ▸ ⟨rfl, rfl, rfl⟩, .pure ⟨rfl, rfl, rfl⟩]
end Readable
