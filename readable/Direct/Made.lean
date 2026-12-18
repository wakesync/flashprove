-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- One key of the text, for any function: from what its pages show to a valid key with plans. -/
import Direct.Keyed
import Direct.HonestTop
import Direct.Once
import KL.FinalOnceTaken
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge Direct Roll
variable (x : Inputs) (passes : Program → Bool) (K : Key) (N : Labels) (L : Bridge.Setup)
/-- The key of these inputs, in form, with checked circuits and the text's layout. -/
structure Inputs.Made : Prop where
  (key : key x passes = .ok K) (formed : K.listing.Formed N L) (seats : x.Seated) (twinned : x.Twinned) (numbers : K.Numbers)
  checked : ∀ P, passes P → ∀ c ∈ P.circuit, c.compiles (P.handed c) P.data (N.files c.file)
  layout : L.lineup = x.lineup ∧ ∀ T, x.texts = .ok T → T.layout = some L.toLayout
def Variant.Sealed (v : Variant) : Prop := v.Valid ∧ (v.kept.sealed []).isSome ∧ v.files.RowsApart
def Variant.Plans (v : Variant) (P : Scrolls) (restricted := false) : Prop := v.key.Lends v.labels v.picks v.asides P ∧
  ∀ X ∈ [P, Statements.withCommonTape P], Key.Served v.files.schedules X ∧ v.Planned X restricted
variable {x K N L} {J : Roll.Job} {M : Meaning} {further} (k : x.Made (Program.compiles (Labels.files N)) K N L)
include k
theorem Inputs.Made.sound (once : ∀ T, x.texts = .ok T → T.modelFrame.rows.sum ≠ 0 ∧ T.guardFrame.rows.sum ≠ 0 →
      ProvesOnce T.modelProof T.modelFrame M.Format ∧ ProvesOnce T.guardProof T.guardFrame M.Shaped) (batch :
        K.listing.Shows N L J M) :
    K.listing.Sound N L J M := have n := k.numbers
  ⟨Inputs.once_sound k.key k.formed.tidy (key_formed (H := {}) k.seats k.twinned k.key n.1 n.2.2.2 fun _ =>
    rfl).2.1 (n.2.2.2 · |>.1) once,
    batch⟩
theorem Inputs.Made.plans {mask mark} (proved : x.Proved K N L J M mask) (masks : x.Masks J mask) : let K := K.listing; let U := (K.slim N).unfed
    let v := K.variant N L J M further; let T := v.files.schedules; v.Valid → J.Placed U L ∧ J.Lists K N ∧ Blind (K.slim N) M →
    (∀ X, Key.Served T X → let P := X.core T.pair
      P.promised = [(J.vow U L).add (Job.mine U)] ∧ P.promisedOnce = [] ∧ P.guard.promisedOnce = [] → v.Planned X mark) →
    ∃ X, v.Plans X mark ∧ K.Voiced x N L J M X := fun valid laid planned =>
  let ⟨_, z, y, ⟨keeps, vows⟩, served, voiced⟩ :=
    key_planned k.checked k.seats k.twinned k.key proved masks k.numbers valid.passes.toRuns laid.1 laid.2.1 laid.2.2
  ⟨y.scrolls, ⟨⟨_, _, keeps, ⟨z⟩, y, vows, rfl⟩, fun X m => ⟨(served X m).1, planned X (served X m).1 (served X m).2⟩⟩, voiced⟩
end Readable
