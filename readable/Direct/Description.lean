-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Keys of the text as a verifier description. -/
import Direct.Labels
import Statements.Code.Provider
noncomputable section
namespace Readable
open KL KL.Klv KL.Final
/-- A key with all that its papers take. -/
structure Variant where
  (key : Key) (labels : Labels) (picks : Hiding) (asides : Asides) (layout : Bridge.Setup) (further : Option (Says.Further × String))
namespace Variant
variable (v : Variant)
abbrev files : PublicFiles := v.key.files v.labels v.picks v.asides v.layout v.further
abbrev kept : Kept := v.key.kept v.labels v.picks
/-- **What a key owes.** -/
structure Valid : Prop where
  passes : v.key.Passes v.labels v.picks v.asides v.layout
  agrees : v.key.Agrees v.labels v.picks v.asides v.layout v.further
  fits : Once.Proof.BatchFits (v.key.slim v.labels) (v.key.ready v.labels v.picks) ∧ v.kept.formedOnce
def Planned (X : Scrolls) (restricted := false) : Prop := Cards.Rooms.passing v.files.schedules ⟨[], [], []⟩ v.layout [] [] X (2 ^ 51) v.key.shared restricted (v.further.map (·.1))
end Variant
/-- **Keys on the same commitments.** -/
structure Described where
  last : ℕ
  few : last < 32
  variant : Fin (last + 1) → Variant
  valid : ∀ i, (variant i).Valid
  indexes : Function.Injective fun i => (variant i).labels.batchIndexLabel
  alike : ∀ i, (variant i).files.toFiles.Alike (variant 0).files.toFiles
  settings : ∀ i, (variant i).further.map (·.1) = (variant 0).further.map (·.1)
  apart : ∀ i j, let a := (variant i).labels.batchLabel; let b := (variant j).labels.batchLabel; a.length = b.length ∧ (a = b → i = j)
  one : (variant 0).files.functions.length = 1
namespace Described
variable (d : Described)
theorem modelled : (Statements.constrainedModelOf (d.variant 0).files).isSome := by
  obtain ⟨_, e⟩ := List.length_eq_one_iff.1 d.one; rw [Statements.constrainedModelOf, e]; rfl
theorem whole (i) : (⟨(d.variant i).files.toFiles, (d.variant i).further, (d.variant (.ofNat _ i)).key.shared⟩ : PublicFiles) = (d.variant i).files := by rw [Fin.ofNat_val_eq_self]; rfl
def parsed : Statements.ParsedVerifierDescription :=
  { d with
    toConstrainedModel := Option.get _ d.modelled
    contents i := (d.variant i).files.toFiles, settings i := (d.variant i).further, sharedSlots k := (d.variant (.ofNat _ k)).key.shared
    valid := by
      simp only [d.whole]
      have formed i := (d.valid i).passes.formed (d.valid i).agrees (d.valid i).fits.1 (d.valid i).fits.2
      refine ⟨fun i => ((d.valid i).passes.setup (d.valid i).agrees).accepted, fun i => (d.valid i).passes.listed, fun i => ⟨(formed i).1, (formed i).2, fun j e => ?_⟩, d.alike⟩
      cases d.indexes e; exact ⟨rfl, fun _ => (formed i).1.1.rows_alike _⟩
    sameSettings := d.settings
    gives := (Option.some_get _).symm
    beyond k := congrArg (d.variant · |>.key.shared) (Fin.ext (Nat.mod_mod ..).symm) }
theorem variant_eq (i) : (d.parsed.variant i).toPublicFiles = (d.variant i).files := d.whole i
theorem ahead (i) : ∃ R ∈ (d.parsed.variant i).ahead (), (d.variant i).kept = keptOf (d.parsed.contents i).schedules R :=
  ⟨_, d.variant_eq i ▸ (d.valid i).passes.ahead (d.valid i).agrees, rfl⟩
/-- The plans of each key pass, and they fit those of the first. -/
theorem planned {X : Fin (d.last + 1) → Scrolls} {marks : Fin (d.last + 1) → Bool} (total : ¬marks 0) (each : ∀ i, (d.variant i).Planned (X i) (marks i) ∧ honestLinks (d.variant i).files.schedules (X i) ∧ (X i).fills = [])
    (kind : ∀ i, (d.variant i).key.shared = !(d.variant i).files.schedules.lists.isEmpty) : let P i := (X i).plans (d.variant i).files.schedules.pair
    (∀ i, [(P i).slots, (P i).size, (P i).guard.slots, (P i).guard.size] = [(P 0).slots, (P 0).size, (P 0).guard.slots, (P 0).guard.size] ∧ (P i).opens ≤ (P 0).opens) →
    d.parsed.rooms.Planned X marks := fun fit => ⟨by
  let P i := (X i).plans (d.variant i).files.schedules.pair
  refine ⟨fun i => (marks i, [(P i).slots, (P i).size, (P i).guard.slots, (P i).guard.size], (P i).opens, []), fun i => ?_, decide_eq_true ?_⟩
  · have a : (d.parsed.rooms.kit X marks i).within d.parsed.rooms.ground = (d.variant i).files.schedules :=
      congrArg₂ (fun model guard => { (d.variant i).files.schedules with model, guard }) (d.alike i).programs.1.symm (d.alike i).programs.2.1.symm
    have b : (d.parsed.rooms.kit X marks i).set d.parsed.rooms.ground = (d.variant i).layout := congrArg (Bridge.Setup.mk · _) (d.alike i).layout.symm
    rw [Cards.Rooms.drafted, a, b, ← kind i, if_pos, show (d.parsed.rooms.kit X marks i).plans = X i from rfl, (each i).2.2]; rfl
    exact (each i).1
  · rw [List.ofFn_succ]; rintro _ ⟨⟩
    exact ⟨total, List.forall_mem_cons.2 ⟨⟨rfl, le_rfl, nofun⟩, List.forall_mem_ofFn_iff.2 fun i => ⟨(fit _).1, (fit _).2, nofun⟩⟩⟩,
  fun i => ⟨(each i).2.1, (congrArg (·.shared) (d.whole i)).trans (kind i)⟩⟩
end Described
end Readable
