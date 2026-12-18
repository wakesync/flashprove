-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A set of rooms, and what its keys owe at some files. -/
import Direct.Suite
import Direct.Tested
import Direct.HonestTop
import Direct.RoomLabels
import Emit.Room
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Says Direct Roll
structure Roster where
  last : ℕ
  (few : last < 32) (room : Fin (last + 1) → Room) (spec : Statements.Spec) (parameters : Statements.ProtocolParameters) (entry : Fin (last + 1) → Dsl.Value)
  (most : ℕ) (places : Bool → ℕ × ℕ × ℕ) (further : Option Further)
  restricted : ℕ → Bool := fun _ => false
  plain : spec.blocks.length ≤ 1 ∧ Statements.readsPlainly spec ∧ spec.judging = none
  entries : ∀ k, k ∈ (parameters.value.field "keys").items ↔ ∃ i, entry i = k
  apart : ∀ i, (room i).Apart ∧ ∀ j, (room i).inputs.batchFile = (room j).inputs.batchFile → i = j
namespace Roster
variable (S : Roster) (files : ℕ → ByteArray)
abbrev stated (i : Fin (S.last + 1)) : Dsl.Inputs := ⟨S.spec.toSpec, S.parameters.value, S.entry i, [], S.spec.contents⟩
abbrev variant (i : Fin (S.last + 1)) (K : Key) (J : Roll.Job) (M : Meaning) : Variant := let r := S.room i; K.variant (r.labels files K) r.setup J M (S.further.map (·, r.text))
structure Parts where
  (key : Fin (S.last + 1) → Key) (job : Fin (S.last + 1) → Roll.Job) (meaning : Fin (S.last + 1) → Meaning) (plans : Fin (S.last + 1) → Scrolls)
def Parts.variant {S : Roster} (x : S.Parts) (files : ℕ → ByteArray) (i : Fin (S.last + 1)) : Variant := S.variant files i (x.key i) (x.job i) (x.meaning i)
/-- **All that the keys owe.** -/
structure Built extends S.Parts where
  certs : Certificates
  expands : ∀ i, (S.room i).key files = .ok (key i)
  counts : ∀ i, let b := (key i).batch.counts; max b.first b.second ≤ S.most ∧ (i = 0 → b.first = S.most) ∧ ∀ g, (key i).places g = S.places g
  formed : ∀ i, let v := toParts.variant files i; v.key.Formed v.labels v.layout ∧ Snug (v.key.slim v.labels) v.layout ∧ v.files.functions.length = 1
  tied : ∀ i, (toParts.variant files i).Tied (S.stated i) (S.room i).text
  valid : ∀ i, let v := toParts.variant files i; v.Valid ∧ (v.kept.sealed []).isSome ∧ v.files.RowsApart
  served : ∀ i, let v := toParts.variant files i; v.key.Lends v.labels v.picks v.asides (plans i) ∧
    ∀ X ∈ [plans i, Statements.withCommonTape (plans i)], Key.Served v.files.schedules X ∧ v.Planned X (S.restricted i)
  speaks : ∀ i, let v := toParts.variant files i; v.key.Speaks (S.room i).inputs v.labels v.layout (job i) (meaning i) v.picks v.asides (plans i)
  signed : ∀ i, ∀ X ∈ [plans i, Statements.withCommonTape (plans i)], X.signed (toParts.variant files i).files.schedules.pair
  alike : ∀ i, let v := toParts.variant files; (v i).labels.named = (v 0).labels.named ∧ (v i).files.toFiles.Alike (v 0).files.toFiles
namespace Built
variable {S files} (b : S.Built files)
def suite : Suite :=
  { S, b with
    variant := b.variant files, text i := (S.room i).text
    valid i := (b.valid i).1, indexes i j e := (S.apart i).2 j (Room.batch_inj (S.apart i).1 (S.apart j).1 (.inr e)), alike i := (b.alike i).2, named i := (b.alike i).1.symm
    settings _ := by simp only [Parts.variant, Option.map_map, Function.comp_def], apart i j := ⟨Room.length_batch.trans Room.length_batch.symm, fun e => (S.apart i).2 j (Room.batch_inj (K := b.key i) (K' := b.key j) (S.apart i).1 (S.apart j).1 (.inl e))⟩
    one := (b.formed 0).2.2, formed i := let f := (b.formed i).1; ⟨f.tidy.sees f.coded f.spans.2, (b.valid i).2⟩ }
abbrev papered : Papered := b.suite.papered fun _ => .empty
abbrev closed : Proofs.Closed := b.papered.toClosed
theorem serves : b.suite.Served S.restricted := fun i => ⟨by
  have k i := ((b.formed i).1.budget.measured (N := (b.variant files i).labels) (A := (b.variant files i).asides)).2.2.sums.2.2.2
  refine (max_le_max (k i).1.le (max_le ((Nat.le_add_left ..).trans_eq (k i).2) (Nat.zero_le _))).trans ((b.counts i).1.trans ?_)
  exact (((k 0).1.trans ((b.counts 0).2.1 rfl)).ge).trans (le_max_left ..), fun X m => ((b.served i).2 X m).imp_right (⟨·, b.signed i X m⟩)⟩
end Built
end Roster
end Readable
