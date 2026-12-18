-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Keys of the text with all that they owe make up a closed description. -/
import Direct.Constant
import Direct.HonestKey
import Direct.SameProtocol
import KL.FinalOnceTaken
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Final Roll
structure Suite extends Described where
  (spec : Statements.Spec) (parameters : Statements.ProtocolParameters)
  (text : Fin (last + 1) → String) (entry : Fin (last + 1) → Dsl.Value) (plans : Fin (last + 1) → Scrolls)
  plain : spec.blocks.length ≤ 1 ∧ Statements.readsPlainly spec ∧ spec.judging = none
  entries : ∀ k, k ∈ (parameters.value.field "keys").items ↔ ∃ i, entry i = k
  tied : ∀ i, (variant i).Tied ⟨spec.toSpec, parameters.value, entry i, [], spec.contents⟩ (text i)
  formed : ∀ i, let v := variant i; v.key.Sees v.labels ∧ (v.kept.sealed []).isSome ∧ v.files.RowsApart
  named : ∀ i, (variant 0).labels.named = (variant i).labels.named
namespace Suite
variable (s : Suite) (indexCommitments : Fin (s.last + 1) → ByteArray)
def papered : Papered :=
  { s with
    V := s.parsed, statement := s.text, key := s.entry, indexCommitments, prover := ⟨fun n => s.plans (.ofNat _ n)⟩
    oneBlock := s.plain.1, plain := s.plain.2, keys := s.entries, ties i := (s.tied i).ties.1, stated i := (s.tied i).stated
    kind i := (congrArg (·.shared) (s.whole i)).trans Key.kind
    K i := (s.variant i).key, N i := (s.variant i).labels, H i := (s.variant i).picks, A i := (s.variant i).asides
    is := s.whole, sees i := (s.formed i).1 }
/-- The kept programs, in the form that seals ask. -/
theorem kept (i) : let K := (s.variant i).kept; (∃ R ∈ (s.parsed.variant i).ahead (), K = keptOf (s.parsed.contents i).schedules R) ∧ (K.sealed []).isSome ∧ K.formedOnce ∧ (s.parsed.variant i).RowsApart :=
  ⟨s.ahead i, (s.formed i).2.1, (s.valid i).fits.2, s.variant_eq i ▸ (s.formed i).2.2⟩
/-- Plans serve each key, and the first reads the most places. -/
def Served (marks : ℕ → Bool := fun _ => false) : Prop := let T i := (s.variant i).files.schedules
  ∀ i, Scrolls.opens (T i).pair ≤ Scrolls.opens (T 0).pair ∧ ∀ X ∈ [s.plans i, Statements.withCommonTape (s.plans i)], Key.Served (T i) X ∧ (s.variant i).Planned X (marks i) ∧ X.signed (T i).pair
variable {s}
theorem Served.partly {marks X} (h : s.Served marks) (total : ¬marks 0 ∧ ∀ i, ∃ j, (s.variant j).key.terms = (s.variant i).key.terms ∧ marks j = false)
    (m : ∀ i, X i ∈ [s.plans i, Statements.withCommonTape (s.plans i)]) : Statements.ParsedProverDescription.ShownPartly (V := s.parsed) X marks := have k i := (h i).2 _ (m i)
  ⟨s.planned total.1 (fun i => ⟨(k i).2.1, (k i).1.1.2, (k i).1.2.1.1⟩) (fun _ => Key.kind) fun i => ⟨(k i).1.2.2.2.trans (k 0).1.2.2.2.symm, (h i).1⟩, (k 0).1.1.2, (k 0).1.2.2.1.2.1,
    fun i => (s.tied i).room, (k · |>.2.2), or_iff_not_imp_left.2 fun n => (if_neg n).symm.trans (List.isEmpty_iff.1 (s.tied 0).ties.1.holds), total.2⟩
theorem Served.whole (h : s.Served) (b) : (s.papered b).Whole := ⟨(s.tied 0).free,
  let ⟨a, b, c, d, e, f, _⟩ := h.partly ⟨nofun, (⟨·, rfl, rfl⟩)⟩ fun i => by simp only [papered, Fin.ofNat_val_eq_self]; split <;> simp
  ⟨.inr a, b, c, d, e, f⟩⟩
end Suite
end Readable
