-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A class without judges, read with its files. -/
import Consts.Texts.Copies
import Consts.Digest.Hashed
import Proofs.Tools.Source
open KL KL.Dsl Statements
namespace Consts.Digest
def attaches (text : Dsl.Spec) (c : List (String × Value)) : Bool := text.judges.isEmpty ∧ Statements.Spec.IsRegular ⟨text, c, []⟩ ∧ (∀ t ∈ [text.inner], ∀ d ∈ t.files, (c.lookup d).isSome) ∧
  (∀ x ∈ text.families.flatMap (fun x => (x.fields ++ x.variants.flatten).map (·.2)) ++ text.blocks.map (·.tokenizer), ∀ d ∈ x.files, (c.lookup d).isSome) ∧
  (∀ t ∈ [text], ∀ m ∈ t.families, ∀ x ∈ m.fields ++ m.variants.flatten, ∀ y ∈ namesAt "" x.2, ('/' ∉ y.1.toList ∧ c.lookup y.1 matches some (.list _) | some (.node ..)) ∨
    (namesAt "" (m.field "constants")).any fun d => m.field "constants" = .atom (.file d.1) ∧ y.1 = d.1 ++ "/" ++ y.2) ∧
  ∀ b ∈ text.blocks, b.tokenizer = .word "none" ∨ (namesAt "" b.tokenizer).any fun d => b.tokenizer = .atom (.file d.1) ∧ c.lookup d.1 matches some (.atom (.text _))
theorem attached {text files c A} (read : readFiles files = c) (whole : text.text.toOption = some A) (h : attaches text c) : attachFiles text files = some ⟨text, c, []⟩ := by
  obtain ⟨none, h⟩ := of_decide_eq_true h
  unfold attachFiles; rw [List.isEmpty_iff.1 none, read]; exact congrArg (· >>= _) (if_pos ⟨Option.isSome_of_eq_some whole, h⟩)
/-- The digest of a short text, at once. -/
noncomputable def short (N : ℕ) : String := forceN N fun N => forceN (tagging N) fun T => forceN (bared T) fun M => forceN (log T / 8) fun n =>
  ending n M ((n - 1) / 128) (further M 0 ((n - 1) / 128) (Run.Blake2b.firstState 0 64))
theorem digest_short (s) : Dsl.fileDigest s = short (number s) := by
  simp only [short, forceN_eq]; exact digest_of rfl ⟨rfl, rfl, rfl⟩ (Nat.zero_add _ ▸ Reached.start.next _ rfl :) rfl
set_option maxHeartbeats 0
set_option maxRecDepth 100000
#copy short
#lift attaches
end Consts.Digest
