-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecCousins.lean: tensors that differ only in keys that no host reads. -/
import KL.Spec
namespace KL.Spec
/-- Neither a key that the layout keeps for itself nor a word of a spec's lines. -/
def hosted (key : String) : Bool := (key ≠ "unused" ∧ key ≠ "tidy") ∧ ¬key.startsWith "model/spec"
def Cousins (w w' : Tensors) : Prop := ∀ layer key, hosted key → w layer key = w' layer key
end KL.Spec
