-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.PublishedGames
import Statements.Surface.Code.Slim
/-! The names of the page and those that the proofs use: the two tables agree. -/
set_option autoImplicit false
namespace Statements

def Published.new : Published → Surface.ProtocolName
  | .fastest => .fastest
  | .fastestPacked => .fastestPacked
  | .fastestQuiet => .fastestQuiet
  | .fastestClassifier => .fastestClassifier
  | .fastest8K => .fastestTo8K
  | .fastest8KPacked => .fastestPackedTo8K
  | .fastest8KClassifier => .fastestClassifierTo8K
  | .fastest256K => .fastestTo256K
  | .bf16 => .bf16
  | .bf16Packed => .bf16Packed
  | .bf16Classifier => .bf16Classifier
  | .bf168K => .bf16To8K
  | .bf168KPacked => .bf16PackedTo8K
  | .bf164KClassifier => .bf16ClassifierTo4K
  | .bf1616K128KTotals => .bf16To128K
  | .bf1616K128K => .bf16To128KRestricted
  | .bf16Alone => .bf16Alone
  | .bf168KAlone => .bf16AloneTo8K
  | .hiddenBf16 => .hiddenBf16
  | .hiddenBf168K => .hiddenBf16To8K
  | .hidden => .hidden
  | .hidden8K => .hiddenTo8K
  | .hidden128K => .hiddenTo128K
theorem Published.old_new (n : Published) : n.new.old = n := by cases n <;> rfl
/-- The numbers of commitments in the earlier table. -/
def Surface.ClassName.numbers : Surface.ClassName → ForBoth ℕ
  | fastest => (0, 0) | fastestClassifier => (0, 1) | fastestQuiet => (0, 2) | bf16 | bf16Long => (1, 3) | bf16Classifier => (1, 4) | bf16Alone => (2, 5)
  | hiddenBf16 => (3, 6) | hidden => (4, 7) | hiddenTo8K => (5, 8) | hiddenTo128K => (6, 9)
namespace Surface.ProtocolName
variable (n : ProtocolName)
theorem new_old : n.old.new = n := by cases n <;> rfl
theorem old_injective : Function.Injective old := Function.LeftInverse.injective new_old
theorem old_onto (m : Published) : ∃ n : ProtocolName, m = n.old := ⟨_, m.old_new.symm⟩
theorem definition_eq : n.modelClass.definition = n.old.claim.definition := by cases n <;> rfl
theorem contents_eq : n.modelClass.contents = n.old.claim.contents := by cases n <;> rfl
/-- Use: unfold Surface.publishedProtocols; rw [name.spec_eq] (or generalize name.spec and subst). -/
theorem spec_eq : n.spec = n.old.claim.spec := rfl
theorem class_spec : (publishedClasses n.claim.className).spec = n.old.claim.spec := congrArg₂ KL.Eval.resolve n.definition_eq n.contents_eq
theorem lengths_eq : n.old.claim.lengths = n.claim.lengthsAndBatchSizes.map Prod.fst := by cases n <;> rfl
theorem sizes_eq : n.old.claim.lengths.zip n.old.batchSizes = n.claim.lengthsAndBatchSizes := by cases n <;> rfl
theorem variants_eq : n.old.claim.lengths.length = n.claim.lengthsAndBatchSizes.length := by rw [lengths_eq, List.length_map]
theorem mem_lengths {k} : k ∈ n.old.claim.lengths ↔ ∃ size, (k, size) ∈ n.claim.lengthsAndBatchSizes := by simp [lengths_eq]
theorem links_eq : n.old.claim.bound.links = n.claim.bound.links := by cases n <;> rfl
theorem batches_eq : n.old.claim.bound.batches = n.claim.bound.batches := by cases n <;> rfl
theorem covers_iff {b : Surface.ProofBound} : n.claim.bound.Covers b ↔ n.old.claim.bound.Covers { links := b.links, batches := b.batches } := by
  unfold Surface.ProofBound.Covers Statements.ProofBound.Covers; rw [links_eq, batches_eq]
theorem numbers_eq : n.old.claim.commitments = n.claim.className.numbers := by cases n <;> rfl
theorem weights_iff {n m : ProtocolName} : n.Shares m .weights ↔ n.old.claim.commitments.weights = m.old.claim.commitments.weights := by
  rw [numbers_eq, numbers_eq]; unfold Shares; generalize n.claim.className = a; generalize m.claim.className = b; cases a <;> cases b <;> simp [ClassName.sharing, ClassName.numbers, ForBoth.weights]
theorem safeguard_iff {n m : ProtocolName} : n.Shares m .safeguard ↔ n.old.claim.commitments.safeguard = m.old.claim.commitments.safeguard := by
  rw [numbers_eq, numbers_eq]; unfold Shares; generalize n.claim.className = a; generalize m.claim.className = b; cases a <;> cases b <;> simp [ClassName.sharing, ClassName.numbers, ForBoth.safeguard]
theorem digest_eq : n.old.digest = n.claim.className.digest := by cases n <;> rfl
theorem restricted_iff : n.old ∈ Published.restricted ↔ n.IsRestricted := by cases n <;> simp [old, Published.restricted, IsRestricted]
end Surface.ProtocolName
/-- Each class is that of a protocol. -/
theorem Surface.ClassName.onto (c : Surface.ClassName) : ∃ n : Surface.ProtocolName, n.claim.className = c := by
  cases c
  exacts [⟨.fastest, rfl⟩, ⟨.fastestQuiet, rfl⟩, ⟨.fastestClassifier, rfl⟩, ⟨.bf16, rfl⟩, ⟨.bf16Classifier, rfl⟩, ⟨.bf16To128K, rfl⟩, ⟨.bf16Alone, rfl⟩, ⟨.hiddenBf16, rfl⟩, ⟨.hidden, rfl⟩, ⟨.hiddenTo8K, rfl⟩, ⟨.hiddenTo128K, rfl⟩]
end Statements
