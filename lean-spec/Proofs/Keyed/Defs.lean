-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Compiler.Agree
import Proofs.Keyed.Held

/-! Index keys against the implementation's tags and seals, and the protocol whose verifier holds the index. -/

noncomputable section
namespace Statements
open FlashProve KL.Paths
variable {α W G M : Type}

/-- The seal, or none if the identifier can't be a hash. -/
def IndexKey.srcSeal (key : IndexKey) : Bytes := if key.identifier.length = 32 then key.commitment else []

theorem take_tag {a : Bytes} (l : a.length = 32) (b) : ((a ++ b).takeD 64 0).take 32 = a := by
  have k (a : Bytes) : (a ++ b).takeD (32 + a.length) 0 = a ++ b.takeD 32 0 := by
    induction a with
    | nil => rfl
    | cons x a ih => exact congrArg (x :: ·) ih
  rw [show 64 = 32 + a.length by omega, k, List.take_left' l]
theorem IndexKey.srcSeal_of (tag sealed) : (IndexKey.of (tag, sealed)).srcSeal = sealed :=
  if_pos (by simp [IndexKey.of, tag.2])
theorem IndexKey.tag_of {tag : KL.Tag} {sealed : Bytes} (e : tag.1.drop 32 = (sealed.drop 32).take 32) : (IndexKey.of (tag, sealed)).tag = tag :=
  Subtype.ext (by
    show (tag.1.take 32 ++ (sealed.drop 32).take 32).takeD 64 0 = _
    rw [← e, List.take_append_drop, List.takeD_eq_take _ tag.2.ge, List.take_of_length_le tag.2.le])
theorem IndexKey.tag_val {key : IndexKey} (a : key.identifier.length = 32) (b : (key.sample.take 32).length = 32) :
    key.tag.1 = key.identifier ++ key.sample.take 32 :=
  have : (key.identifier ++ key.sample.take 32).length = 64 := by rw [List.length_append, a, b]
  (List.takeD_eq_take _ this.ge).trans (List.take_of_length_le this.le)

/-- The page's proof as the implementation's. -/
def IndexKey.proof (key : IndexKey) (m : M) (files : ProofStrings) : (M × KL.Tag) × Bytes × Compiler.ProofFiles × Compiler.LinkFiles :=
  ((m, key.tag), key.srcSeal, ProofStrings.src files)

theorem Verifier.toRounds_inline {β} (out : α → β) (name word) (v : Verifier α) :
    (v.inline name word).toRounds out = KL.Paths.inline name word (v.toRounds out) := by
  induction v with
  | toss work n next ih => simp only [Verifier.inline, Verifier.toRounds, ih]; split <;> simp only [KL.Paths.inline]
  | query own places next ih =>
    simp only [Verifier.inline, Verifier.toRounds, KL.Paths.inline, List.cons.injEq, and_true]
    split
    · exact ih _
    · simp only [Verifier.toRounds, ih]
  | _ => simp only [Verifier.inline, Verifier.toRounds, KL.Paths.inline, *]

end Statements
