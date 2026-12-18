-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/FixedStringApart.lean: lengths of digests and of tree nodes, and rounds whose trees are regular on every path.
-/
import FaceProof.CompilerQueries

set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference HashCore

variable {α β : Type} {Q : α → Prop}

theorem digestBytes_has32 (d : Digest) : (digestBytes d).length = 32 := by simp [digestBytes, littleEndian]

theorem even_flatten : ∀ {l : List Bytes}, (∀ b ∈ l, b.length = 32) → l.flatten.length % 2 = 0
  | [], _ => rfl
  | a :: l, h => by
    have := even_flatten fun b hb => h b (List.mem_cons_of_mem _ hb)
    have := h a List.mem_cons_self
    rw [List.flatten_cons, List.length_append]; omega

theorem length_node {known : List (ℕ × Bytes)} (h : ∀ n ∈ known, n.2.length = 32) (place : ℕ) :
    ((known.lookup place).getD (littleEndian 32 0)).length = 32 := by
  cases e : known.lookup place with
  | none => simp [littleEndian]
  | some b =>
    obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 e
    exact h (place, b) (by simp [e])

/-! ## Rounds -/

variable {Name : Type}

/-- Every tree on every path is regular. -/
def Rounds.RegularTrees : Rounds Name α → Prop
  | .accept _ | .reject => True
  | .message _ next => ∀ message, (next message).RegularTrees
  | .oracle _ shape next => shape.Regular ∧ next.RegularTrees
  | .coins _ next => ∀ coins, (next coins).RegularTrees
  | .draw _ next => ∀ values, (next values).RegularTrees
  | .query _ _ _ next => ∀ found, (next found).RegularTrees
  | .work _ next => next.RegularTrees

theorem Rounds.Regular.trees {bound : ENNReal} : ∀ {rounds : Rounds Name α} {errors : List ENNReal} {taken : ℕ} {spent : ENNReal},
    rounds.Regular bound errors taken spent → rounds.RegularTrees
  | .accept _, _, _, _, _ => trivial
  | .reject, _, _, _, _ => trivial
  | .message length next, _, _, _, h => fun message => by
    have := h message
    split at this <;> exact Rounds.Regular.trees this
  | .oracle _ _ _, _, _, _, h => ⟨h.1, Rounds.Regular.trees h.2⟩
  | .coins _ _, _, _, _, h => fun coins => Rounds.Regular.trees (h.2.2 coins)
  | .draw _ _, _, _, _, h => fun values => Rounds.Regular.trees (h.2.2 values)
  | .query _ _ marked _, _, _, _, h => fun found => by
    have := h.2 found
    split at this <;> exact Rounds.Regular.trees this
  | .work _ next, _, _, _, h => Rounds.Regular.trees (rounds := next) h.2.2

end FlashProve.Compiler
