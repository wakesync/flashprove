-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SingleLinks.lean: steps under statement 6 for the verifier that takes links.
A copy is the working form of the committed weights; it serves a bounded number of proofs. A link ties fresh copies to the same commitment; the committed words have room for a bounded number of links.
A proof is the files of KL/Single with a link for the model, one for the safeguard, both or none. A turn is a proof or a link.
The honest prover works on many copies in turn: privacy under a quota, which is not the definition's.
A prover that draws one of several kept copies isn't covered: the service with links serves from its latest link only, and its zero knowledge says nothing of going back.
Relation (with the copy's number beside the instance), extractor of the index and binding error are those of KL/Single; so are the limits: each proof is of a batch of its own,
knowledge of the witness is void, and the simulator of a plain form may depend on the safeguard. V checks neither the number nor the age of a link, and kept digests aren't covered. -/
import KL.Single
import KL.LinkTop
namespace KL.Single
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference CommitAndProve HashCore.F128 VerifiableInference.WithLinks
open scoped ENNReal NNRat
/-- The same relation, for instances that also name a copy. The relation doesn't read the number. -/
def namingCopy {I X W PP : Type} (R : IndexedRelation I X W PP) : IndexedRelation I (X × ℕ) W PP := ⟨fun i x w => R.rel i x.1 w, R.pp⟩
theorem passes_test {p : Prop} {_ : Decidable p} (h : p) (b : Bool) : (decide p && b) = b := by simp [h]
theorem trivially {lam I X W PP IVK ISK Pf} {R : IndexedRelation I X W PP} {A : Argument lam I X W IVK ISK Pf} {S V Z i N} :
    SD (fun T => CommitAndProve.Pr (realExp A V Z i N) fun _ => T) (fun T => prob (idealExp R S V Z i N) T) ≤ 1 := iSup_le fun _ => max_le (tsub_le_self.trans (Pr_le_one ..)) (tsub_le_self.trans (prob_le_one ..))

/-! ## The quota isn't empty -/

/-- For an instance in the relation some valid environment keeps to order and quota, and never declines before all copies have served their share: it names copy n / batches in session n. -/
theorem quota_inhabited {I X W PP IVK Pf : Type} {R : IndexedRelation I X W PP} {i x w} (yes : R.rel i x w) (budget : LinkBudget) :
    ∃ Z : ViewEnv 256 IVK (X × ℕ) W Pf, Z.IsValid (namingCopy R) i ∧ (∀ v y u, Z v = some (y, u) → InTurn (·.2) budget v.sessions y) ∧
      ∀ v, v.sessions.length < (budget.links + 1) * budget.batches → v.sessions.map (·.1.2) = (List.range v.sessions.length).map (· / budget.batches) → Z v = some ((x, v.sessions.length / budget.batches), w) := by
  classical
  refine ⟨fun v => if InTurn (·.2) budget v.sessions (x, v.sessions.length / budget.batches) then some ((x, v.sessions.length / budget.batches), w) else none, fun v y u e => ?_, fun v y u e => ?_, fun v lt e => if_pos ?_⟩
  · dsimp only at e; split at e <;> cases e; exact yes
  · dsimp only at e; split at e <;> cases e; assumption
  obtain ⟨l, b⟩ := budget
  have some : 0 < b := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lt)
  have count (k n) : ((List.range n).map (· / b)).countP (· = k) ≤ n - b * k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.countP_append]
      by_cases c : n / b = k
      · have := Nat.mul_div_le n b; rw [c] at this; simp [c] at ih ⊢; omega
      · simp [c] at ih ⊢; omega
  refine ⟨?_, Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ lt)), ?_⟩
  · rw [← List.getLast?_map (f := fun s : (X × ℕ) × Pf => s.1.2), e]
    cases v.sessions.length with
    | zero => simp
    | succ n => simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.getLast?_concat, Option.getD_some, Nat.succ_div]; split <;> simp
  · have := count (v.sessions.length / b) v.sessions.length
    rw [← e, List.countP_map] at this
    have m := Nat.div_add_mod v.sessions.length b; have := Nat.mod_lt v.sessions.length some
    exact lt_of_le_of_lt ‹_ ≤ _› (by dsimp only; omega)
end KL.Single
