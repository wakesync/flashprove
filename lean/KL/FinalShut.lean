-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalShut.lean: the rule on the shut row doesn't rest on the verifier's refusal of long requests. -/
import KL.Lineup
import KL.ClassHears
import KL.ModelShut
namespace KL.Final
open KL.Ends KL.Spec
/-- In each world that keeps the rules and has a client's numbers, a request that is valid but for the shut row ends before it, with so many rows added. -/
def EndsBefore (terms : Terms) (data : Data) (rules : Rules) (numbers : Request → String → List ℕ → ℤ) (added : ℕ) : Prop :=
  ∀ world request, request.Valid terms.opened → Owns terms world (numbers request) → Based data world → rules.Hold world → request.length + added ≤ terms.shut
/-- In slots of their own, under any layout, and with a classifier, whose prompt counts too. -/
def Shuts (ends : Model) (branch : Branch) (flat packed : Prop) (setting : ℕ → Behind.Setting) : Prop := let terms := ends.toTerms
  (flat → ∀ slot < ends.cards * ends.slots, EndsBefore terms branch.data branch.rules (·.own terms slot) ends.question) ∧
  (packed → ∀ starts, ends.admits starts → ∀ i < ends.cards * ends.slots * ends.spans, EndsBefore terms (branch.data ++ ends.layout starts) branch.rules (·.ownAt terms.opened ends.spans i) ends.question) ∧
  (flat → ∀ n i, Behind.ok ends (setting n) branch → let both := Behind.onto ends (setting n) branch
    EndsBefore terms both.data both.rules (Behind.ownUnder · terms (ends.cards * Behind.half ends) i) ends.added)
theorem Proof.shuts {S : Model} {b : Branch} {flat packed setting} (q : S.question ≠ 0) (z : S.shut ≠ 0) (few : 32 * S.toBatch.longest ≤ S.shut + 1) (ends : ∀ W, b.rules.Hold W → S.Ended W) (data : S.data ⊆ b.data)
    (one : flat → S.ok ∧ S.toBatch.longest = S.spans) (many : packed → S.apart ∧ ∀ L W, S.admits L → Based (b.data ++ S.layout L) W → S.Shared L W) : Shuts S b flat packed setting :=
  have rows (f) : S.rows ≤ S.shut + 1 := by have := one f; have := this.1.2.1; omega
  ⟨fun f _ m W _ v O D H => (ends W H).flat ⟨(one f).1, D.mono data, Nat.mod_lt _ (one f).1.1.1, Nat.div_lt_of_lt_mul m⟩ q z (rows f) v (by rwa [Nat.div_add_mod]),
    fun p L a _ m W _ _ O D H => (ends W H).packed ((many p).2 L W a D) (many p).1 q z few m O,
    fun f _ _ k _ _ v O D H => Behind.shut (X := []) k nofun (fun _ D => D.mono (List.subset_append_of_subset_left _ data)) ends z (rows f) v O (by rwa [List.append_nil]) H⟩
/-- **The shut row is forced by the rules**, for the integer functions and for exact bf16. -/
theorem shutRowIsForced :
    (∀ (model : Model) batch manner, let ends := model.at batch manner; ends.question ≠ 0 → ends.shut ≠ 0 →
      Shuts ends ends.branch (ends.ok ∧ (ends.spans ≤ 32 ∨ 48 < ends.spans)) ends.shares (Behind.ints ends)) ∧
    ∀ whole : Bf16.Whole, whole.ok → whole.question ≠ 0 → whole.ends.shut ≠ 0 → Shuts whole.ends whole.late.toBranch (whole.B.packed = false) whole.B.packed (Behind.floats whole) :=
  ⟨fun S B m q z => Proof.shuts q z (by simp only [Model.at] at z ⊢; split_ifs at * <;> omega) (fun _ => Model.ended_of q) (List.subset_append_right ..)
    (fun f => ⟨f.1, by have := f.2; rw [Batch.longest_flat f.1.2.2.2.2.2.1.2.1]; split_ifs <;> omega⟩) fun p => ⟨p.2.2.2.2, fun _ _ a D => (p.split a D).1⟩,
  fun X ok q z => Proof.shuts q z (X.shut_is z) (fun _ => X.ended q) (List.subset_append_right ..) (fun f => ⟨X.ends_ok ok f, ok.2.2.1.whole f⟩) fun p => ⟨by simp [Model.apart, Bf16.Whole.ends, Model.rowTables],
    fun _ _ a D => ⟨ok.1, ok.2.2.1, a, rfl, p, (Model.based_append (Model.based_append D).1).2, (Model.based_append D).2, rfl, ok.2.2.2 p⟩⟩⟩
end KL.Final
