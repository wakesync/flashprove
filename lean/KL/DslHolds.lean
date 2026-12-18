-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslHolds.lean: the relation that a spec without its judges defines on committed tensors. -/
import KL.DslTie
import KL.ReadTop
import KL.ReadBits
namespace KL.Dsl
open KL.Spec (Tensors)
/-- The weights are a member. -/
def Spec.Commits (read : Spec) (weights : Tensors) : Prop := ∃ model ∈ read.opened weights, Eval.IsMember read model
/-- The request fits the model, and the reply is within its score. Neither reads private values of the blocks. -/
def Spec.Scores (read : Spec) (weights : Tensors) (request : Ends.Request) : Prop := ∃ model ∈ read.opened weights, let run := Eval.eval read model; let r := Eval.Request.ofWire request
  r.WellFormed run read.start ((read.blocksIn 0).map (·.addedTokens)).sum ∧ ∀ block ∈ read.blocksIn 0, ∀ name rule, (name, .scored rule) ∈ block.items → rule.IsMet run r
/-- The blocks are members, and the number holds the revealed bits. -/
def Spec.Yields (read : Spec) (weights numbers : Tensors) (prompt reply : List ℕ) (bits : ℕ) : Prop := ∃ model ∈ read.opened weights, let blocks := read.blocksIn numbers
  List.Forall₂ (Eval.ConstraintSet.IsMember read) blocks read.blocks ∧ bits = Eval.wire blocks (Eval.eval read model) (.ofWire (Ends.request prompt reply))
/-- **The relation that the spec defines**, on the tensors of model and constraints: both hold members, the request is valid for them, and the number holds the revealed bits. Lists adds the form of the score's number and the temperature. Judges and a flag over their bits aren't in it (KL/EvalOuter). -/
def Inputs.Holds (x : Inputs) (weights numbers : Tensors) (prompt reply : List ℕ) (bits : ℕ) : Prop := let r := Ends.request prompt reply
  x.Lists r ∧ ∃ model ∈ x.read.opened weights, ∃ set block, (x.read.blocksIn numbers = [set] ∧ x.read.blocks = [block]) ∧ (Eval.IsMember x.read model ∧ set.IsMember x.read block) ∧
    (∃ revealed, Eval.IsValid x.read model set (.ofWire r) revealed) ∧ bits = Eval.wire [set] (Eval.eval x.read model) (.ofWire r)
theorem Inputs.Ties.sits {x : Inputs} {T L text} (tie : x.Ties T L text) : ∃ E X ex, Eval.sits E X ex x.tokens x.read :=
  have h := of_decide_eq_true tie.seated.2; let ⟨P, m⟩ := List.exists_mem_of_length_pos (h.1.2.1.ge.trans_lt' one_pos); ⟨_, _, _, (h.2.1 P m).1⟩
theorem Inputs.holds_all {x : Inputs} {T L text} (tie : x.Ties T L text) {w g p o v} : let r := Ends.request p o; let blocks := x.read.blocksIn g
    x.Holds w g p o v ↔ x.Lists r ∧ ∃ model ∈ x.read.opened w, (Eval.IsMember x.read model ∧ List.Forall₂ (Eval.ConstraintSet.IsMember x.read) blocks x.read.blocks) ∧
      (∃ revealed, Eval.AllValid x.read model blocks (.ofWire r) revealed) ∧ v = Eval.wire blocks (Eval.eval x.read model) (.ofWire r) := by
  obtain ⟨_, _, _, h⟩ := tie.sits; obtain ⟨t, e, plain, k⟩ := Eval.one_block h; obtain ⟨B, b, i⟩ := k g
  simp only [Inputs.Holds, b, e, Eval.allValid_one e i plain, List.cons.injEq, and_true, List.forall₂_cons, List.Forall₂.nil]
  exact and_congr_right' (exists_congr fun _ => and_congr_right' ⟨fun ⟨_, _, ⟨rfl, rfl⟩, k⟩ => k, fun k => ⟨_, _, ⟨rfl, rfl⟩, k⟩⟩)
theorem Inputs.holds_iff {x : Inputs} {T L text} (tie : x.Ties T L text) {w g p o v} : x.Holds w g p o v ↔ x.Lists (Ends.request p o) ∧ x.read.Commits w ∧ x.read.Scores w (Ends.request p o) ∧ x.read.Yields w g p o v := by
  obtain ⟨_, _, _, h⟩ := tie.sits; refine (Inputs.holds_all tie).trans (and_congr_right fun l => ?_); have z := Eval.blocks_zero (spec := x.read) (g := g)
  refine ⟨fun ⟨M, m, ⟨a, b⟩, ⟨_, c, d, _⟩, e⟩ => ⟨⟨M, m, a⟩, ⟨M, m, z.1 ▸ c, (z.2 _).1 fun B k n D u => (d B k n D u).2⟩, M, m, b, e⟩, fun ⟨⟨M, m, a⟩, ⟨_, m₁, c, d⟩, _, m₂, b, e⟩ => ?_⟩
  cases m.symm.trans m₁; cases m.symm.trans m₂
  exact ⟨M, m, ⟨a, b⟩, ⟨_, z.1 ▸ c, fun B k n D u => ⟨(Eval.scored_in (R := Eval.eval x.read M) h (tie.seated.1.1 ▸ l)).1 B k n D u, (z.2 _).2 d B k n D u⟩, rfl, Eval.unscored (tie.seated.1.1 ▸ l)⟩, e⟩
end KL.Dsl
