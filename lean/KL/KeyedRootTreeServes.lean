-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootTreeServes.lean: the start of a tree's service is the provider's releases, and completeness with links for keys that name tags. -/
import KL.KeyedRootServes
import KL.KeyedRootGrove
noncomputable section
namespace KL.Keyed.Tree
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Completeness renewing)
variable {T : Tree} (rule : T.Rule)
/-- The weights that a rule picks have the tensors of the rows. -/
theorem Rule.of (rows : T.Model) : T.Of rows (rule.weights rows) := fun kit => by
  have equal {setup base g} (t : Bound setup base g) (no : g = false) {y} (z : t.Hand y) : Bond.Equal t.root.pairs y.2.1.1 z.rows := by subst no; exact z.equal.2
  have := equal _ (T.twins kit).2.2 (rule.hand rows (T.twinOf kit))
  rw [rule.rows] at this
  refine ofTheRoot_ofEqual (T.under.taken kit) ?_
  rw [(T.checks kit).1]
  have own (i) (e : i = kit) : ((rule.weights rows).1 i).1 = (((rule.weights rows).1 kit).at (T.under.room kit)).1 := by subst e; rfl
  exact own _ (T.twins kit).1 ▸ this
namespace Proof
theorem named {U : ServiceTypes} {G X : Type} {Tape : U.Mode → Type} {protocol : U.Mode → Protocol U.Weights G ℕ} {honest : Honest protocol X Tape ℕ} {first x} {model : U.Randomness → (protocol first).model.Prover}
    (copies : 0 < (protocol first).model.copies) (is : ∀ r, (honest.committers first x r).model = model r) (r h) (same : DecidableEq (protocol first).Name) : let made := (honest.release first x r).evaluate h; let one := made.2.headD CodeToy.Argument.noFiles
    one.names = (((drawString (protocol first).randomString).bind fun string => (protocol first).model.release string (model r)).bind fun made => .done (made.namesFile 1)).evaluate h := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero copies.ne'
  obtain rfl : same = (by clear same; infer_instance) := Subsingleton.elim ..
  simp only [Strategies.release, evaluate_bind, evaluate_pure, through_evaluate_bind, e, List.range'_succ, List.map_cons, List.headD_cons, release_model, is]; rfl
theorem after {α β : Type} {h} (a : α) (f : α → PMF β) : ((RandomizedOracleAlgorithm.done a).run h).bind f = f a := PMF.pure_bind ..
end Proof
namespace Proof
theorem drawn {J : Ring} {h ν} (d : ν ∈ (J.draw.run h).support) (kit c) : ν (J.master kit c) ∈ ((Compiler.Kits.master _ ((J.site kit).half c).code.n).run h).support := by
  have e : ((J.site kit).half c).code = ((J.site (J.owner (J.master kit c)).1).half (J.owner (J.master kit c)).2).code := by
    rw [(J.alike kit c).1]; exact congrArg (·.1) (J.alike kit c).2.1
  rw [e]; exact Star.mem_each d (J.master kit c)
end Proof
end KL.Keyed.Tree
