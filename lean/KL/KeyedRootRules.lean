-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootRules.lean: under a root, rules, models and stand-ins exist. -/
import KL.KeyedRootGrove
noncomputable section
namespace KL.Keyed.Tree
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable {T : Tree}
theorem pairs (e) : (T.ties.tie e).root.pairs = T.papers.pairs := by have := (T.alone.1 e).2; rwa [show T.ring.ties.rootOf e = T.root from T.alone.2 e] at this
/-- Rows that are paired with one vector suit every twin. -/
theorem suits (rows : RootRows T.papers) (weights : T.beside.Weights) (equal : Bond.Equal T.papers.pairs (weights.1 0).1 rows.1) (e) (safeguard) : (T.ties.tie e).Matches (weights.1 _, safeguard) rows.1 := by
  have half : (T.ties.tie e).root.half _ = (T.ties.tie _).root.half _ := congrArg (·.1) (T.ties.same e).2
  have no : T.ties.guard e = false := (T.alone.1 e).1
  refine ⟨?_, ?_⟩
  · rw [half, T.alone.2 e]; exact (congrArg (fun g => clip (T.papers.half g).shape _ = _) (T.alone.1 T.maker).1).mpr rows.2
  rw [if_neg (by rw [no]; nofun), pairs]; exact (weights.2 _).symm ▸ equal
theorem of_ofEqual {rows : T.Model} {weights : T.beside.Weights} (equal : Bond.Equal T.papers.pairs (weights.1 0).1 rows.1.1) : T.Of rows weights := fun kit =>
  ofTheRoot_ofEqual (T.under.taken kit) (by rw [(T.checks kit).1, pairs]; exact (congrArg (Bond.Equal _ · _) (weights.2 kit)).mpr equal)
/-- **All weights have rows.** -/
theorem someRows (weights : T.beside.Weights) : ∃ rows : T.Model, Bond.Equal T.papers.pairs (weights.1 0).1 rows.1.1 := by
  have k := (T.ties.tie T.maker).equal (weights.1 _, (T.site _).provider.tables.blank)
  have no : T.ties.guard T.maker = false := (T.alone.1 _).1
  have e := (congrArg (Bond.Equal _ · _) (weights.2 _)).mp ((if_neg (by rw [no]; nofun)).mp k.2)
  exact ⟨⟨⟨_, (congrArg (fun g => clip (T.papers.half g).shape _ = _) no).mp k.1⟩, weights, e⟩, e⟩
/-- **Rules exist**, with any rule of the kits and any weights that are paired with the rows. -/
theorem rules (kits : Beside.Rule T.beside) (weights : T.Model → T.beside.Weights) (equal : ∀ rows, Bond.Equal T.papers.pairs ((weights rows).1 0).1 rows.1.1) : ∃ rule : T.Rule, rule.kits = kits ∧ rule.weights = weights :=
  ⟨⟨kits, weights, fun rows e => let t := T.ties.tie e; let blank := (T.site (T.ties.memberOf e)).provider.tables.blank
    moved (T.alone.1 e).1 ((t.under (t.secret (suits rows.1 _ (equal rows) e blank)).1).hand ((weights rows).1 _, blank)) _ _, fun _ _ => if_pos rfl⟩, rfl, rfl⟩
theorem someRule (kits : Beside.Rule T.beside) : Nonempty T.Rule := ⟨(rules kits (·.2.choose) (·.2.choose_spec)).choose⟩
/-- A stand-in of the kits has rows. -/
theorem stands {own : T.beside.Secrets} (quiet : Final.Beside.Quiet own) (tied : Final.Beside.Tied (J := T.beside) T.tables own) : ∃ standIn : T.ring.circle.Secrets, standIn.Quiet ∧ Ring.Tied standIn := by
  obtain ⟨x, e⟩ := T.ring.circle.commonRows own (fun e _ => ⟨(T.alone.1 e).2, (tied _).1.trans (tied _).1.symm⟩) fun e g => nomatch (T.alone.1 e).1.symm.trans g
  refine ⟨x, fun i => e ▸ quiet i, fun i => ?_⟩
  rw [e]; exact ⟨(tied i).1.trans (tied _).1.symm, fun string => ((tied i).2 string).trans (congrArg (fun j => ((T.tables j).1.1.load string (own j)).2.1) (T.owned i).symm)⟩
end KL.Keyed.Tree
