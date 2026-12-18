-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardLend.lean: the stacks of KL/YardOf lend their copies to all troupes. After KL/KeysLend. -/
import KL.YardOf
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 KL.Final
/-- Both lay a word alike, and read one index. -/
def System.SameWord {p} [Big p] (A B : System p) : Prop := (A.codeAt true = B.codeAt true ∧ A.rows = B.rows ∧ A.tail = B.tail) ∧ A.wordOf = B.wordOf ∧ ∀ (w : A.Weights) (w' : B.Weights) τ i, w.1 = w'.1 → B.CpIndex w' τ i → A.CpIndex w τ i
theorem Stack.Firm.on {p} [Big p] {D : Stack p} {a b ε} (f : D.Firm a b ε) {R : Type} (g : R → D.Root) (z : R) : Stack.Firm { D with Root := R, root := D.root ∘ g, blank := z } a b ε := ⟨f.1, f.2, f.3, f.4, f.5, f.6, fun x => f.7 (g x)⟩
namespace Camp
variable {Site Guard : Type} {I : Site → Type} {C : ∀ i, Troupe p128 (I i)} {L : Site → PairLinks} {ward : Site → Guard} {first : Site} {keeper : Guard → Site} {Root : Type} {root : ∀ i, Root → (C i).S.model.Weights} {blank : Root}
  {Safe : Guard → Type} {safe : ∀ i, Safe (ward i) → (C i).S.Bare} {kept : ∀ g, Safe g → (C (keeper g)).S.Bare} {blanks : ∀ g, Safe g} {budget : Site → LinkBudget} {firsts links : Option Guard → ℕ} {masters copies size : ℕ}
  {w b n once : ℕ} {g ε : ℝ≥0∞} (r : ∀ i, (C i).Steady w b n g ε)
include r
/-- One word for the weights, and one for each safeguard, whatever the string is. -/
theorem of_lends (model : ∀ i, (C i).S.model.SameWord (C first).S.model ∧ ∀ x, (root i x).1 = (root first x).1)
    (guard : ∀ i, let K := C (keeper (ward i)); ∀ s, ((C i).S.at s).safe.SameWord (K.S.at []).safe ∧ ∀ w y, ((C i).W.load s (w, safe i y)).2.1 = (K.W.load [] (K.W.model.blank, kept _ y)).2.1) :
    (Camp.of C L ward first keeper root blank safe kept blanks budget firsts links masters copies size).Lends := by
  have tails (i : Site) (d : _ × _) : let B := Camp.of C L ward first keeper root blank safe kept blanks budget firsts links masters copies size; let S := (B.C i).S; S.model.tailOf _ (B.join i d).1 1 = B.model.A.tailOf _ d.1 1 ∧ S.safe.tailOf _ (B.join i d).2 1 = (B.guard (B.ward i)).A.tailOf _ d.2 1 := by
    have yes := Guarded.sides (r i).one.base.1.passes
    have a := System.retaped (A := (C i).S.model) (H := (C i).S.plansOf (C i).H false) yes.1 (r i).one.sides.1 d.1; have b := System.retaped (A := (C i).S.safe) (H := (C i).S.plansOf (C i).H true) yes.2 (r i).one.sides.2 d.2
    rw [(model i).1.1.2.1, (model i).1.1.2.2] at a; erw [(guard i []).1.1.2.1, (guard i []).1.1.2.2] at b; exact ⟨a, b⟩
  refine ⟨⟨rfl, fun _ => rfl⟩, fun i x d s => ?_, fun i x d s a b u v => ⟨Eq.mpr (congrArg ((C i).S.model.CpIndex _ · a.1) (tails i d).1) ((model i).1.2.2 _ _ _ _ ((model i).2 _) u),
    Eq.mpr (congrArg (((C i).S.at s).safe.CpIndex _ · b.1) (tails i d).2) ((guard i s).1.2.2 _ _ _ _ ((guard i s).2 ..) v)⟩, tails⟩
  obtain ⟨⟨⟨c, rows, -⟩, word, -⟩, e⟩ := model i; obtain ⟨⟨⟨c', rows', -⟩, word', -⟩, e'⟩ := guard i s; obtain ⟨t, t'⟩ := tails i d
  let f (name : ℕ) (A : System p128) τ v := (name, Iop.Size.tree ⟨(A.codeAt true).n, 16 * A.rows⟩ (.salted 2 false, false), fun j => (([] : Bytes), column A.rows (A.wordOf τ v) j))
  show [f given (C first).S.model _ _, f guardWord ((C (keeper (ward i))).S.at []).safe _ _] = [f given (C i).S.model _ _, f guardWord ((C i).S.at s).safe _ _]
  simp only [f]; erw [t, t', c, rows, c', rows', congrFun₂ word, congrFun₂ word', e, e']; rfl
theorem of_firm {K : ∀ i, I i → PairLinks} (l : ∀ i, ((C i).atLink (L i) (K i)).Steady w b n g ε) (cheap : ∀ i, (C i).S.toPair.sizes.start ≤ once ∧ (Spun.atLink (C i).S).toPair.sizes.start ≤ once) :
    (Camp.of C L ward first keeper root blank safe kept blanks budget firsts links masters copies size).Firm w once ε :=
  have a i := (r i).firm (cheap i).1 (root i) blank; have b i := (l i).firm (cheap i).2 (root i) blank
  ⟨⟨(a first (C _).W.blank).1, (b first (C _).W.blank).1⟩, fun k => ⟨(a (keeper k) (kept k (blanks k))).2.on (kept k) _, (b (keeper k) (kept k (blanks k))).2.on (kept k) _⟩⟩
end Camp
end KL
