-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootGrove.lean: the kits under one root of KL/FinalRootWholeKits. Definitions. -/
import KL.KeyedRootSystem
import KL.KeyedRootFiles
import KL.FinalRingKeyed
noncomputable section
namespace KL.Keyed
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Relation)
open RandomizedOracleAlgorithm (each)
open scoped ENNReal Classical
/-- **A grove with one root and twins alone**, whose kits read one vector of weights. The masters of the safeguards are listed as for kits beside one another. -/
structure Tree extends Grove where
  guards : ℕ
  guardOf : Fin (last + 1) → Fin guards
  keeper : Fin guards → Fin (last + 1)
  keeps : ∀ j, guardOf (keeper j) = j
  owned : ∀ kit, (owner (master kit true)).1 = keeper (guardOf kit)
  level : ∀ kit, (site kit).stamp false = (site 0).stamp false
  under : Sets.UnderRoot toGrove.sets
  checks : Grove.Checks under
  alone : toGrove.ring.Twins ∧ ∀ e, ties.rootOf e = root
namespace Tree
variable (T : Tree)
/-- The same kits and safeguards. Its one master of the weights isn't used. -/
abbrev beside : Final.Beside := ⟨T.last, T.guards, T.site, T.guardOf, T.keeper, T.keeps, fun kit => have k := T.alike kit true; ⟨T.level kit, T.owned kit ▸ k.2.1, T.owned kit ▸ k.2.2 rfl⟩⟩
abbrev maker := T.ties.maker T.root
/-- The root's texts, and the setup under which it is committed. -/
abbrev papers : Bond.Root := (T.ties.tie T.maker).root
abbrev base : Setup := (T.site (T.ties.memberOf T.maker)).member.base
/-- **The model**: rows of the root that are paired with some vector of weights. -/
def Model : Type := {rows : RootRows T.papers // ∃ weights : T.beside.Weights, Bond.Equal T.papers.pairs (weights.1 0).1 rows.1}
/-- In each kit the weights have the tensors of the rows. -/
def Of (rows : T.Model) (weights : T.beside.Weights) : Prop := ∀ kit, T.under.Of kit rows.1.1 (weights.1 kit)
def rooted : (Beside.tagged T.beside).Root where
  Rows := T.Model
  Coins := RootCoins T.base T.papers
  Files := T.ring.circle.Files
  head := headLength ((rootParts T.base T.papers).safeguard.get rfl)
  commit rows := commitRoot T.base T.papers rows.1
  compares := T.under.check
  request kit := (T.ties.tie (T.twinOf kit)).request
  posted files := files.1 T.root
  made files kit := files.2 (T.twinOf kit)
/-- **The extractor** of the model reads the root. -/
def extractor (digest : Commitment) (log : QueryLog) : Option T.Model := (rootExtractor T.papers digest log).bind fun rows =>
  if paired : ∃ weights : T.beside.Weights, Bond.Equal T.papers.pairs (weights.1 0).1 rows.1 then some ⟨rows, paired⟩ else none
/-- A relation on weights, asked of all weights with the tensors of the rows. -/
def lifted {Key : Type} (R : Relation Key T.beside.Weights (Beside.Safeguards T.beside) Request Unit) : Relation Key T.Model (Beside.Safeguards T.beside) Request Unit :=
  ⟨fun name rows safeguards request => ∀ weights, T.Of rows weights → R.holds name weights safeguards request, R.takes, fun _ _ _ _ => ()⟩
/-- **The relation** is that of the kits. -/
def relation {Key : Type} (key : Key → (Beside.kits T.beside).Place × ℕ) := T.lifted (Beside.relation T.beside key)
def taggedRelation {Key : Type} (key : Key → (Beside.tagged T.beside).Place × ℕ) := T.lifted (Beside.taggedRelation T.beside key)
/-- **A rule**: that of the kits, weights for the rows, and tables of the twins that follow the rows alone. The safeguard beside them is blank, and twins don't read it. -/
structure Rule where
  kits : Beside.Rule T.beside
  weights : T.Model → T.beside.Weights
  hand : ∀ rows e, let staff := (T.site (T.ties.memberOf e)).provider.toStaff; (T.ring.circle.tie e).bound.Hand (staff.tables, (weights rows).1 _, staff.tables.blank)
  rows : ∀ rows e, (hand rows e).rows = rows.1.1
variable {T}
/-- A twin's hand beside other tables and another safeguard. -/
def moved {setup base guard} {t : Bound setup base guard} (no : guard = false) {W w s} (hand : t.Hand (W, w, s)) (W' s') : t.Hand (W', w, s') :=
  { hand with equal := by subst no; exact hand.equal, index := fun yes => nomatch no.symm.trans yes }
namespace Rule
variable (rule : T.Rule) (rows : T.Model) (safeguards : Beside.Safeguards T.beside)
def secrets : T.ring.circle.Secrets := ⟨Final.Beside.secrets safeguards.1 (rule.weights rows), fun _ => rows.1.1, fun e => rule.rows rows e ▸ (moved (T.alone.1 e).1 (rule.hand rows e) (T.site _).provider.tables (safeguards.1 _)).equal⟩
/-- The rules of KL/FinalOwnRingRoutine. -/
def rules : Ring.Rules (rule.secrets rows safeguards) := let fit := rule.kits.fit (rule.weights rows) safeguards
  ⟨rule.kits.routines (rule.weights rows) safeguards, fun kit => (fit kit).1, fun kit => ⟨(fit kit).2.1.trans (fit _).2.1.symm, fun string => ((fit kit).2.2 string).trans (congrArg (fun i => ((rule.kits.routines (rule.weights rows) safeguards i).tables.load string (Final.Beside.secrets safeguards.1 (rule.weights rows) i)).2.1) (T.owned kit).symm)⟩,
    fun e => moved (T.alone.1 e).1 (rule.hand rows e) _ _, rule.rows rows⟩
/-- The kits' provider. The masters of the grove are drawn once, and each kit writes them over its own draw. -/
def kitsProvider : (Beside.tagged T.beside).Provider := .ofEach rule.kits.taggedAt <| T.ring.draw.bind fun drawn => each fun kit =>
  (rule.kits.taggedAt kit).sample.bind fun own => .done (Grove.written kit drawn own)
end Rule
end Tree
end KL.Keyed
