-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Masters.JoinedBy
import Proofs.Masters.Trees
/-! The ties of KL/FinalStarRooms over JoinedBy and Trees. The proofs follow the implementation's. -/
set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
attribute [local irreducible] FlashProve.Compiler.withSalts
namespace JoinedBy
variable {setup : Setup} {provider : Footing setup} {guard : Bool} (t : JoinedBy provider guard)
def Matches (x : setup.Weights × setup.Safeguard) (y : Rows) : Prop := clip (t.root.half guard).shape y = y ∧ if guard then Bond.Equal t.root.pairs y x.2.1 else Bond.Equal t.root.pairs x.1.1 y
abbrev Rule : Type := {rows : setup.Weights × setup.Safeguard → Rows // ∀ x, t.Matches x (rows x)}
abbrev under (rule : t.Rule) : JoinedBy provider guard := { t with rows := rule.1, equal := rule.2 }
def plainly : {guard : Bool} → (t : JoinedBy provider guard) → Ridden p128 (t.Rule × setup.kernel.Secrets) (setup.kernel.Both provider.planned)
  | true, t | false, t => { t.ridden with once z := t.ridden.once z.2, root z := (t.under z.1).ridden.root z.2, W z := t.ridden.W z.2, mix z := (t.under z.1).ridden.mix z.2 }
def free := t.plainly.under t.labels
def secret {x y} (k : t.Matches x y) : t.Rule × setup.kernel.Secrets := (⟨fun x' => if x' = x then y else t.rows x', fun x' => by dsimp only; split; exacts [‹x' = x› ▸ k, t.equal x']⟩, x)
def blank : t.Rule × setup.kernel.Secrets := (⟨t.rows, t.equal⟩, provider.tables.model.blank, provider.tables.blank)
def told := (t.root.half guard, drawnKinds (t.root.on setup.schedules guard).kinds (Bridge.movesOf (t.root.half guard)), t.labels.frame, t.labels.oneTime)
end JoinedBy
namespace JoinedBy
variable {setup setup' : Setup} {provider : Footing setup} {provider' : Footing setup'} {g g' : Bool} (t : JoinedBy provider g)
theorem each : t.free.Each (fun z => setup.kernel.Shares provider.planned provider.tables g z.2) t.both.certs t.both.tails (1 / 2 ^ 180) (2 ^ 25) (2 ^ 53 + 2 ^ 48) := fun z => by
  obtain ⟨V, f⟩ := t.bound.each ⟨_, (t.under z.1).hand z.2⟩
  cases g <;> exact ⟨V, f.under t.bare t.labels⟩
theorem freeFacts : let D := t.free; D.front = g ∧ D.B.guess D.H ≤ 1 / 2 ^ 381 ∧ D.B.toils false 32 ∧ effort (D.B.online true) ≤ 2 ^ 53 ∧ D.B.describe D.mode = t.labels.batch ∧
    D.H.opens = t.places ∧ D.plans.opens * D.plans.serves = t.places * t.plansOf.serves := by
  obtain ⟨-, a, b, c, -⟩ := t.bound.facts; replace b := Pair.toils_named t.bound.wide.B.bound t.bound.wide.B.guard.bound b
  cases g <;> exact ⟨rfl, a, b, c, rfl, rfl, rfl⟩
theorem rootFacts {x y} (k : t.Matches x y) : let A := t.free.A; let h := t.told.1
    (A.code = h.code ∧ A.longer = h.longer ∧ A.rows = h.rows ∧ A.tail = h.tail ∧ domLeaf A.toGround = domLeaf setup'.kernel.toGround) ∧ (t.free.root (t.secret k)).1 = y ∧
    ∀ {a b} (d : Tape p128 a b), A.tailOf t.free.plans (Tied.retape [h.tail - 1, h.rows - 1] d) 1 = tapeLeaf d 1 [h.tail - 1, h.rows - 1] := by
  obtain ⟨_, f⟩ := each t (t.secret k)
  obtain ⟨tail, two, room, -⟩ := of_decide_eq_true f.side.2.1; have rows := (of_decide_eq_true f.side.1).2.2.1
  have e {a b} (d : Tape p128 a b) := Proof.retape_leaf (shape := [t.free.A.tail - 1, t.free.A.rows - 1]) d two (le_of_eq_of_le (by simp only [volume_cons]; erw [Nat.sub_add_cancel tail, Nat.sub_add_cancel rows]; exact congrArg _ (Nat.mul_one _)) room)
  have dom : domLeaf t.kernel.toGround = domLeaf setup'.kernel.toGround := by obtain ⟨⟨_, _, _ | _⟩, _⟩ := setup' <;> rfl
  cases g
  · exact ⟨⟨rfl, rfl, rfl, rfl, dom⟩, (clip_congr fun l m => (if_pos m).trans (congrFun (if_pos rfl) l)).trans k.1, e⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl, dom⟩, if_pos rfl, e⟩
theorem carried (t' : JoinedBy provider' g') (same : t.told = t'.told) {x x' y} (k : t.Matches x y) (k' : t'.Matches x' y) (d) {side} : let D := t.free; let D' := t'.free; let d' := Tied.retape [t.told.1.tail - 1, t.told.1.rows - 1] d
    Shows side (D'.name, ⟨(D'.A.codeAt true).n, 16 * D'.A.rows⟩, D'.word (t'.secret k') d) ∧ D'.A.CpIndex (D'.root (t'.secret k')) (D'.A.tailOf D'.plans d 1) side.data.1 →
    Shows side (D.name, ⟨(D.A.codeAt true).n, 16 * D.A.rows⟩, D.word (t.secret k) d') ∧ D.A.CpIndex (D.root (t.secret k)) (D.A.tailOf D.plans d' 1) side.data.1 := by
  obtain ⟨a, b, c⟩ := rootFacts (setup' := setup) t k; obtain ⟨a', b', -⟩ := rootFacts (setup' := setup) t' k'
  simp only [Shows, Ridden.word, System.CpIndex, c, b, b']
  simp only [System.wordOf, System.rowsOf, System.tailOf, Programs.codeAt, a, a', same, imp_self]
theorem shapes (t' : JoinedBy provider' g') (same : t.told = t'.told) (some c) : ((t.free.bond some).copy c).2 = (t.free.bond some).order t'.free.rider.part.copy.2
    setup.copyShape c := by
  have a := (rootFacts (setup' := setup) t (t.equal t.blank.2)).1; have a' := (rootFacts (setup' := setup) t' (t'.equal t'.blank.2)).1
  rw [show t'.free.rider.part.copy.2 = Iop.Size.tree ⟨(t.free.A.codeAt true).n, 16 * t.free.A.rows⟩ (.salted 2 false, false) from
    congrArg (Iop.Size.tree · _) (show (⟨(t'.free.A.codeAt true).n, 16 * t'.free.A.rows⟩ : Iop.Size) = _ by simp only [Programs.codeAt, a, a', same])]
  cases g <;> cases c <;> rfl
theorem forest_le : t.free.B.forest ≤ 2 ^ 26 := by
  obtain ⟨-, -, -, u, v, -⟩ := honest_plain (S := t.kernel) (Bool.and_eq_true_iff.1 t.planned).1 rfl rfl rfl
  have : t.kernel.widest + t.kernel.slots + 2 ≤ 2 ^ 26 := by have : t.kernel.widest ≤ _ := u; have : t.kernel.slots ≤ _ := v; omega
  cases g <;> exact this
end JoinedBy
end KL.Final
