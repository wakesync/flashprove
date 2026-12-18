-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueBound.lean: a bond or twin apart from all tables: its public part, and the honest side at any tables and rows. The proofs follow KL/RideJoined and KL/FinalStarRooms. -/
import KL.FinalStarRooms
import KL.GluePull
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
/-- The public part of a bond or twin: files and plans that pass their checks, and its one request. -/
structure Bound (setup : Setup) (base : Scrolls) (guard : Bool) where
  root : Bond.Root
  plans : Scrolls
  request : List Token × List Token
  accepted : (root.ahead setup.schedules setup.layout guard ()).isSome
  planned : root.planned setup.schedules guard base plans (tier (root.on setup.schedules guard).pair)
  beside : root.beside setup.schedules guard request
namespace Bound
variable {setup setup' : Setup} {base base' : Scrolls} {guard g' : Bool} (t : Bound setup base guard)
abbrev kernel := t.root.spun setup.schedules guard setup.meaning
abbrev both := scrolls guard base t.plans
abbrev plansOf := t.both.plans (t.root.on setup.schedules guard).pair
abbrev places := Scrolls.opens (t.root.on setup.schedules guard).pair
def told := (t.root.half guard, drawnKinds (t.root.on setup.schedules guard).kinds (Bridge.movesOf (t.root.half guard)))
/-- What its prover holds beside the setup's tables and secrets: the root's rows, and tables that meet the rules and, for a bond, have the setup's index. -/
structure Hand (y : setup.kernel.Witnesses × setup.kernel.Secrets) where
  rows : Rows
  equal : clip (t.root.half guard).shape rows = rows ∧ if guard then Bond.Equal t.root.pairs rows y.2.2.1 else Bond.Equal t.root.pairs y.2.1.1 rows
  tables : t.kernel.Witnesses
  meets : Spun.Valid.Meets t.kernel t.plansOf tables (t.root.Valid setup.schedules guard setup.meaning) ∧ (∀ m x texts s, tables.verdict m x texts s = 0) ∧ ∀ m requests, tables.admits m requests ↔ requests.length ≤ t.kernel.slots
  index : guard → ∀ s z, z.2.1 = y.2.2.1 → tables.index s z = y.1.index s y.2
abbrev Hands : Type := Σ y, t.Hand y
/-- The honest side at all of these. -/
def wide : {guard : Bool} → (t : Bound setup base guard) → Ridden p128 t.Hands (setup.kernel.Both (base.plans setup.schedules.pair))
  | true, t => let root (x : t.Hands) : t.kernel.model.Weights := ⟨x.2.rows, x.2.equal.1, trivial⟩
    ⟨t.kernel, t.plansOf, (), t.request, true, t.kernel.model, t.kernel.plansOf t.plansOf false, (·.2.tables.model), root, (·.2.tables), fun x => (root x, x.1.2.2), fun r d => (d, r.2)⟩
  | false, t => let mix (x : t.Hands) : t.kernel.Secrets := (x.1.2.1, ⟨x.2.rows, x.2.equal.1, trivial⟩)
    ⟨t.kernel, t.plansOf, (), t.request, false, (t.kernel.at []).safe, t.kernel.plansOf t.plansOf true, (·.2.tables.safe []), fun x => (x.2.tables.load [] (mix x)).2, (·.2.tables), mix,
      fun r d => (Tied.retape [setup.kernel.tail - 1, setup.kernel.rows - 1] r.1, d)⟩
open Proof
theorem fits : t.wide.front = guard ∧ t.wide.B.guess t.wide.H ≤ 1 / 2 ^ 381 ∧ ∃ V, t.wide.Fits (fun z => setup.kernel.Shares (base.plans setup.schedules.pair) z.1.1 t.wide.front z.1.2) V t.both.certs t.both.tails (1 / 2 ^ 180) (2 ^ 25) (2 ^ 53) := by
  obtain ⟨⟨pass, -, -, granted⟩, each, calls, -⟩ := Root.settled (owed setup) t.accepted (if guard then fun _ => True else setup.meaning.Format) (if guard then setup.meaning.Shaped else fun _ => True)
  obtain ⟨⟨a, b, -, e⟩, rare, guess, u, -, y, z⟩ := honest_plain (S := t.kernel) (Bool.and_eq_true_iff.1 t.planned).1 rfl rfl rfl
  have one : t.kernel.Settled := fun s => ⟨(each s).1, ⟨Guarded.fed pass granted s⟩⟩
  obtain ⟨⟨slot, formed, valid⟩, -⟩ := of_decide_eq_true t.beside
  have k (w : t.Hands) := And.intro w.2.meets w.2.index
  have drops w x point := (Spun.side_drops pass one a (k w).1.1 b e () x [] point).trans rare
  have serves : t.plansOf.opens ≤ t.plansOf.opens * t.plansOf.serves := Nat.le_mul_of_pos_right _ (some_root t.planned).1
  have met w y (v : t.root.Valid _ guard _ y) := And.intro (k w).1.1 (And.intro v (And.intro (((k w).1.2.2 () [⟨0, t.request.1, t.request.2⟩]).2 slot.ge)
    (And.intro (show t.kernel.relation y.1 () t.request.1 t.request.2 from ⟨trivial, decide_eq_true formed, fun _ _ => Option.isSome_map.trans (Option.isSome_of_eq_some (if_pos valid))⟩) ((k w).1.2.1 () y [t.request] 0))))
  have most : t.kernel.toPair.sizes.batch ≤ 2 ^ 51 := z.trans (by unfold tier; split <;> norm_num)
  have long := t.kernel.lengths; have sides := Guarded.sides pass; have plans := Guarded.planSides a
  have q : t.kernel.queries + t.kernel.guard.queries + 2 * t.kernel.index.counts.sum ≤ 2 ^ 48 := calls
  simp only [Pair.sizes, Programs.queries] at y q
  replace most : effort (t.kernel.online false) + 1 ≤ 2 ^ 51 := most
  cases guard
  · refine ⟨rfl, guess, t.root.Valid _ _ _, ⟨pass, a, one, b, e, rare⟩, fun x => met _ _ x.2.equal.2, ⟨sides.2, plans.2, (each []).1.2, fun x => (k x).1.1.2.1 [], serves, rfl⟩,
      fun x point => le_add_self.trans (drops x _ point), ⟨long.2.1, Nat.mul_le_mul_left 2 u, show t.kernel.guard.proverSizes.start ≤ _ by omega, show effort (t.kernel.online false) ≤ _ by omega,
        show 47 + queriesOf (t.kernel.guard.offline · |>.moves) ≤ _ by omega⟩, ?_⟩
    rintro x s r d _ u v ⟨⟨⟩, c⟩ c'
    obtain ⟨tail, two, room, -⟩ := of_decide_eq_true plans.1; have rows := (of_decide_eq_true sides.1).2.2.1
    have e : t.kernel.model.tailOf _ (t.wide.join r d).1 1 = setup.kernel.model.tailOf _ r.1 1 :=
      retape_leaf _ two (le_of_eq_of_le (by simp only [volume_cons]; erw [Nat.sub_add_cancel tail, Nat.sub_add_cancel rows]; exact congrArg _ (Nat.mul_one _)) room)
    exact ⟨congrArg (fun τ => [(given, _, column _ (t.kernel.model.wordOf τ _)), _]) e, Eq.mpr (congrArg (t.kernel.model.CpIndex _ · v) e) c, c'⟩
  · refine ⟨rfl, guess, t.root.Valid _ _ _, ⟨pass, a, one, b, e, rare⟩, fun x => met _ _ x.2.equal.2, ⟨sides.1, plans.1, ⟨(each []).1.1.1, nofun⟩, fun x => (k x).1.1.1, serves, rfl⟩,
      fun x point => le_self_add.trans (drops x (t.wide.mix x) point), ⟨long.1, Nat.mul_le_mul_left 2 u, show t.kernel.proverSizes.start ≤ _ by omega, show effort (t.kernel.online false) ≤ _ by omega,
        show 47 + queriesOf (t.kernel.offline · |>.moves) ≤ _ by omega⟩, ?_⟩
    rintro x s r d _ u v ⟨⟨⟩, z, c⟩ c'
    have e : ((t.wide.W x).load s (t.wide.mix x)).2.1 = (x.1.1.load s x.1.2).2.1 := congrArg (t.kernel.full x.1.2.2.1) ((k x).2 rfl s _ rfl)
    exact ⟨congrArg (fun w => [_, (guardWord, _, column _ (t.kernel.safe.wordOf _ w))]) e, c', z, c.trans (by rw [← e]; rfl)⟩
theorem each : t.wide.Each (fun z => setup.kernel.Shares (base.plans setup.schedules.pair) z.1.1 guard z.1.2) t.both.certs t.both.tails (1 / 2 ^ 180) (2 ^ 25) (2 ^ 53 + 2 ^ 48) := fun z => by
  obtain ⟨V, f⟩ := (fits t).2.2
  cases guard <;> exact ⟨V, (f.more (Nat.le_add_right ..)).only z⟩
theorem facts : let D := t.wide; D.front = guard ∧ D.B.guess D.H ≤ 1 / 2 ^ 381 ∧ D.B.toils false 32 ∧ effort (D.B.online true) ≤ 2 ^ 53 ∧ D.B.describe D.mode = t.root.papers.describe ∧
    D.H.opens = t.places ∧ D.plans.opens * D.plans.serves = t.places * t.plansOf.serves := by
  have a := (fits t).2.1; have b := (honest_plain (S := t.kernel) (Bool.and_eq_true_iff.1 t.planned).1 rfl rfl rfl).1.2.2.1 false
  have c := (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 t.planned).1).1).2).2.2.1
  have d : tier (t.root.on setup.schedules guard).pair ≤ 2 ^ 51 := by unfold tier; split <;> norm_num
  have : effort ((t.root.on setup.schedules guard).pair.online true) ≤ 2 ^ 53 := by unfold Pair.batchEffort at c; omega
  cases guard <;> exact ⟨rfl, a, b, this, rfl, rfl, rfl⟩
theorem rootFacts (x : t.Hands) : let A := t.wide.A; let h := t.told.1
    (A.code = h.code ∧ A.longer = h.longer ∧ A.rows = h.rows ∧ A.tail = h.tail ∧ domLeaf A.toGround = domLeaf setup'.kernel.toGround) ∧ (t.wide.root x).1 = x.2.rows ∧
    ∀ {a b} (d : Tape p128 a b), A.tailOf t.wide.plans (Tied.retape [h.tail - 1, h.rows - 1] d) 1 = tapeLeaf d 1 [h.tail - 1, h.rows - 1] := by
  obtain ⟨_, f⟩ := each t x
  obtain ⟨tail, two, room, -⟩ := of_decide_eq_true f.side.2.1; have rows := (of_decide_eq_true f.side.1).2.2.1
  have e {a b} (d : Tape p128 a b) := Proof.retape_leaf (shape := [t.wide.A.tail - 1, t.wide.A.rows - 1]) d two (le_of_eq_of_le (by simp only [volume_cons]; erw [Nat.sub_add_cancel tail, Nat.sub_add_cancel rows]; exact congrArg _ (Nat.mul_one _)) room)
  have dom : domLeaf t.kernel.toGround = domLeaf setup'.kernel.toGround := by obtain ⟨⟨_, _, _ | _⟩, _⟩ := setup' <;> rfl
  cases guard
  · exact ⟨⟨rfl, rfl, rfl, rfl, dom⟩, (clip_congr fun l m => if_pos m).trans x.2.equal.1, e⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl, dom⟩, rfl, e⟩
theorem carried (t' : Bound setup' base' g') (same : t.told = t'.told) (x : t.Hands) (x' : t'.Hands) (k : x.2.rows = x'.2.rows) (d) {side} : let D := t.wide; let D' := t'.wide; let d' := Tied.retape [t.told.1.tail - 1, t.told.1.rows - 1] d
    Shows side (D'.name, ⟨(D'.A.codeAt true).n, 16 * D'.A.rows⟩, D'.word x' d) ∧ D'.A.CpIndex (D'.root x') (D'.A.tailOf D'.plans d 1) side.data.1 →
    Shows side (D.name, ⟨(D.A.codeAt true).n, 16 * D.A.rows⟩, D.word x d') ∧ D.A.CpIndex (D.root x) (D.A.tailOf D.plans d' 1) side.data.1 := by
  obtain ⟨a, b, c⟩ := rootFacts (setup' := setup) t x; obtain ⟨a', b', -⟩ := rootFacts (setup' := setup) t' x'
  simp only [Shows, Ridden.word, System.CpIndex, c, b, b', k]
  simp only [System.wordOf, System.rowsOf, System.tailOf, Programs.codeAt, a, a', same, imp_self]
theorem shapes (t' : Bound setup' base' g') (same : t.told = t'.told) (x' : t'.Hands) (some c) : ((t.wide.bond some).copy c).2 = (t.wide.bond some).order t'.wide.rider.part.copy.2 setup.copyShape c := by
  have a := (rootFacts (setup' := setup) t some.1).1; have a' := (rootFacts (setup' := setup) t' x').1
  rw [show t'.wide.rider.part.copy.2 = Iop.Size.tree ⟨(t.wide.A.codeAt true).n, 16 * t.wide.A.rows⟩ (.salted 2 false, false) from
    congrArg (Iop.Size.tree · _) (show (⟨(t'.wide.A.codeAt true).n, 16 * t'.wide.A.rows⟩ : Iop.Size) = _ by simp only [Programs.codeAt, a, a', same])]
  cases guard <;> cases c <;> rfl
end Bound
namespace Joined
variable {setup : Setup} {provider : Footing setup} {guard : Bool} (t : Joined provider guard)
abbrev bound : Bound setup provider.plans guard := { t with }
def hand (x : setup.kernel.Secrets) : t.bound.Hand (provider.tables, x) := ⟨t.rows x, t.equal x, (t.filled x.1).choose, (t.filled x.1).choose_spec.1, fun g s z e => (t.filled x.1).choose_spec.2 g s z x.2 e⟩
theorem ridden_eq : t.ridden = t.bound.wide.pull fun x => ⟨_, t.hand x⟩ := by cases guard <;> rfl
theorem free_eq : t.free = t.bound.wide.pull fun z => ⟨_, (t.under z.1).hand z.2⟩ := by cases guard <;> rfl
end Joined
namespace Tied
variable {setup : Setup} {provider : Provider setup} {guard : Bool} (t : Tied provider guard)
abbrev bound : Bound setup provider.plans guard := { t with }
def hand (x : setup.kernel.Secrets) : t.bound.Hand (provider.tables, x) := ⟨t.rows x, t.equal x, (t.filled x.1).choose, (t.filled x.1).choose_spec.1, fun g s z e => (t.filled x.1).choose_spec.2 g s z x.2 e⟩
theorem ridden_eq : t.ridden = t.bound.wide.pull fun x => ⟨_, t.hand x⟩ := by cases guard <;> rfl
end Tied
end KL.Final
