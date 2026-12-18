-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRide.lean: zero knowledge of a setup's service that also shows roots, with their twin and bond. -/
import KL.FinalRoots
import KL.RideAlso
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal
variable {setup : Setup} (provider : Provider setup)
/-- A bond or twin that the provider shows: files and plans that pass their checks, its one request, and a rule for the root's rows. -/
structure Tied (guard : Bool) where
  root : Bond.Root
  plans : Scrolls
  request : List Token × List Token
  accepted : (root.ahead setup.schedules setup.layout guard ()).isSome
  planned : root.planned setup.schedules guard provider.plans plans (tier (root.on setup.schedules guard).pair)
  beside : root.beside setup.schedules guard request
  rows : setup.Weights × setup.Safeguard → Rows
  equal : ∀ x, clip (root.half guard).shape (rows x) = rows x ∧ if guard then Bond.Equal root.pairs (rows x) x.2.1 else Bond.Equal root.pairs x.1.1 (rows x)
namespace Tied
variable {provider} {guard : Bool} (t : Tied provider guard)
abbrev kernel := t.root.spun setup.schedules guard setup.meaning
abbrev both := scrolls guard provider.plans t.plans
abbrev plansOf := t.both.plans (t.root.on setup.schedules guard).pair
/-- At how many places it reads a copy. -/
abbrev places := Scrolls.opens (t.root.on setup.schedules guard).pair
theorem filled (w : setup.Weights) : type_of% (witnesses' (M := setup.meaning) (Proof.owed setup) t.accepted t.planned
    (let W := provider.tables; ⟨{ W.model with blank := w }, W.safe, W.index, W.carries, W.blank, 0, fun _ _ => False, 0⟩) ⟨provider.meets.1, provider.meets.2.1⟩) :=
  witnesses' (Proof.owed setup) t.accepted t.planned _ ⟨provider.meets.1, provider.meets.2.1⟩
/-- A tape with the same tail. -/
def retape {a b c d} (shape : List ℕ) (t : Tape p128 a b) : Tape p128 c d := fun _ i => (tapeLeaf t 1 shape ((box shape).getD i []), 0)
/-- The honest side: the root's own draws, and the provider's tail for the copy that is shared. -/
def ridden : {guard : Bool} → Tied provider guard → Ridden p128 setup.kernel.Secrets (setup.kernel.Both provider.planned)
  | true, t => let W x := (t.filled x.1).choose; let root x : t.kernel.model.Weights := ⟨t.rows x, (t.equal x).1, trivial⟩
    ⟨t.kernel, t.plansOf, (), t.request, true, t.kernel.model, t.kernel.plansOf t.plansOf false, (W · |>.model), root, W, fun x => (root x, x.2), fun r d => (d, r.2)⟩
  | false, t => let W x := (t.filled x.1).choose; let mix x : t.kernel.Secrets := (x.1, ⟨t.rows x, (t.equal x).1, trivial⟩)
    ⟨t.kernel, t.plansOf, (), t.request, false, (t.kernel.at []).safe, t.kernel.plansOf t.plansOf true, (W · |>.safe []), fun x => ((W x).load [] (mix x)).2, W, mix,
      fun r d => (retape [setup.kernel.tail - 1, setup.kernel.rows - 1] r.1, d)⟩
end Tied
variable (shown : ∀ guard, Option (Tied provider guard))
namespace Provider
abbrev kinds := [false, true].filter (shown · |>.isSome)
def riding (i : {g // g ∈ provider.kinds shown}) := ((shown i.1).get (List.mem_filter.1 i.2).2).ridden
end Provider
namespace Proof
variable {provider} {guard : Bool} (t : Tied provider guard)
theorem retape_leaf {a b c d shape} (t : Tape p128 a b) (two : 2 ≤ c) (room : volume shape ≤ d) : tapeLeaf (Tied.retape shape t : Tape p128 c d) 1 shape = tapeLeaf t 1 shape :=
  (clip_congr fun l m => by rw [dif_pos ⟨two, (flat_lt m).trans_le room⟩]; simp [Tied.retape, box_flat m]; rfl).trans (clip_clip _ _)
theorem fits : t.ridden.front = guard ∧ t.ridden.B.guess t.ridden.H ≤ 1 / 2 ^ 381 ∧ ∃ V, t.ridden.Fits (setup.kernel.Shares provider.planned provider.tables t.ridden.front) V t.both.certs t.both.tails (1 / 2 ^ 180) (2 ^ 25) (2 ^ 53) := by
  obtain ⟨⟨pass, -, -, granted⟩, each, calls, -⟩ := Root.settled (owed setup) t.accepted (if guard then fun _ => True else setup.meaning.Format) (if guard then setup.meaning.Shaped else fun _ => True)
  obtain ⟨⟨a, b, -, e⟩, rare, guess, u, -, y, z⟩ := honest_plain (S := t.kernel) (Bool.and_eq_true_iff.1 t.planned).1 rfl rfl rfl
  have one : t.kernel.Settled := fun s => ⟨(each s).1, ⟨Guarded.fed pass granted s⟩⟩
  obtain ⟨⟨slot, formed, valid⟩, -⟩ := of_decide_eq_true t.beside
  have k w := (t.filled w).choose_spec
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
  · refine ⟨rfl, guess, t.root.Valid _ _ _, ⟨pass, a, one, b, e, rare⟩, fun x => met _ _ (t.equal x).2, ⟨sides.2, plans.2, (each []).1.2, fun x => (k x.1).1.1.2.1 [], serves, rfl⟩,
      fun x point => le_add_self.trans (drops x.1 _ point), ⟨long.2.1, Nat.mul_le_mul_left 2 u, show t.kernel.guard.proverSizes.start ≤ _ by omega, show effort (t.kernel.online false) ≤ _ by omega,
        show 47 + queriesOf (t.kernel.guard.offline · |>.moves) ≤ _ by omega⟩, ?_⟩
    rintro x s r d _ u v ⟨⟨⟩, c⟩ c'
    obtain ⟨tail, two, room, -⟩ := of_decide_eq_true plans.1; have rows := (of_decide_eq_true sides.1).2.2.1
    have e : t.kernel.model.tailOf _ (t.ridden.join r d).1 1 = setup.kernel.model.tailOf _ r.1 1 :=
      retape_leaf _ two (le_of_eq_of_le (by simp only [volume_cons]; erw [Nat.sub_add_cancel tail, Nat.sub_add_cancel rows]; exact congrArg _ (Nat.mul_one _)) room)
    exact ⟨congrArg (fun τ => [(given, _, column _ (t.kernel.model.wordOf τ _)), _]) e, Eq.mpr (congrArg (t.kernel.model.CpIndex _ · v) e) c, c'⟩
  · refine ⟨rfl, guess, t.root.Valid _ _ _, ⟨pass, a, one, b, e, rare⟩, fun x => met _ _ (t.equal x).2, ⟨sides.1, plans.1, ⟨(each []).1.1.1, nofun⟩, fun x => (k x.1).1.1.1, serves, rfl⟩,
      fun x point => le_self_add.trans (drops x.1 (t.ridden.mix x) point), ⟨long.1, Nat.mul_le_mul_left 2 u, show t.kernel.proverSizes.start ≤ _ by omega, show effort (t.kernel.online false) ≤ _ by omega,
        show 47 + queriesOf (t.kernel.offline · |>.moves) ≤ _ by omega⟩, ?_⟩
    rintro x s r d _ u v ⟨⟨⟩, z, c⟩ c'
    have e : ((t.ridden.W x).load s (t.ridden.mix x)).2.1 = (provider.tables.load s x).2.1 := congrArg (t.kernel.full x.2.1) ((k x.1).2 rfl s _ x.2 rfl)
    exact ⟨congrArg (fun w => [_, (guardWord, _, column _ (t.kernel.safe.wordOf _ w))]) e, c', z, c.trans (by rw [← e]; rfl)⟩
theorem beside (apart : ∀ a ∈ shown true, ∀ b ∈ shown false, a.root.papers.describe ≠ b.root.papers.describe) {wide} (few : ∀ g, ∀ t ∈ shown g, t.places ≤ wide) :
    setup.kernel.Beside provider.planned (provider.riding shown) wide (1 / 2 ^ 381) := by
  have facts {g} (t : Tied provider g) : t.ridden.B.describe t.ridden.mode = t.root.papers.describe ∧ t.root.papers.describe.length = 128 ∧ Unrelated t.root.papers.describe setup.schedules.describe := by
    obtain ⟨-, ⟨a, b⟩, -⟩ := of_decide_eq_true t.beside; replace b := of_decide_eq_true b
    cases g <;> exact ⟨rfl, a, b⟩
  refine ⟨fun i j e => Subtype.ext ((fits _).1.symm.trans (e.trans (fits _).1)), fun i => ⟨fun m => ?_, fun j ne => ?_⟩, fun i => ?_, fun i => ⟨?_, (fits _).2.1, ?_⟩⟩ <;> unfold Provider.riding
  · obtain ⟨a, -, b, c⟩ := facts ((shown i.1).get (List.mem_filter.1 i.2).2)
    have e : setup.schedules.describe <+: setup.kernel.describe m := by obtain ⟨⟨_, _, _ | _⟩, _⟩ := setup; exacts [List.prefix_rfl, List.prefix_append ..]
    exact a ▸ ⟨fun k => (List.prefix_or_prefix_of_prefix k e).elim b c, fun k => c (e.trans k)⟩
  · rw [(facts _).1, (facts _).1]
    have far {a b : Bytes} (l : a.length = 128) (l' : b.length = 128) (n : a ≠ b) : Unrelated a b := ⟨fun k => n (k.eq_of_length (l.trans l'.symm)), fun k => n (k.eq_of_length (l'.trans l.symm)).symm⟩
    refine far (facts _).2.1 (facts _).2.1 ?_
    obtain ⟨_ | _, _⟩ := i <;> obtain ⟨_ | _, _⟩ := j
    exacts [absurd rfl ne, (apart _ (Option.get_mem _) _ (Option.get_mem _)).symm, apart _ (Option.get_mem _) _ (Option.get_mem _), absurd rfl ne]
  all_goals
    have a := few _ _ (Option.get_mem (List.mem_filter.1 i.2).2)
    generalize (shown i.1).get _ = t at a ⊢; obtain ⟨-, -, b, c, -⟩ := of_decide_eq_true t.beside; replace c := of_decide_eq_true c.1
    obtain ⟨_ | _, _⟩ := i <;> first | exact ⟨b, c⟩ | exact a | rfl
end Proof
end KL.Final
