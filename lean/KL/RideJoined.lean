-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RideJoined.lean: bond and twin as in KL/FinalRide and KL/FinalRideServe, whose proofs these are, over plans and one-time tables alone. -/
import KL.FinalRideServe
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal
structure Footing (setup : Setup) where
  plans : Scrolls
  tables : setup.kernel.Witnesses
  meets : setup.kernel.Meets (plans.plans setup.schedules.pair) tables
  passes : (plans.plans setup.schedules.pair).passes setup.kernel.toPair
variable {setup : Setup} (provider : Footing setup)
abbrev Footing.planned : PairPlans := provider.plans.plans setup.schedules.pair
structure Joined (guard : Bool) where
  root : Bond.Root
  plans : Scrolls
  request : List Token × List Token
  accepted : (root.ahead setup.schedules setup.layout guard ()).isSome
  planned : root.planned setup.schedules guard provider.plans plans (tier (root.on setup.schedules guard).pair)
  beside : root.beside setup.schedules guard request
  rows : setup.Weights × setup.Safeguard → Rows
  equal : ∀ x, clip (root.half guard).shape (rows x) = rows x ∧ if guard then Bond.Equal root.pairs (rows x) x.2.1 else Bond.Equal root.pairs x.1.1 (rows x)
namespace Joined
variable {provider} {guard : Bool} (t : Joined provider guard)
abbrev kernel := t.root.spun setup.schedules guard setup.meaning
abbrev both := scrolls guard provider.plans t.plans
abbrev plansOf := t.both.plans (t.root.on setup.schedules guard).pair
/-- At how many places it reads a copy. -/
abbrev places := Scrolls.opens (t.root.on setup.schedules guard).pair
theorem filled (w : setup.Weights) : type_of% (witnesses' (M := setup.meaning) (Proof.owed setup) t.accepted t.planned
    (let W := provider.tables; ⟨{ W.model with blank := w }, W.safe, W.index, W.carries, W.blank, 0, fun _ _ => False, 0⟩) ⟨provider.meets.1, provider.meets.2.1⟩) :=
  witnesses' (Proof.owed setup) t.accepted t.planned _ ⟨provider.meets.1, provider.meets.2.1⟩
/-- The honest side: the root's own draws, and the provider's tail for the copy that is shared. -/
def ridden : {guard : Bool} → Joined provider guard → Ridden p128 setup.kernel.Secrets (setup.kernel.Both provider.planned)
  | true, t => let W x := (t.filled x.1).choose; let root x : t.kernel.model.Weights := ⟨t.rows x, (t.equal x).1, trivial⟩
    ⟨t.kernel, t.plansOf, (), t.request, true, t.kernel.model, t.kernel.plansOf t.plansOf false, (W · |>.model), root, W, fun x => (root x, x.2), fun r d => (d, r.2)⟩
  | false, t => let W x := (t.filled x.1).choose; let mix x : t.kernel.Secrets := (x.1, ⟨t.rows x, (t.equal x).1, trivial⟩)
    ⟨t.kernel, t.plansOf, (), t.request, false, (t.kernel.at []).safe, t.kernel.plansOf t.plansOf true, (W · |>.safe []), fun x => ((W x).load [] (mix x)).2, W, mix,
      fun r d => (Tied.retape [setup.kernel.tail - 1, setup.kernel.rows - 1] r.1, d)⟩
open Proof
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
theorem far (other : Setup) (k : t.root.beside other.schedules guard t.request) (m) : Unrelated (t.ridden.B.describe t.ridden.mode) (other.kernel.describe m) := by
  obtain ⟨-, ⟨-, b⟩, -⟩ := of_decide_eq_true k; obtain ⟨b, c⟩ := of_decide_eq_true b
  have e : other.schedules.describe <+: other.kernel.describe m := by obtain ⟨⟨_, _, _ | _⟩, _⟩ := other; exacts [List.prefix_rfl, List.prefix_append ..]
  cases guard <;> exact ⟨fun k => (List.prefix_or_prefix_of_prefix k e).elim b c, fun k => c (e.trans k)⟩
theorem nextTo {P : Bool → Prop} (J : ∀ i : Subtype P, Joined provider i.1) (apart : ∀ a b, (J ⟨true, a⟩).root.papers.describe ≠ (J ⟨false, b⟩).root.papers.describe) {wide} (few : ∀ i, (J i).places ≤ wide) :
    setup.kernel.Beside provider.planned (J · |>.ridden) wide (1 / 2 ^ 381) := by
  have facts {g} (t : Joined provider g) : t.ridden.B.describe t.ridden.mode = t.root.papers.describe ∧ t.root.papers.describe.length = 128 := by
    obtain ⟨-, ⟨a, -⟩, -⟩ := of_decide_eq_true t.beside
    cases g <;> exact ⟨rfl, a⟩
  refine ⟨fun i j e => Subtype.ext ((fits _).1.symm.trans (e.trans (fits _).1)), fun i => ⟨far _ setup (J i).beside, fun j ne => ?_⟩, fun i => ?_, fun i => ⟨?_, (fits _).2.1, ?_⟩⟩
  · rw [(facts _).1, (facts _).1]
    have far {a b : Bytes} (l : a.length = 128) (l' : b.length = 128) (n : a ≠ b) : Unrelated a b := ⟨fun k => n (k.eq_of_length (l.trans l'.symm)), fun k => n (k.eq_of_length (l'.trans l.symm)).symm⟩
    refine far (facts _).2 (facts _).2 ?_
    obtain ⟨_ | _, _⟩ := i <;> obtain ⟨_ | _, _⟩ := j
    exacts [absurd rfl ne, (apart _ _).symm, apart _ _, absurd rfl ne]
  all_goals
    have a := few i
    generalize J i = t at a ⊢; obtain ⟨-, -, b, c, -⟩ := of_decide_eq_true t.beside; replace c := of_decide_eq_true c.1
    obtain ⟨_ | _, _⟩ := i <;> first | exact ⟨b, c⟩ | exact a | rfl
theorem second : effort (t.ridden.B.online true) ≤ 2 ^ 53 := by
  have k := (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 t.planned).1).1).2).2.2.1
  have most : tier (t.root.on setup.schedules guard).pair ≤ 2 ^ 51 := by unfold tier; split <;> norm_num
  have : effort ((t.root.on setup.schedules guard).pair.online true) ≤ 2 ^ 53 := by unfold Pair.batchEffort at k; omega
  cases guard <;> exact this
set_option maxHeartbeats 1000000 in
theorem sits : Spun.Sits provider.tables t.ridden := by
  obtain ⟨⟨pass, -, -, granted⟩, each, -⟩ := Root.settled (owed setup) t.accepted (if guard then fun _ => True else setup.meaning.Format) (if guard then setup.meaning.Shaped else fun _ => True)
  obtain ⟨⟨a, -, light, -⟩, -⟩ := honest_plain (S := t.kernel) (Bool.and_eq_true_iff.1 t.planned).1 rfl rfl rfl
  have one : t.kernel.Settled := fun s => ⟨(each s).1, ⟨Guarded.fed pass granted s⟩⟩
  have slot := (of_decide_eq_true t.beside).1.1; have k w := (t.filled w).choose_spec
  have c := (checked setup.accepted).1; have one' := Spun.settled c; have plans' := Guarded.planSides provider.passes
  have sides := Guarded.sides pass; have plans := Guarded.planSides a; have sides' := Guarded.sides c.passes
  cases guard
  · obtain ⟨none, kinds⟩ := (of_decide_eq_true t.beside).2.2.2.2 rfl
    obtain ⟨same, laid, -⟩ := System.SameOnce.eq (A := t.kernel.model) (B := setup.kernel.model) ⟨rfl, rfl, rfl, rfl, fun l s => draws_eq kinds (by have := tries_mem setup.schedules.model l s; cases l <;> exact this) rfl rfl⟩ sides.1 sides'.1
    refine ⟨⟨slot, light, congrArg (Index.pieces { · with carried := [], spare := 0 }) none⟩, fun x r d => ?_⟩
    let S := setup.kernel.model; let q : t.kernel.model.scheme.Prover := ⟨x.1, S.tailOf _ r.1 0, fun _ _ => column S.rows (S.wordOf (S.tailOf _ r.1 1) x.1.1), fun _ => S.attemptOnce _ provider.tables.model false x.1 r.1⟩
    refine ⟨⟨q, ((t.kernel.workers _ (t.ridden.W x) t.kernel.bareKinds id id).committers (t.ridden.mix x) (t.ridden.join r d)).safeguard⟩, fun s next h => ?_, fun s σ => ⟨rfl, ?_⟩⟩
    · obtain ⟨tail, two, room, -⟩ := of_decide_eq_true plans.1; have rows := (of_decide_eq_true sides.1).2.2.1
      have e : t.kernel.model.tailOf _ (t.ridden.join r d).1 1 = setup.kernel.model.tailOf _ r.1 1 :=
        retape_leaf _ two (le_of_eq_of_le (by simp only [volume_cons]; erw [Nat.sub_add_cancel tail, Nat.sub_add_cancel rows]; exact congrArg _ (Nat.mul_one _)) room)
      obtain ⟨u, v, w⟩ := System.once_accepts sides'.1 plans'.1 ⟨(one' []).1.1.1, nofun⟩ provider.meets.1 given s x.1 r.1 (next := fun a u => t.kernel.indexScheme.Accepts s (t.kernel.guardProver _ (t.ridden.W x) (t.ridden.mix x) d) 1 (next a u)) fun u cu => Spun.Valid.accepts t.kernel _ _ pass a one (k x.1).1.1 (t.ridden.mix x) d s (next := next [_] (u, [])) fun v cv =>
        h [_] [_] u v (congrArg (fun τ => [(given, _, column _ (t.kernel.model.wordOf τ _)), _]) e) ⟨Eq.mpr (congrArg (t.kernel.model.CpIndex _ · u) e) cu, cv⟩
      exact ⟨u, v, fun point second l => ⟨(w point second l).1, Eq.mpr (congrArg (Iop.Verifier.Accepts _ _ · _ _) (congrFun₂ (same false second) ..)) (w point second l).2⟩⟩
    · exact release_eq (q := q) σ laid ⟨rfl, rfl, rfl, rfl, rfl⟩
  have same s := System.SameOnce.eq (A := (t.kernel.at s).safe) (B := (setup.kernel.at s).safe) ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩ sides.2 sides'.2
  refine ⟨⟨slot, light, rfl⟩, fun x r d => ?_⟩
  let q := setup.kernel.guardProver provider.planned provider.tables x r.2; let q' : t.kernel.indexScheme.Prover := ⟨x.2, q.randomness, q.copy, q.attempt⟩
  refine ⟨⟨((t.kernel.workers _ (t.ridden.W x) t.kernel.bareKinds id id).committers (t.ridden.mix x) (t.ridden.join r d)).model, fun _ h => Option.some.inj h ▸ q'⟩, fun s next h => ?_, fun s σ => ⟨rfl, ?_⟩⟩
  · refine System.once_accepts sides.1 plans.1 ⟨(one []).1.1.1, nofun⟩ (k x.1).1.1.1 given s _ d fun u cu => ?_
    have e : ((t.ridden.W x).load s (t.ridden.mix x)).2.1 = (provider.tables.load s x).2.1 := congrArg (t.kernel.full x.2.1) ((k x.1).2 rfl s _ x.2 rfl)
    obtain ⟨u, v, w⟩ := System.once_accepts (S := (setup.kernel.at s).safe) sides'.2 plans'.2 (one' s).1.2 (provider.meets.2.1 s) guardWord s (provider.tables.load s x).2 r.2 (next := next [_] (u, [])) fun v ⟨z, cv⟩ =>
      h [_] [_] u v (congrArg (fun w => [_, (guardWord, _, column _ (t.kernel.safe.wordOf _ w))]) e) ⟨cu, z, cv.trans (by rw [← e]; rfl)⟩
    exact ⟨u, v, fun point second l => ⟨(w point second l).1, Eq.mpr (congrArg (Iop.Verifier.Accepts _ _ · _ _) (congrFun₂ ((same s).1 false second) ..)) (w point second l).2⟩⟩
  exact release_eq (q := q') (q' := q) σ (congrArg ({ · with label := "safeguard", linkLabel := "link2", sampleLabel := "sample2" }) (same []).2.1) ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem takes {hash y} (k : t.ridden.Passes (endRule.on hash) y) (other : Setup) (same : t.root.on setup.schedules guard = t.root.on other.schedules guard) (yes : (t.root.ahead other.schedules other.layout guard ()).isSome) :
    let ids := order guard (y.1, y.2.1.safeguardCommitment); (compares other (some t.root) guard ids.1 ids.2 (t.request.1, t.request.2, (y.2.1, none, none), [y.2.2])).evaluate hash = true := by
  obtain ⟨a, ⟨m, m', z⟩, b⟩ := k
  simp only [compares, Rooted.check, Option.elim, Root.check, Bond.passes, through_evaluate_bind, show ∀ c, order guard (order guard c) = c by cases guard <;> exact fun _ => rfl]
  unfold Root.bitCheck relinkedBitCheck; rw [show (before _ _ _ _ (t.root.rest other.schedules other.layout guard)).isSome = true from yes, ← same]
  let B := (t.root.on setup.schedules guard).guarded (t.root.meaning other.schedules guard); let P := (B.strings.at (T := B.kinds other.kernel.bareKinds id) ()).laidOutWithLinks (Iop.FamilyLayout.at (T := B.kinds other.kernel.bareKinds id) B.strings B.spun ())
  have u := (evaluate_underRule (rule := endRule) hash _).trans (check_linked P (endRule.on hash) y.1 _ t.request.1 t.request.2 (y.2.1, none, none) rfl)
  have v := (evaluate_underRule (rule := endRule) hash _).trans (read_linked P (endRule.on hash) (y.1, y.2.1.safeguardCommitment) ({ y.2.1 with client := [] }, none, none) [y.2.2])
  refine (congrArg₂ (· && ·) u (congrArg (fun v : ℕ → Option ℕ => (v (number ((y.2.1.client.drop 1).take 4))).isSome) v)).trans (Bool.and_eq_true_iff.2 ⟨?_, ?_⟩)
  · erw [LinkedProtocol.check, Protocol.checkLinked, Check.at_bind, resolve_none _ y.2.1 m m', Option.bind_some]
    cases guard <;> erw [(anyMeaning _ _ _ _ _ _ _).1] <;> exact congrArg Option.isSome a
  erw [Protocol.bitCheckLinked, Check.at_bind, resolve_none _ { y.2.1 with client := [] } m m', Option.bind_some]
  cases guard <;> erw [(anyMeaning _ _ _ _ _ _ _).2] <;> exact congrArg₂ (fun l n => (Option.bind l (List.lookup n)).isSome) b z
end Joined
end KL.Final
