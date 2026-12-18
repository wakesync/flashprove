-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueLife.lean: copies on given masters, with tables that are part of the secrets. After KL/KitsTroupe. -/
import KL.GlueTroupe
import KL.KitsFleet
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.auxLemma false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits
open VerifiableInference Ride Star
variable {R Tail X : Type}
/-- All that a copy's side takes from its secrets. -/
structure Life.Other (A : Life R Tail) (X : Type) where
  bare : Honest (fun m => on (A.Q m) (A.rounds m) A.pieces A.model A.guard) X A.Tape R
  told : X → VerifiableInference.Batch A.T.Mode → BatchLeak R
  admits : A.T.Mode → List ClientRequest → Prop
  word : Bool → X → Tail → List Bytes → ℕ → Bytes
  answer : Bool → X → Tail → List Bytes → Bytes → Bytes
  copy : Bool → X → A.T.Randomness → List Bytes → ℕ → Bytes
  tries : Bool → X → Tail → A.T.Randomness → List Bytes → Bytes → Attempts ℕ (Bytes × (ℕ → Bytes))
abbrev Life.over (A : Life R Tail) (D : A.Other X) : Life R Tail := { A with Secrets := X, bare := D.bare, told := D.told, admits := D.admits, word := D.word, answer := D.answer, copy := D.copy, tries := D.tries }
abbrev Life.own (A : Life R Tail) : A.Other A.Secrets := ⟨A.bare, A.told, A.admits, A.word, A.answer, A.copy, A.tries⟩
/-- The same at the simulator's secrets alone. -/
abbrev Life.Other.fixed {A : Life R Tail} (D : A.Other X) : A.Other Unit := let b := D.bare.blank
  ⟨{ D.bare with committers m _ := D.bare.committers m b, strategy m _ := D.bare.strategy m b, slot := D.bare.slot, seededTape := D.bare.seededTape, relation _ := D.bare.relation b, reports _ := D.bare.reports b, Valid _ := True, blank := () },
    fun _ => D.told b, fun _ _ => True, fun c _ => D.word c b, fun c _ => D.answer c b, fun c _ => D.copy c b, fun c _ => D.tries c b⟩
abbrev Sites.over (S : Sites R Tail) {X : _ → Type} (D : ∀ e, (S.life e).Other (X e)) : Sites R Tail := { S with life e := (S.life e).over (D e) }
theorem Sites.fixed_program [Fintype Tail] [Nonempty Tail] (S : Sites R Tail) {X : _ → Type} (D : ∀ e, (S.life e).Other (X e)) : (S.over D).program = (S.over fun e => (D e).fixed).program := by
  delta Sites.program Kits.program; delta Life.program; delta Node.program Life.draft; delta Node.turn Node.bitCheck; delta Node.turn.match_1 Node.bitCheck.match_1 Node.bitCheck.match_3 Life.program.match_1; rfl
/-- The simulator's program reads its own secrets alone. -/
theorem Sites.over_program [Fintype Tail] [Nonempty Tail] (S : Sites R Tail) {X : _ → Type} (D : ∀ e, (S.life e).Other (X e)) (same : ∀ e, (D e).fixed = (S.life e).own.fixed) : (S.over D).program = S.program := by
  have e : @Eq (Program (nodes S.node) _ _) (S.over fun e => (D e).fixed).program (S.over fun e => (S.life e).own.fixed).program := by rw [funext same]
  exact (S.fixed_program D).trans (e.trans (S.fixed_program fun e => (S.life e).own).symm)
end FlashProve.Compiler.Kits
namespace KL.Troupe.Band
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open FlashProve.Compiler.Kits
open _root_.KL.Guarded (sides)
variable {p : ℕ} [Big p] {I X : Type} {C : Troupe p I} (B : C.Band X) (N : ℕ) (L : PairLinks) (K : I → PairLinks) (first : C.Mode) (admits : C.Mode → List ClientRequest → Prop) (trees batches : ℕ) (link : Bool)
abbrev lifeOf (y : X) := (B.member y).life N first (B.secret y) (fun _ => True) (fun _ _ => True) trees batches link
def other : (B.lifeOf N first trees batches link B.blank).Other X := let A := B.lifeOf N first trees batches link
  ⟨B.clad first, fun y => (A y).told (B.secret y), admits, fun c y => (A y).word c (B.secret y), fun c y => (A y).answer c (B.secret y), fun c y => (A y).copy c (B.secret y), fun c y => (A y).tries c (B.secret y)⟩
abbrev life := (B.lifeOf N first trees batches link B.blank).over (B.other N first admits trees batches link)
abbrev livesOf (y : X) := (B.member y).lives N L K first (B.secret y) trees batches
def others : ∀ link, (B.livesOf N L K first trees batches B.blank link).Other X
  | false => B.other N first admits trees batches false
  | true => (B.atLink L K).other N first admits trees batches true
abbrev lives (link) := (B.livesOf N L K first trees batches B.blank link).over (B.others N L K first admits trees batches link)
theorem others_fixed : (B.others N L K first admits trees batches link).fixed = (B.livesOf N L K first trees batches B.blank link).own.fixed := by cases link <;> rfl
theorem lives_marks : let A := B.lives N L K first admits trees batches link; A.bare.blank = B.blank ∧ A.bare.Valid = B.Valid ∧
    ∀ m, A.admits (((B.member B.blank).carried N L K first (B.secret B.blank) trees batches link).1 m) = admits m := by cases link <;> exact ⟨rfl, rfl, fun _ => rfl⟩
variable {B L K} {w b n : ℕ} {g ε : ℝ≥0∞}
theorem lives_run (yes : C.S.passes ∧ (Spun.atLink C.S).passes) (budget : LinkBudget) (y first' blank V a) : let x := B.secret y; let A := ((B.member y).node L first' blank trees budget).narrow V a; let Z := B.lives N L K first admits trees budget.batches link
    let f := (B.member B.blank).carried N L K first (B.secret B.blank) trees budget.batches link; Z.batches = budget.batches ∧ (∀ m l, A.told x ⟨m, l⟩ = Z.told y ⟨f.1 m, l⟩) ∧ ∀ h,
    (A.honest.sample.run h = (Z.honest.sample.run h).map f.2.2 ∧ A.later.draw.run h = (Z.honest.sample.run h).map f.2.2) ∧ ∀ μ r, let kept := (Z.made y μ r).evaluate h
    (¬link → let ρ := C.written N μ (f.2.2 r); (A.honest.release A.honest.first x ρ).evaluate h = (kept.2.1.commitment, kept.files) ∧ ∀ m l, (once A x none ρ m l).run h = (Z.once y (r, kept) (f.1 m) l).run h) ∧
    (link → ∀ k ρ, let ρ := C.written N μ ρ; ((renewal A x ρ k (f.2.2 r)).evaluate h).2 = kept.files ∧ ∀ m l, (once A x (some (k, f.2.2 r)) ρ m l).run h = (Z.once y (r, kept) (f.1 m) l).run h) := by
  have := Troupe.lives_run (C := B.member y) (L := L) (K := K) N first' blank trees yes budget (B.secret y) link V a (fun _ => True) fun _ _ => True
  cases link <;> exact this
variable (k : B.Steady w b n g ε)
include k
theorem lives_word (c y t s) : let A := B.lives N L K first admits trees batches link; let S := C.stamp c; let v := (B.member y).rows c (B.secret y) s
    A.word c y t s = S.word t v ∧ A.answer c y t s = S.answer t v := by
  have := (Troupe.lives_word (C := B.member y) (L := L) (K := K) N first (B.secret y) trees batches (k y) link c).2 (B.secret y) t s
  cases link <;> exact this
variable {N first admits trees batches link}
theorem Steady.bare (met : B.Met admits) : (∃ h : (B.clad first).Hides B.tells admits ⟨C.H.opens, C.H.serves, C.H.spare, ε, g⟩, h.abort = fun _ => ε) ∧
    (B.clad first).Small admits ⟨2 * w + 1, 4 * w + 2, w, n, C.S.toPair.sizes.start, b⟩ ∧ (w + n + 2 ≤ trees → (B.clad first).Within trees (2 ^ 35)) :=
  ⟨Iop.Proof.laidOutHides (draws := B.even first) (bounds := ⟨C.H.opens, C.H.serves, C.H.spare, ε, g⟩) (k.hides first met) (k.noGuess first) (k.setApart first), k.cladSmall first, k.cladWithin first⟩
set_option maxHeartbeats 800000 in
theorem Steady.lifeGood {once asks moves : ℕ} (met : B.Met admits) (room : w + n + 2 ≤ trees) (long : 2 * w + 1 ≤ moves)
    (few : ∀ i second, effort ((C.room i).online second) ≤ asks) (le : C.S.toPair.sizes.start ≤ once) (serves : batches ≤ C.H.serves) (size : ∀ c, (C.S.plansOf C.H c).size ≤ N)
    (only : ∀ c, ∀ q ∈ (C.S.plansOf C.H c).viewOnce.answers, q.2.1 = KL.given → q.1 = givenAns) :
    Nonempty ((B.life N first admits trees batches link).Good ⟨C.H.opens, C.H.serves, C.H.spare, ε, g⟩ ⟨2 * w + 1, 4 * w + 2, w, n, once, b⟩ moves once asks) := by
  obtain ⟨⟨h, u⟩, small, within⟩ := k.bare (first := first) (trees := trees) met
  have yes : C.S.passes := (k B.blank).one.base.1.passes; have one := sides yes; have plans := (k B.blank).one.sides
  have wide := C.S.lengths.imp (·.trans (k B.blank).one.small.1) (·.1.trans (k B.blank).one.small.1)
  have cheap : C.S.model.proverSizes.start ≤ once ∧ C.S.safe.proverSizes.start ≤ once ∧ C.S.index.counts.sum ≤ once := ⟨((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans le, ((Nat.le_add_left ..).trans (Nat.le_add_right ..)).trans le, (Nat.le_add_left ..).trans le⟩
  have light : C.S.toils false 32 := let ⟨_, _, h, _⟩ := (k B.blank).one.base.2; h.light false
  have a y x d s := System.neatOnce (H := C.S.plansOf C.H false) (B.W y).model one.1 KL.given "" "" "" x d s wide.1 (show w ≤ trees by omega) cheap.1
  have a' y s x d := System.neatOnce (S := (C.S.at s).safe) (H := C.S.plansOf C.H true) ((B.W y).safe s) one.2 guardWord "" "" "" x d s wide.2 (show w ≤ trees by omega) cheap.2.1
  have more {s trees shapes} (k : Neat (N := ℕ) (α := Bytes × (ℕ → Bytes)) s none trees shapes (2 * w + 1) once) : Neat s none trees shapes moves once := { k with short τ y := (k.short τ y).imp (·.trans long) (·.trans long) }
  have law : lawOf (B.life N first admits trees batches link).bare.sample = PMF.uniformOfFintype (C.S.Both C.H) := law_uniform (C.S.Both C.H)
  refine ⟨{
    hides := h
    rare _ := by rw [u]
    small := small_mono small ⟨le_rfl, le_rfl, le_rfl, le_rfl, le, le_rfl⟩
    within := within room
    same _ _ _ _ _ _ := rfl
    blind _ _ := ⟨fun _ _ => rfl, fun _ => law ▸ PMF.mem_support_uniformOfFintype (α := C.S.Both C.H) _⟩
    plain := ⟨show guardWord ≠ KL.given by decide, C.S.index.length_pieces.trans_le cheap.2.2, serves, fun
      | false => ⟨⟨nofun, nofun, rfl, rfl⟩, rfl, show KL.given ≠ dom by decide, (a B.blank (B.secret B.blank).1 0 []).1⟩
      | true => ⟨⟨nofun, nofun, rfl, rfl⟩, rfl, show KL.given ≠ dom by decide, (a' B.blank [] ((B.W B.blank).load [] (B.secret B.blank)).2 0).1⟩⟩
    neat := fun
      | false, x, t, o, s => (a x (B.secret x).1 (renew t.tape o.1) s).2.imp fun _ => .imp_right fun k z => ⟨more (k z).1, fun c => ⟨rfl, (k z).2 c⟩⟩
      | true, x, t, o, s => (a' x s ((B.W x).load s (B.secret x)).2 (renew t.tape o.2)).2.imp fun _ => .imp_right fun k z => ⟨more (k z).1, fun c => ⟨rfl, (k z).2 c⟩⟩
    turn m x o t texts := ⟨rfl, fun s d d' c => ?_⟩
    long := fun
      | false, x, t, o, s, z => have k := C.S.model.named_small _ (B.W x).model KL.given "" "" "" one.1 (B.secret x).1 (renew t.tape o.1) s z (x := 0) (y := 0) (z := 0) le_rfl; ⟨k.2.1, k.2.2.1, k.2.2.2.2.2 1 le_rfl le_rfl⟩
      | true, x, t, o, s, z => have k := (C.S.at s).safe.named_small _ ((B.W x).safe s) guardWord "" "" "" one.2 ((B.W x).load s (B.secret x)).2 (renew t.tape o.2) s z (x := 0) (y := 0) (z := 0) le_rfl; ⟨k.2.1, k.2.2.1, k.2.2.2.2.2 1 le_rfl le_rfl⟩
    inner := fun | false, _, _, m | true, _, _, m => ((System.mem_askedOnce _).1 m).2
    opened := fun
      | false, x, t, o, s, z => System.openedBy (B.W x).model one.1 plans.1 KL.given "" "" "" (B.secret x).1 (renew t.tape o.1) s ((k x).one.once.1 _).1 ((of_decide_eq_true light).1 false) cheap.1 z
      | true, x, t, o, s, z => System.openedBy (S := (C.S.at s).safe) ((B.W x).safe s) one.2 plans.2 guardWord "" "" "" ((B.W x).load s (B.secret x)).2 (renew t.tape o.2) s (((k x).1 s (B.secret x)).once.2 _).1 ((of_decide_eq_true light).1 true) cheap.2.1 z
    law s z seen answer := (C.S.model.lawOnce (C.S.plansOf C.H false) link.toUInt8 (z false) (seen false) (answer false)).bind fun u =>
      ((C.S.at s).safe.lawOnce (C.S.plansOf C.H true) link.toUInt8 (z true) (seen true) (answer true)).map fun v c => bif c then v else u
    beside x t s z places _ small := ?_
    drops c x s z starts := ?_ }⟩
  · have f := (((B.member x).crew s (B.secret x)).at m.1).both_follows (C.plan m.1) (((B.member x).crew s (B.secret x)).wit m.1) ((k x).one.each m.1).passes m.2 ((B.W x).load s (B.secret x)) o t texts d.1 d'.1 c
    cases c <;> exact ⟨f.aside, fun _ _ _ => few_le (f.runs' (fun x => by rw [Nat.zero_add]; rfl) _ _ _) (few ..)⟩
  · obtain ⟨u, eu, hu⟩ := System.besideOnce (B.W x).model one.1 plans.1 KL.given "" "" "" link.toUInt8 (B.secret x).1 (t false).tape s ((k x).one.once.1 _).1 (only false) (z false) (small false)
    obtain ⟨v, ev, hv⟩ := System.besideOnce (S := (C.S.at s).safe) ((B.W x).safe s) one.2 plans.2 guardWord "" "" "" link.toUInt8 ((B.W x).load s (B.secret x)).2 (t true).tape s (((k x).1 s (B.secret x)).once.2 _).1 (only true) (z true) (small true)
    refine dominated_seeds (seeds := fun (o : C.S.Both C.H) c => bif c then v o.2 else u o.1) ?_ fun o kept => funext fun | false => hu o.1 (kept false) | true => hv o.2 (kept true)
    refine Eq.trans ?_ (congrArg₂ (fun a b : PMF (Offline ℕ) => a.bind fun u => b.map fun v c => bif c then v else u) eu ev).symm
    rw [law]; simp only [uniform_pair, PMF.bind_map, PMF.map_bind, PMF.map_comp]; rfl
  have all := (h.abortOffline x s (fun _ => ⟨default, z, default⟩) starts).trans_eq (congrFun u s)
  have mean {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] {put : Slot p N → A → A} (even : ((PMF.uniformOfFintype _).bind fun t => (PMF.uniformOfFintype A).map (put t)) = PMF.uniformOfFintype A)
      (f : A → ℝ≥0∞) {π : C.S.Both C.H → A} (e : (PMF.uniformOfFintype _).map π = PMF.uniformOfFintype A) : Prob.expect (PMF.uniformOfFintype _) (fun t => Prob.expect (PMF.uniformOfFintype _) fun o => f (put t (π o))) = Prob.expect (PMF.uniformOfFintype _) fun o => f (π o) := by
    rw [← Prob.expect_map _ π f, e]; conv_rhs => rw [← even, Prob.expect_bind]
    exact congrArg _ (funext fun t => by rw [Prob.expect_map, ← e, Prob.expect_map])
  erw [law] at all ⊢
  cases c
  · exact ((mean (B := Unit) (Slot.uniform (size false)) (fun d => ((C.S.model.holder _ (B.W x).model KL.given "" "" "" (B.secret x).1 d).attempts s [] (digestBytes z) false).2.dropped) (uniform_fst (.refl _))).trans_le (Prob.expect_mono _ fun _ => le_self_add)).trans all
  · exact ((mean (B := Unit) (Slot.uniform (size true)) (fun d => (((C.S.at s).safe.holder _ ((B.W x).safe s) guardWord "" "" "" ((B.W x).load s (B.secret x)).2 d).attempts s [] (digestBytes z) false).2.dropped) (uniform_fst (.prodComm ..))).trans_le
      (Prob.expect_mono _ fun _ => le_self_add.trans le_add_self)).trans all
end KL.Troupe.Band
