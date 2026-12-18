-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalOnceJudgeAny
import KL.PickedLate
import Proofs.Core.Told
import Proofs.Iop.Binding

/-! The games after any first stage, for judges. -/

noncomputable section
namespace KL.Picked
open FlashProve FlashProve.Compiler VerifiableInference MeasureTheory
open CommitAndProve (OracleAlgorithm prob)
open Keyed.Proof.Sound
open scoped ENNReal Classical
/-- Two games with a message each give one game. -/
theorem Game.either {most X Y Z Wrong Wrong' ε ε'} (g : Game most (X := X) Wrong ε) (g' : Game most (X := Y) Wrong' ε') {R : X → Type} (test : ∀ x, DeterministicOracleAlgorithm (R x)) (Claim : List Commitment → QueryLog → ∀ x, R x → Prop)
    (form : ∀ h told log x, Wrong h told log x ↔ Claim told log x ((test x).evaluate h)) {Bad : Hash → List Commitment → QueryLog → Z → Prop} (one : Z → Option X) (two : Z → Option Y)
    (sub : ∀ h told log z, Bad h told log z → (∃ x ∈ one z, Wrong h told log x) ∨ ∃ y ∈ two z, Wrong' h told log y) : Game most Bad fun q n => ε q n + ε' q n := fun l n b C St A first prover x y name sent few => by
  let E (hash : Hash) : Set (((C × St) × QueryLog) × A) := {z | ∃ x ∈ (sent z.1 z.2).bind one, Wrong hash (name z.1.1) z.1.2 x}
  let run : OracleAlgorithm 256 Prop := first.withTrace.bind fun c => (prover c.1).bind fun a => ((sent c a).bind one).elim (.pure False) fun x => (test x).asExperimentStep.toCommitAndProve.bind fun yes => .pure (Claim (name c.1) c.2 x yes)
  have same hash : prob (stages hash first prover) (E hash) = prob (run.run hash) {p | p} := by
    simp only [run, stages, CommitAndProve.run_bind, CommitAndProve.prob_bind, CommitAndProve.prob_pure, E, Set.mem_setOf_eq, form]
    refine congrArg _ (funext fun c => congrArg _ (funext fun a => ?_))
    cases (sent c a).bind one <;> simp [OracleAlgorithm.run, CommitAndProve.run_bind, RandomizedOracleAlgorithm.run_toCommitAndProve, through_run_step, CommitAndProve.prob_pure]
  have m : Measurable fun hash => prob (stages hash first prover) (E hash) := funext same ▸ CommitAndProve.measurable_prob_run run _
  refine le_trans (lintegral_mono fun hash => ?_) ((lintegral_add_left m _).trans_le (add_le_add (g l n b C St A first prover x y name (fun c a => (sent c a).bind one) few) (g' l n b C St A first prover x y name (fun c a => (sent c a).bind two) few)))
  refine le_trans (CommitAndProve.prob_mono _ ?_) (measure_union_le (μ := PMF.toOuterMeasure _) ..)
  rintro z ⟨u, e, k⟩; exact (sub _ _ _ _ k).imp (fun ⟨v, a, b⟩ => ⟨v, Option.mem_bind_iff.2 ⟨u, e, a⟩, b⟩) fun ⟨v, a, b⟩ => ⟨v, Option.mem_bind_iff.2 ⟨u, e, a⟩, b⟩
/-- The message may follow the queries up to the naming. -/
theorem Game.byLog {most X Wrong ε} (g : Game most (X := X) Wrong ε) : Game most (fun h told log (f : QueryLog → Option X) => ∃ x ∈ f log, Wrong h told log x) ε := fun l n b C St A first prover x y name sent few => by
  refine le_trans (lintegral_mono fun _ => CommitAndProve.prob_mono _ ?_) (g l n b C St A first prover x y name (fun c a => (sent c a).bind (· c.2)) few)
  rintro z ⟨f, m, u, k, w⟩; exact ⟨u, Option.mem_bind_iff.2 ⟨f, m, k⟩, w⟩
end KL.Picked

namespace Proofs.Pair.JudgeGames
open KL KL.Picked KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 AnyFiles Counted Proofs.Core
open Final.Once Final.Once.Brought KL.Picked.Proof Proofs.Picked
open Proofs.Iop (later)
open scoped ENNReal Classical
abbrev Who := Seat (Stool ⊕ BringsJudge)
/-- A judge's files, two digests, and one-time files alone or all files of a request. -/
abbrev Message : Type := Σ x : BringsJudge, (Commitment × Commitment) × (((Bool → Paths.Indexed Tag) × Option Bytes × Option Bytes) ⊕ List Token × List Token × x.1.outer.Proof × List Bytes)
def Wins (h : Hash) (told : List Commitment) (log : QueryLog) (m : Message) : Prop := let x := m.1.1
  ((m.2.1.1 ∈ told ∧ m.2.1.2 ∈ told) ∧ x.onceTie.evaluate h = true) ∧
    x.outer.Wrong (Paths.takeBoth (x.kernel.takeOnce x.onceFrame)) x.safeguardPart x.weights x.safeguard (fun _ _ _ _ => True) (fun _ w s p o v => x.judge.IsReading w s p o ((), v)) (endRule.on h) m.2.1 log m.2.2
theorem briefly (q : Who) : (member either programs' q).Brief (system either q).calls (47 + 2 ^ 45) (2 ^ 47) := by
  rw [programs_eq]
  have ok' := (either_placed · |>.toSeated)
  have G : (system either q).Formed := Keyed.Brought.tagF ((Keyed.Brought.formed ok' q.1.1).onceTagged _) _
  have V : (system either q).Vouched (1 / 2 ^ 128) perCheck := Keyed.Brought.tagV ((Keyed.Brought.formed ok' q.1.1).onceTagged _) _ ((Keyed.Brought.vouched ok' q.1.1).onceTagged _)
  exact Guarded.sealedOnce_few (A := system either) (m := fun q => (Keyed.Brought.mode either q.1.1, q.2.1)) (wide := fun q => Final.Proof.wide (either q.1.1)) (z := fun q => Keyed.Brought.stamp either (q.1.1, q.2)) (Knows := fun q => Keyed.Brought.Knows either (q.1.1, q.2))
    (y := stamps either fun i => ⟨Keyed.Brought.kern either i, Keyed.Brought.mode either i⟩) (Sees := Brought.Sees either) (i := q) V.passes (fun _ _ => G) (.inr (either_placed _).vouched.2) fun b t e => stack_eq q b ▸ ((formedOnce either_placed _).1 b (stamped_is e).1.2).tagged _
theorem alone (q : Who) (c a b) : Few (checks (member either programs') c (.inl (q, a, b))) Once.Proof.asked Any := by
  have one {A} {k} {part : Committed ℕ A} {x c file n} (u : ∀ file, Few (loneBy k part x c file) n Any) : Few (perhapsBy k part x c file) n Any := by
    cases file; exacts [Counted.done trivial, Counted.step (u _) (fun _ _ => Counted.done trivial) le_rfl]
  have : (system either q).calls ≤ 2 ^ 48 := (either_placed _).vouched.2
  exact Counted.step (one fun _ => ((briefly q).lone ..).1) (fun _ _ => Counted.step (one fun _ => ((briefly q).lone ..).2) (fun _ _ => Counted.done trivial) (by unfold Once.Proof.asked; omega)) (by unfold Once.Proof.asked; omega)
theorem sides (x : BringsJudge) (t y) (n : x.1.schedules.describe.length = 128 ∧ ∀ b, (Bridge.Tie.halfAt x.1.schedules b).bound.length = 192) : let M := member either programs' ((.inr x, t), y)
    let N := Guarded.underAll (fun _ : Unit => (x.1.kernel : Guarded p128)) (fun _ => ()) (fun _ => Final.Proof.wide (either (.inr x))) x.1.batch.length (fun _ => x.1.indexFrame) (fun _ => x.1.onceFrame) (((), t), y)
    (∀ c f, perhapsBy (M.onceKey false) M.model M.pieces c f = perhapsBy (N.onceKey false) N.model N.pieces c f) ∧ ∀ c f, perhapsBy (M.onceKey true) M.guard M.pieces c f = perhapsBy (N.onceKey true) N.guard N.pieces c f := by
  have e : stamps either programs' ((.inr x, t), y) = (x.1.kernel : Guarded p128).stampBy x.1.onceFrame t := funext fun b => (if_pos ⟨n.2 b, n.1⟩).trans (by cases b <;> rfl)
  unfold member Guarded.underAll Guarded.sealedOnce Guarded.stamped; simp only [e]; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem lone (x : BringsJudge) (seals : Bool → Paths.Indexed Tag) {h g} (tied : x.1.onceTie.evaluate g = true) (taken : Check.at h (Paths.takeBoth (x.1.kernel.takeOnce x.1.onceFrame) seals) = some ()) (c f) :
    let M := member either programs' ((.inr x, fun b => ((seals b).tag, (seals b).sealed)), someTag, []); let A := x.1.kernel.taggedModes x.1.batch.length x.1.kernel.bareKinds id
    (Check.at h (@Paths.Once.perhaps _ _ A.names (x.1.outer.keys seals).1 A.model A.randomString c f) = some () → Check.at h (perhapsBy (M.onceKey false) M.model M.pieces c f) = some ()) ∧
    (Check.at h (@Paths.Once.perhaps _ _ A.names (x.1.outer.keys seals).2 x.1.safeguardPart A.randomString c f) = some () → Check.at h (perhapsBy (M.onceKey true) M.guard M.pieces c f) = some ()) := by
  have k := sides x (fun b => ((seals b).tag, (seals b).sealed)) (someTag, []) (lengths tied)
  obtain ⟨t, t'⟩ := (Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans taken)).choose_spec
  have u := loneAt x.2.2.1 () (Final.Proof.wide (either (.inr x))) x.1.batch.length x.1.indexFrame x.1.onceFrame h (fun b => ((seals b).tag, (seals b).sealed)) ⟨t, t'⟩ c f
  exact ⟨fun a => (congrArg (Check.at h) (k.1 c f)).trans (u.1 a), fun a => (congrArg (Check.at h) (k.2 c f)).trans (u.2 a)⟩
def who (x : BringsJudge) (π : x.1.outer.Proof) : Who := seat programs' (.inr x) π.1.2 π.2.1
theorem batch (x : BringsJudge) (π : x.1.outer.Proof) {g} (tied : x.1.onceTie.evaluate g = true) (h cs) : Check.at h ((member either programs' (who x π)).batch cs π.2.2.1 π.2.2.2) = Check.at h (x.1.outer.batch cs π) := by
  let q := who x π
  have n : (either q.1.1).1.batch.length = 128 ∧ ∀ b, (side either q.1.1 b).bound.length = 192 := lengths tied
  refine (congrArg (fun B : _ → _ → _ → _ => Check.at h (B cs π.2.2.1 π.2.2.2)) (Brought.under (P := programs') q n).1).trans ?_
  exact Guarded.underAll_batch (m := fun _ => Keyed.Brought.mode either q.1.1) (wide := fun _ => Final.Proof.wide (either q.1.1)) (front := (either q.1.1).1.batch.length) x.1.kernel.bareKinds id
    (fun _ : Unit => Keyed.Brought.formed (either_placed · |>.toSeated) q.1.1) (kin either_placed q.1.1) h () π.1.2 π.2.1 cs π.2.2.1 π.2.2.2
def sent (m : Message) : (Commitment × Commitment) × AnyFiles.Sent Who :=
  (m.2.1, m.2.2.map (fun y => (((.inr m.1, fun b => ((y.1 b).tag, (y.1 b).sealed)), someTag, []), y.2)) fun y => (who m.1 y.2.2.1, y.1, y.2.1, y.2.2.1.2.2, y.2.2.2))
theorem all (x : BringsJudge) (π : x.1.outer.Proof) {g} (tied : x.1.onceTie.evaluate g = true) (h c p o y) :
    Check.at h (checks (member either programs') (c, π.2.2.1.safeguardCommitment) (.inr (who x π, p, o, π.2.2, y))) = Check.at h (x.1.outer.all (c, π.2.2.1.safeguardCommitment) p o π y) := by
  rw [checks, Paths.Outer.all, Check.at_bind, Check.at_bind, batch x π tied]; rfl
theorem found {x : PickedJudge} {c log} : (∀ {w}, Told Keyed.Brought.more x.onceTie x.frame c log → w ∈ Iop.Family.extractor (T := x.types) x.kernel.strings x.kernel.spun c log → w ∈ x.weights c log) ∧
    ∀ {s}, Told Keyed.Brought.more x.onceTie x.safeguardFrame c log → s ∈ Iop.Family.safeguardExtractor (T := x.types) x.kernel.strings x.kernel.spun c log → s ∈ x.safeguard c log :=
  ⟨fun t a => (if_pos (Bridge.Tie.onceUnder (g := false) (Keyed.Brought.told t))).trans a, fun t a => (if_pos (Bridge.Tie.onceUnder (g := true) (Keyed.Brought.told t))).trans a⟩
set_option maxHeartbeats 800000 in
attribute [local irreducible] checks Paths.Outer.all in
theorem missed {h told log m} (wins : Wins h told log m) : let x := sent m
    ((x.1.1 ∈ told ∧ x.1.2 ∈ told) ∧ (gate (KL.Picked.who x.2).1.1).evaluate h = true) ∧ ∃ r ∈ Check.at (endRule.on h) (checks (member either programs') x.1 x.2), MissedTold (member either programs') Keyed.Brought.more (gate ·.1.1) x.1 log x.2 r := by
  obtain ⟨x, cs, ⟨seals, a, b⟩ | ⟨p, o, π, y⟩⟩ := m <;> obtain ⟨first, yes, no⟩ := wins <;> refine ⟨first, ?_⟩ <;> dsimp only at first yes no ⊢ <;> generalize endRule.on h = g at yes no ⊢
  · let q : Who := ((.inr x, fun b => ((seals b).tag, (seals b).sealed)), someTag, [])
    have u := (lone x seals first.2 yes.1 cs.1 a).1 yes.2.1; have v := (lone x seals first.2 yes.1 cs.2 b).2 yes.2.2
    refine ⟨[], ?_, fun k => no ⟨fun s => ?_, fun s => ?_⟩⟩
    · show Check.at g (checks _ cs (.inl (q, a, b))) = _
      rw [checks, Check.at_bind, u, Option.bind_some, Check.at_bind, v]; rfl
    · obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (k.1 s).2; exact Option.isSome_iff_exists.2 ⟨_, (found (x := x.1)).1 (k.1 s).1 ((extractedAt x q.1.2 q.2).1 e)⟩
    · obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (k.2 s).2; exact Option.isSome_iff_exists.2 ⟨_, (found (x := x.1)).2 (k.2 s).1 ((extractedAt x q.1.2 q.2).2 e)⟩
  obtain ⟨l, pass, no⟩ := no
  obtain ⟨c₁, c₂⟩ := cs; cases yes
  exact ⟨l, (all x π first.2 g c₁ p o y).trans pass, rfl, fun ⟨t, w, a, s, b, _, right⟩ => no ⟨w, (found (x := x.1)).1 t.1 ((extractedR x π.1.2 π.2.1).1 a), s,
    (found (x := x.1)).2 t.2 ((extractedR x π.1.2 π.2.1).2 b), trivial, fun v m => Judge.Proof.right x.1.judge w s p o ((), v) (right v m)⟩⟩
theorem broughtTold : Game 8 Wins (broughtError 0) :=
  (memberTold (t := 0) (Brought.roster either_placed programs_eq) Final.Proof.rare (queries := Once.Proof.asked) (fields := 43) (tests := 138) narrowed (Brought.brief either_placed programs_eq) alone
    (fun q => by rw [programs_eq]; exact ⟨fun _ => ⟨1, [], le_rfl, le_rfl, rfl⟩, fun _ => ⟨1, [], le_rfl, le_rfl, rfl⟩⟩)
    (by rw [programs_eq]; exact (Final.Keyed.Proof.tiedGives (S := system either) (m := fun q => (Keyed.Brought.mode either q.1.1, q.2.1)) (wide := fun q => Final.Proof.wide (either q.1.1))
      fun q => Keyed.Brought.tagV ((Keyed.Brought.formed (either_placed · |>.toSeated) q.1.1).onceTagged _) _ ((Keyed.Brought.vouched (either_placed · |>.toSeated) q.1.1).onceTagged _)))
    (gate ·.1.1) (gate_few ·.1.1) gate_opens).via sent (fun _ _ _ _ => missed) fun _ _ => added

def weightsPart (x : PickedJudge) : Committed ℕ x.judge.Weights := ((later x.kernel.model.scheme).dress x.kernel.model.schemeLayout).salted
def safeguardPart (x : PickedJudge) : Committed ℕ x.judge.Safeguard := ((later x.kernel.indexScheme).dress x.kernel.guardLayout).salted
theorem fine (p : PickedJudge) : p.kernel.passes ∧ p.kernel.calls ≤ 2 ^ 48 := Final.Proof.roster.2 (.inr p)
theorem tie_short (p : PickedJudge) : Few p.onceTie 138 Any := have k := p.judge.listed.2.1
  Bridge.Tie.onceTie_few ((Final.Proof.chair (.inr p)).1.taken.2.1 2 (by decide)) (Bridge.tied_few k :) fun g => by have := Bridge.Tie.brief_of (Bridge.tied_once k g); cases g <;> exact this
def modelOpening (p : PickedJudge) : KL.Picked.Opening :=
  ⟨_, weightsPart p, p.kernel.index.pieces, _, ⟨Final.Proof.opened (later_decodes (p.kernel.model.decodes (Guarded.sides (fine p).1).1)) trivial, rfl⟩,
    fun _ _ => few_le (few_commit _ (small_salted (p.kernel.model.sizes (Guarded.sides (fine p).1).1).1) rfl (Nat.zero_le _) ..) ((Proofs.Iop.commit_calls p.kernel).1.trans (fine p).2)⟩
def safeguardOpening (p : PickedJudge) : KL.Picked.Opening :=
  ⟨_, safeguardPart p, p.kernel.index.pieces, _, ⟨Final.Proof.opened (later_decodes (Guarded.index_decodes (fine p).1)) trivial, rfl⟩,
    fun _ _ => few_le (few_commit _ (small_salted (p.kernel.safe.sizes (Guarded.sides (fine p).1).2).1) rfl (Nat.zero_le _) ..) ((Proofs.Iop.commit_calls p.kernel).2.trans (fine p).2)⟩
theorem opensModel : Game 8 (fun h told log (y : Σ x : PickedJudge, x.judge.Weights × (weightsPart x).Randomness) =>
    let c := (((weightsPart y.1).commit y.1.kernel.index.pieces y.2.1 y.2.2).underRule endRule).evaluate h
    y.1.onceTie.evaluate h = true ∧ c ∈ told ∧ y.1.weights c log ≠ some y.2.1) (broughtError 0) :=
  (openTold Bridge.Tie.spelled_few modelOpening (·.onceTie) tie_short).via (fun y => ⟨y.1, y.2⟩)
    (fun _ _ _ _ k => ⟨k.1, k.2.1, fun t => k.2.2 ((if_pos (Bridge.Tie.onceUnder (g := false) t.1)).trans t.2)⟩) fun _ _ => le_rfl
theorem opensSafeguard : Game 8 (fun h told log (y : Σ x : PickedJudge, x.judge.Safeguard × (safeguardPart x).Randomness) =>
    let c := (((safeguardPart y.1).commit y.1.kernel.index.pieces y.2.1 y.2.2).underRule endRule).evaluate h
    y.1.onceTie.evaluate h = true ∧ c ∈ told ∧ y.1.safeguard c log ≠ some y.2.1) (broughtError 0) :=
  (openTold Bridge.Tie.spelled_few safeguardOpening (·.onceTie) tie_short).via (fun y => ⟨y.1, y.2⟩)
    (fun _ _ _ _ k => ⟨k.1, k.2.1, fun t => k.2.2 ((if_pos (Bridge.Tie.onceUnder (g := true) t.1)).trans t.2)⟩) fun _ _ => le_rfl

section
variable {Mode W S : Type} {modes : Modes (Mode × Tag) W S ℕ} (Y : Paths.Outer modes) (takes : (Bool → Paths.Indexed Tag) → Check Unit) (part : Committed modes.Name S) (c : Commitment × Commitment)
def look : ((Bool → Paths.Indexed Tag) × Option Bytes × Option Bytes) ⊕ List Token × List Token × Y.Proof × List Bytes → Check (List (Option (ℕ × ℕ)))
  | .inl (seals, a, b) => takes seals >>= fun _ => Paths.Once.perhaps (Y.keys seals).1 modes.model modes.randomString c.1 a >>= fun _ => Paths.Once.perhaps (Y.keys seals).2 part modes.randomString c.2 b >>= fun _ => pure []
  | .inr (p, o, π, y) => Y.all c p o π y
variable (e : Commitment → QueryLog → Option W) (e' : Commitment → QueryLog → Option S) (Valid : Mode → W → List Token → List Token → Prop) (IsVerdict : Mode → W → S → List Token → List Token → ℕ → Prop) (log : QueryLog)
def seen : ((Bool → Paths.Indexed Tag) × Option Bytes × Option Bytes) ⊕ List Token × List Token × Y.Proof × List Bytes → Option (List (Option (ℕ × ℕ))) → Prop
  | .inl (_, a, b), r => r.isSome ∧ ¬((a.isSome → (e c.1 log).isSome) ∧ (b.isSome → (e' c.2 log).isSome))
  | .inr (p, o, π, _), r => π.2.2.1.safeguardCommitment = c.2 ∧ ∃ found ∈ r, ¬∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log,
      Valid π.1.1 w p o ∧ ∀ v, some (number ((π.2.2.1.client.drop 1).take 4), v) ∈ found → IsVerdict π.1.1 w g p o v
theorem wrong_iff (h m) : Y.Wrong takes part e e' Valid IsVerdict h c log m ↔ seen Y c e e' Valid IsVerdict log m (Check.at h (look Y takes part c m)) := by
  obtain ⟨seals, a, b⟩ | ⟨p, o, π, y⟩ := m; swap; · rfl
  refine and_congr_left' ?_; simp only [look, Check.at_bind]
  generalize Check.at h (takes seals) = x, Check.at h (Paths.Once.perhaps _ modes.model _ _ a) = y, Check.at h (Paths.Once.perhaps _ part _ _ b) = z
  cases x <;> cases y <;> cases z <;> simp <;> rfl
end
def looks (m : Message) : DeterministicOracleAlgorithm (Bool × Option (List (Option (ℕ × ℕ)))) := let x := m.1.1
  x.onceTie >>= fun t => (look x.outer (Paths.takeBoth (x.kernel.takeOnce x.onceFrame)) x.safeguardPart m.2.1 m.2.2).run.underRule endRule >>= fun r => pure (t, r)
def Seen (told : List Commitment) (log : QueryLog) (m : Message) (r : Bool × Option (List (Option (ℕ × ℕ)))) : Prop := let x := m.1.1
  ((m.2.1.1 ∈ told ∧ m.2.1.2 ∈ told) ∧ r.1 = true) ∧ seen x.outer m.2.1 x.weights x.safeguard (fun _ _ _ _ => True) (fun _ w s p o v => x.judge.IsReading w s p o ((), v)) log m.2.2 r.2
theorem wins_form (h told log m) : Wins h told log m ↔ Seen told log m ((looks m).evaluate h) := by
  rw [looks, evaluate_bind, evaluate_bind, evaluate_pure, evaluate_underRule]; exact and_congr_right' (wrong_iff ..)
/-- **A served model and a judge**: a message to each, and one of them wins. -/
theorem both : Game 8 (fun h told log (z : Option Message × Option KL.Picked.Message) => (∃ x ∈ z.1, Wins h told log x) ∨ ∃ y ∈ z.2, WinsTold h told log y) fun q n => 2 * broughtError 0 q n :=
  (broughtTold.either Core.broughtTold looks Seen wins_form (·.1) (·.2) fun _ _ _ _ => id).via id (fun _ _ _ _ => id) fun _ _ => (two_mul _).ge

abbrev Opened (part : KL.Picked.Opening) : Type := part.Secret × part.part.Randomness
def anyOpening : Picked ⊕ PickedJudge ⊕ PickedJudge → KL.Picked.Opening := Sum.elim Core.safeguardOpening (Sum.elim modelOpening safeguardOpening)
def anyGate : Picked ⊕ PickedJudge ⊕ PickedJudge → DeterministicOracleAlgorithm Bool := Sum.elim tie (Sum.elim (·.onceTie) (·.onceTie))
/-- **Three openings**: of the served safeguard, and of the judge's weights and safeguard. All give their digests, and one isn't what is extracted. -/
theorem opensThree : Game 8 (fun h told log (z : (Commitment × Σ x : Picked, x.files.Safeguard × (Picked.safeguardPart x).Randomness) × (Commitment × Σ x : PickedJudge, x.judge.Weights × (weightsPart x).Randomness) ×
      (Commitment × Σ x : PickedJudge, x.judge.Safeguard × (safeguardPart x).Randomness)) => let a := z.1.2; let b := z.2.1.2; let c := z.2.2.2
    ((tie a.1).evaluate h = true ∧ b.1.onceTie.evaluate h = true ∧ c.1.onceTie.evaluate h = true) ∧ (z.1.1 ∈ told ∧ z.2.1.1 ∈ told ∧ z.2.2.1 ∈ told) ∧
    ((((Picked.safeguardPart a.1).commit a.1.files.kernel.index.pieces a.2.1 a.2.2).underRule endRule).evaluate h = z.1.1 ∧
      (((weightsPart b.1).commit b.1.kernel.index.pieces b.2.1 b.2.2).underRule endRule).evaluate h = z.2.1.1 ∧ (((safeguardPart c.1).commit c.1.kernel.index.pieces c.2.1 c.2.2).underRule endRule).evaluate h = z.2.2.1) ∧
    (a.1.safeguard z.1.1 log ≠ some a.2.1 ∨ b.1.weights z.2.1.1 log ≠ some b.2.1 ∨ c.1.safeguard z.2.2.1 log ≠ some c.2.1)) (broughtError 0) := by
  refine (openTold Bridge.Tie.spelled_few anyOpening anyGate fun | .inl x => tie_few x | .inr (.inl x) | .inr (.inr x) => tie_short x).byLog.via (fun z log =>
    if z.1.2.1.safeguard z.1.1 log ≠ some z.1.2.2.1 then some ⟨.inl z.1.2.1, z.1.2.2⟩ else if z.2.1.2.1.weights z.2.1.1 log ≠ some z.2.1.2.2.1 then some ⟨.inr (.inl z.2.1.2.1), z.2.1.2.2⟩ else some ⟨.inr (.inr z.2.2.2.1), z.2.2.2.2⟩) ?_ fun _ _ => le_rfl
  rintro h told log ⟨⟨C, a⟩, ⟨D, b⟩, D', c⟩ ⟨t, m, e, no⟩
  dsimp only at t m e no
  by_cases u : a.1.safeguard C log ≠ some a.2.1
  · refine ⟨_, if_pos u, ?_⟩; obtain rfl := e.1; exact ⟨t.1, m.1, fun k => u ((if_pos (Bridge.Tie.onceUnder (g := true) k.1)).trans k.2)⟩
  by_cases v : b.1.weights D log ≠ some b.2.1
  · refine ⟨_, (if_neg u).trans (if_pos v), ?_⟩; obtain rfl := e.2.1; exact ⟨t.2.1, m.2.1, fun k => v ((if_pos (Bridge.Tie.onceUnder (g := false) k.1)).trans k.2)⟩
  refine ⟨_, (if_neg u).trans (if_neg v), ?_⟩; obtain rfl := e.2.2; exact ⟨t.2.2, m.2.2, fun k => (no.resolve_left u).resolve_left v ((if_pos (Bridge.Tie.onceUnder (g := true) k.1)).trans k.2)⟩
end Proofs.Pair.JudgeGames
