-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedBonds.lean: the late games at a kit's files and at a twin that the cheater brings with its message, beside the kit's digest. After KL/FinalOnceAnyRoots and KL/PickedBrought. -/
import KL.PickedBrought
import KL.PickedLate
import KL.FinalOnceAnyRoots
noncomputable section
namespace KL.Picked
open KL.Klv KL.Final KL.Bond FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 AnyFiles Counted
open Final.Once Final.Once.Bonds
open scoped ENNReal Classical
/-- A twin with its texts, the digests of kit and root, and the twin's files with tag and seal. -/
abbrev Twin : Type := BondedOnce false × (Commitment × Commitment) × Bond.Given × Tag × Bytes
/-- The root's digest was named, the twin passes its tie and its check, and the rows under the two digests aren't equal by its pairs. -/
def TwinWins (h : Hash) (told : List Commitment) (log later : QueryLog) (m : Twin) : Prop := let b := m.1.1; let c := m.2.1; let x := m.2.2; let P := b.schedules
  (c.2 ∈ told ∧ b.tieOnce.evaluate h = true) ∧ (Bond.passes b.bitCheckOnce c (x.1.1, x.1.2.1, (x.1.2.2.1, x.2), x.1.2.2.2)).evaluate h = true ∧
    ¬∃ w ∈ rowsOf P.model c.1 later, ∃ r ∈ rowsOf P.guard c.2 log, Equal b.root.pairs w r
/-- Wins, where the model's digest comes with the message. -/
def WinsLate (h : Hash) (told : List Commitment) (log later : QueryLog) (m : Message) : Prop := let s := m.1.1.files
  (m.2.1.2 ∈ told ∧ (tie m.1.1).evaluate h = true) ∧
    s.outer.Wrong (Paths.takeBoth (s.kernel.takeOnce s.onceFrame)) s.safeguardPart (fun c _ => s.extractor c later) s.safeguardExtractor (fun _ => s.ValidOutput) (fun _ => s.IsVerdict) (endRule.on h) m.2.1 log m.2.2
/-- broughtError, with the longer tie of a twin. -/
def broughtTwinError (t q n : ℕ) : ℝ≥0∞ := q / 2 ^ 128 + 19 / 2 ^ 123 + collisionErrorAt (52 + t) (n + 2 ^ 49) + 1 / 2 ^ 250 + setupError
namespace Proof
theorem each_read {α β} {f : α → Check β} {h} : ∀ {l : List α} {all : List β}, Check.at h (l.mapM f) = some all → l.map (fun x => Check.at h (f x)) = all.map some
  | [], _, e => by cases e; rfl
  | a :: l, _, e => by
    simp only [List.mapM_cons, Check.at_bind, Check.at_pure, Option.bind_eq_some_iff, Option.some.injEq] at e
    obtain ⟨_, u, _, v, rfl⟩ := e; exact congrArg₂ _ u (each_read v)
theorem passed {N O I : Type} [DecidableEq N] {M : I → AnyFiles.Member N O ℕ} {i h} {c : Commitment × Commitment} {p o} {π : ProofFiles × LinkFiles} {evidence : List Bytes} (same : π.1.safeguardCommitment = c.2)
    (checked : (Check.at h ((M i).client c.1 p o π)).isSome) (read : (((M i).unveil c π evidence).evaluate h (number ((π.1.client.drop 1).take 4))).isSome) :
    ∃ r ∈ Check.at h (checks M c (.inr (i, p, o, π, evidence))), ∃ v, some (number ((π.1.client.drop 1).take 4), v) ∈ r := by
  obtain ⟨d, d'⟩ := c; obtain rfl : π.1.safeguardCommitment = d' := same
  obtain ⟨_, checked⟩ := Option.isSome_iff_exists.1 checked; rw [AnyFiles.Member.client, Check.at_bind] at checked
  rw [AnyFiles.Member.unveil, evaluate_bind, evaluate_pure] at read
  obtain ⟨v, read⟩ := Option.isSome_iff_exists.1 read; obtain ⟨all, read, at'⟩ := Option.bind_eq_some_iff.1 read
  replace read : Check.at h ((M i).batch (d, π.1.safeguardCommitment) π.1 π.2 >>= (M i).protocol.bitCheckRest evidence) = some all := read
  simp only [Protocol.bitCheckRest, Check.at_bind, Check.at_guard, Check.at_pure, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at read
  obtain ⟨b, batch, _, reads, _, ⟨perm, -⟩, rfl⟩ := read
  have e := each_read reads
  have long : evidence.length ≤ (M i).slots := by rw [← List.length_map, e, List.length_map, ← List.length_range (n := (M i).slots), ← perm.length_eq, List.length_map]
  rw [batch, Option.bind_some] at checked
  refine ⟨_, by rw [checks, Check.at_bind, batch, Option.bind_some, Check.at_bind, checked, Option.bind_some, Check.at_liftM, evaluate_mapM, List.take_of_length_le long]; exact congrArg some e, v, List.mem_map_of_mem ?_⟩
  obtain ⟨_, _, u, -⟩ := List.lookup_eq_some_iff.1 at'; rw [u]; simp
theorem twinBrief (q : Seat false) : (member q).Brief (Guarded.taggedBy kern q).calls (47 + 2 ^ 45) (2 ^ 47) :=
  Guarded.sealedOnce_few (A := Guarded.taggedBy (kern (g := false))) (m := fun _ => ()) (wide := fun q => (kern q.1).inputs ()) (z := fun _ => none) (Knows := fun _ _ => True) (y := stamps) (Sees := fun q s H => s = false → Bridge.Tie.Sees q.1.1.own H) (i := q)
    ((Final.Proof.bonded q.1.1).1.onceTagged _).passes nofun (.inr (Final.Proof.bonded q.1.1).2.1) fun b t e => Guarded.stack_tagged (S := kern q.1) _ b ▸ (q.1.2.1.1 b (stamped_is e).1.2).tagged _
theorem twinAlone (q : Seat false) (c a b) : Few (checks member c (.inl (q, a, b))) Once.Proof.asked Any := by
  have one {A} {k} {part : Committed ℕ A} {x c file n} (u : ∀ file, Few (loneBy k part x c file) n Any) : Few (perhapsBy k part x c file) n Any := by
    cases file; exacts [Counted.done trivial, Counted.step (u _) (fun _ _ => Counted.done trivial) le_rfl]
  have : (Guarded.taggedBy kern q).calls ≤ 2 ^ 48 := (Final.Proof.bonded q.1.1).2.1
  exact Counted.step (one fun _ => ((twinBrief q).lone ..).1) (fun _ _ => Counted.step (one fun _ => ((twinBrief q).lone ..).2) (fun _ _ => Counted.done trivial) (by unfold Once.Proof.asked; omega)) (by unfold Once.Proof.asked; omega)
theorem checkedAt (b : BondedOnce false) (t : Tag × Bytes) {g} (yes : b.1.tieOnce.evaluate g = true) (h cs x y) : Check.at h ((member (b, fun _ => t)).batch cs x y) =
    Check.at h (Paths.batchOnce (b.1.kernel.relinked b.1.plan.setup.kernel.bareKinds id ()) (b.1.kernel.takeOnce (fun _ => b.1.own.indexFrame) false) (fun stamp => (b.1.kernel.onceKey false stamp, none)) cs (x, y) t) := by
  have n : b.1.own.bound.length = 192 := by
    simp only [Bonded.tieOnce, Bonded.tie, Picked.tie, Bridge.Tie.tie, evaluate_bind, evaluate_pure, Bool.and_eq_true, decide_eq_true_eq, List.range, List.range.loop, List.map_cons, List.cons.injEq] at yes
    exact yes.1.1.2.1.1
  have e : (member (b, fun _ => t)).batch = (Guarded.underOnce (fun _ : Unit => kern b) (fun _ => ()) (fun _ => (kern b).inputs ()) (fun _ _ => b.1.own.indexFrame) ((), fun _ => t)).batch := by
    have e : stamps (b, fun _ => t) = (kern b).stampBy (fun _ => b.1.own.indexFrame) fun _ => t := funext fun _ => if_pos n
    unfold member Guarded.underOnce Guarded.sealedOnce Guarded.stamped; simp only [e]; rfl
  rw [e]; refine (Guarded.underOnce_batch b.1.plan.setup.kernel.bareKinds id h () (fun _ => t) (G := b.2.1) cs x y).trans ?_
  have u : (kern b).takeOnce (fun _ => b.1.own.indexFrame) true t = pure () := if_neg b.2.2
  have v : (kern b).onceKey true t = none := if_neg b.2.2
  simp only [Paths.batchOnce, u, v, pure_bind, bind_pure_unit]; rfl
def twinSent (m : Twin) : (Commitment × Commitment) × AnyFiles.Sent (Seat false) := (m.2.1, .inr ((m.1, fun _ => m.2.2.2), m.2.2.1.1, m.2.2.1.2.1, m.2.2.1.2.2.1, m.2.2.1.2.2.2))
attribute [local irreducible] checks in
theorem twinMissed {h told log later m} (wins : TwinWins h told log later m) : let x := twinSent m
    (x.1.2 ∈ told ∧ (Picked.who x.2).1.1.tieOnce.evaluate h = true) ∧ ∃ r ∈ Check.at (endRule.on h) (checks member x.1 x.2), MissedLate member x.1 log later x.2 r := by
  obtain ⟨b, c, ⟨p, o, ⟨files, links⟩, evidence⟩, t⟩ := m; obtain ⟨first, yes, no⟩ := wins
  refine ⟨first, ?_⟩
  simp only [Bond.passes, Bonded.bitCheckOnce, BitCheck.underRule, Paths.bitCheckOnce, through_evaluate_bind, evaluate_underRule, evaluate_bind, evaluate_pure, DeterministicOracleAlgorithm.evaluate, Bool.and_eq_true, decide_eq_true_eq] at yes
  obtain ⟨⟨checked, same⟩, read⟩ := yes
  have k cs x y : Check.at (endRule.on h) ((member (b, fun _ => t)).batch cs x y) = _ := checkedAt b t first.2 _ cs x y
  obtain ⟨r, pass, v, m⟩ := passed (M := member) (i := (b, fun _ => t)) (h := endRule.on h) (c := c) (p := p) (o := o) (π := (files, links)) (evidence := evidence) same
    (by rw [AnyFiles.Member.client, Check.at_bind, k, same]; exact (congrArg Option.isSome (Check.at_bind ..)).symm.trans checked)
    (by rw [AnyFiles.Member.unveil, evaluate_bind, evaluate_pure]; refine .trans (congrArg (fun x : Option _ => (x.bind _).isSome) ?_) read
        exact (Check.at_bind ..).trans ((congrArg (Option.bind · _) ((congrArg _ (AnyFiles.Member.batch_client ..)).symm.trans (k ..))).trans (Check.at_bind ..).symm))
  refine ⟨r, pass, same, fun ⟨w, a, s, a', _, right⟩ => no ?_⟩
  let M := member (b, fun _ => t); let P := b.1.schedules
  have rows : Reads (M.model.extractor M.extract) (·.1) P.model P.model.shape ∧ Reads (M.guard.extractor M.extract') (·.1) P.guard P.pair.bare := cast (by computes) (reads P (b.1.root.meaning b.1.plan.setup.schedules false) b.1.plan.setup.kernel.bareKinds id)
  obtain ⟨x, mx, ex⟩ := rows.1 c.1 later w a; obtain ⟨y, my, ey⟩ := rows.2 c.2 log s a'
  refine ⟨x, mx, y, my, ?_⟩
  have e : Equal b.1.root.pairs x (clip b.1.schedules.pair.bare y) := by rw [← rows_clip mx, ← ex, ← clip_clip, ← ey]; exact cast (by computes) (right v m)
  exact (congrArg (Equal b.1.root.pairs x) (rows_clip my)).mp e
attribute [local irreducible] checks Paths.Outer.all in
theorem missedLate {h told log later m} (wins : WinsLate h told log later m) : let x := sent m
    (x.1.2 ∈ told ∧ (tie (Picked.who x.2).1.1.1.1).evaluate h = true) ∧ ∃ r ∈ Check.at (endRule.on h) (checks (Brought.member Brought.chair Brought.program) x.1 x.2), MissedLate (Brought.member Brought.chair Brought.program) x.1 log later x.2 r := by
  obtain ⟨x, cs, ⟨seals, a, b⟩ | ⟨p, o, π, y⟩⟩ := m <;> obtain ⟨first, yes, no⟩ := wins <;> refine ⟨first, ?_⟩ <;> dsimp only at first yes no ⊢ <;> generalize endRule.on h = g at yes no ⊢
  · let q : Brought.Seat Brought.Stool := ((someSeat x, fun b => ((seals b).tag, (seals b).sealed)), someTag, [])
    have u := (lone x seals first.2 yes.1 cs.1 a).1 yes.2.1; have v := (lone x seals first.2 yes.1 cs.2 b).2 yes.2.2
    refine ⟨[], ?_, fun k => no ⟨fun s => ?_, fun s => ?_⟩⟩
    · show Check.at g (checks _ cs (.inl (q, a, b))) = _
      rw [checks, Check.at_bind, u, Option.bind_some, Check.at_bind, v]; rfl
    · obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (k.1 s); exact Option.isSome_iff_exists.2 ⟨_, (Brought.extracted q).1 e⟩
    · obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (k.2 s); exact Option.isSome_iff_exists.2 ⟨_, (Brought.extracted q).2.1 e⟩
  obtain ⟨l, pass, no⟩ := no
  let q := Brought.who ⟨x, π⟩
  obtain ⟨c₁, c₂⟩ := cs; cases yes
  exact ⟨l, (all x π first.2 g c₁ p o y).trans pass, rfl, fun ⟨w, a, g, b, valid, right⟩ => no ⟨w, (Brought.extracted q).1 a, g, (Brought.extracted q).2.1 b, (Brought.extracted q (c := default) (log := [])).2.2 valid, fun v m => (Final.Proof.right_iff ..).1 (right v m)⟩⟩
theorem twinAdded {t q n} : q * up (1 / 2 ^ 128) + ((193 : ℕ) * up (1 / 2 ^ 128) + (4 * up (1 / 2 ^ 128) + up (perCheck + 3 / 2 ^ 140) + 3 * (1 / 2 ^ 256))) + setupError +
    collisionErrorAt (10 + 42 + t) (n + (193 + (Once.Proof.asked + 35 + 2 ^ 32 * 34)) + 1) + 1 / 2 ^ 250 ≤ broughtTwinError t q n := by
  rw [broughtTwinError, add_right_comm _ (setupError), add_right_comm _ (setupError)]
  gcongr ?_ + ?_ + ?_ + _ + _
  · simp [up, div_eq_mul_inv]
  · exact le_of_eq_of_le (by simp [up, div_eq_mul_inv]) ((up_mono (show (193 / 2 ^ 128 + (4 / 2 ^ 128 + (perCheck + 3 / 2 ^ 140) + 3 / 2 ^ 256) : ℚ≥0) ≤ 19 / 2 ^ 123 by rw [← NNRat.cast_le (K := ℚ)]; norm_num)).trans_eq (by simp [up]))
  · have : n + (193 + (Once.Proof.asked + 35 + 2 ^ 32 * 34)) + 1 ≤ n + 2 ^ 49 := by unfold Once.Proof.asked; omega
    revert this; generalize n + (193 + _) + 1 = a, n + 2 ^ 49 = b; intro _
    rw [collisionErrorAt, collisionErrorAt]; gcongr
theorem tieOnce_few {g} (b : BondedOnce g) : Few b.1.tieOnce 193 Any := Counted.step (Final.Proof.tie_few _) (fun _ _ => Counted.step (Bridge.Tie.onceTest_few (briefOf _)) (fun _ _ => Counted.done trivial) le_rfl) (by omega)
end Proof
open Picked.Proof in
theorem twinLate (t : ℕ) : LateGame (8 + t) TwinWins (broughtTwinError t) :=
  (memberLate (t := t) (roster (g := false)) Final.Proof.rare (queries := Once.Proof.asked) (fields := 42) (tests := 193) Bridge.Tie.spelled_few brief twinAlone
    (fun _ => ⟨fun _ => ⟨1, [], le_rfl, le_rfl, rfl⟩, fun _ => ⟨1, [], le_rfl, le_rfl, rfl⟩⟩)
    (Final.Keyed.Proof.tiedGives (S := Guarded.taggedBy kern) (m := fun _ => ()) (wide := fun q => (kern q.1).inputs ()) fun q => (Final.Proof.bonded q.1.1).1.onceTagged _)
    (·.1.1.tieOnce) (fun q => tieOnce_few q.1) fun q _ _ x y k => have o := opens x y; ⟨(Final.Proof.knows _ o.1.1 o.1.2).1 k, fun _ _ => o.2⟩).via twinSent (fun _ _ _ _ _ => twinMissed) fun _ _ => twinAdded
open Picked.Proof Final.Once.Brought in
theorem broughtLate (t : ℕ) : LateGame (8 + t) WinsLate fun q n => broughtError t q (n + 1) :=
  (memberLate (t := t) (Final.Once.Brought.roster (P := program) placed rfl) Final.Proof.rare (queries := Once.Proof.asked) (fields := 43) (tests := 138) narrowed (Final.Once.Brought.brief (P := program) placed rfl) alone
    (fun _ => ⟨fun _ => ⟨1, [], le_rfl, le_rfl, rfl⟩, fun _ => ⟨1, [], le_rfl, le_rfl, rfl⟩⟩)
    (Final.Keyed.Proof.tiedGives (S := system Brought.chair) (m := fun q => (Keyed.Brought.mode Brought.chair q.1.1, q.2.1)) (wide := fun q => Final.Proof.wide (Brought.chair q.1.1))
      fun q => Keyed.Brought.tagV ((Keyed.Brought.formed (placed · |>.toSeated) q.1.1).onceTagged _) _ ((Keyed.Brought.vouched (placed · |>.toSeated) q.1.1).onceTagged _))
    (tie ·.1.1.1.1) (fun _ => tie_few _) opensAt).via sent (fun _ _ _ _ _ => missedLate) fun q n => (congrArg (fun m => _ + collisionErrorAt _ m + _) (Nat.add_right_comm ..)).trans_le (added (t := t) (q := q) (n := n + 1))
/-- However the kit's digest is read later, the twin or the kit's files win. -/
def RootWins (h : Hash) (told : List Commitment) (log : QueryLog) (m : Twin × Message) : Prop := ∀ later, TwinWins h told log later m.1 ∨ WinsLate h told log later m.2
/-- **No file, twin or root is fixed ahead**, and the kit's digest comes with the message. -/
theorem rootGame (t : ℕ) : Game (8 + t) RootWins fun q n => broughtTwinError t q n + broughtError t q (n + 1) :=
  (twinLate t).either (broughtLate t) (fun m => let x := m.2.2; m.1.1.tieOnce.bind fun a => (Bond.passes m.1.1.bitCheckOnce m.2.1 (x.1.1, x.1.2.1, (x.1.2.2.1, x.2), x.1.2.2.2)).bind fun b => .done (a && b))
    (fun told log later m => let P := m.1.1.schedules; m.2.1.2 ∈ told ∧ ¬∃ w ∈ rowsOf P.model m.2.1.1 later, ∃ r ∈ rowsOf P.guard m.2.1.2 log, Equal m.1.1.root.pairs w r)
    (fun _ _ _ _ _ => by simp only [TwinWins, through_evaluate_bind, DeterministicOracleAlgorithm.evaluate, Bool.and_eq_true]; tauto) (·.1) (·.2) fun _ _ _ later _ k => k later
end KL.Picked
