-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedBrought.lean: the game of KL/PickedGame at files that the cheater brings with its message, under all keys. After KL/FinalOnceAny and KL/OnceTight. -/
import KL.PickedGame
import KL.FinalOnceAnyMet
import KL.OnceTight
noncomputable section
namespace KL.Picked
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 AnyFiles Counted
open Final.Once Final.Once.Brought
open scoped ENNReal Classical
/-- Files, two digests, and one-time files alone or all files of a request. -/
abbrev Message : Type := Σ x : Brings, (Commitment × Commitment) × (((Bool → Paths.Indexed Tag) × Option Bytes × Option Bytes) ⊕ List Token × List Token × x.1.files.KeyedProof × List Bytes)
/-- Both digests were named, the files pass their tie, and the message wins against the verifier of these files. -/
def Wins (h : Hash) (told : List Commitment) (log : QueryLog) (m : Message) : Prop := let s := m.1.1.files
  ((m.2.1.1 ∈ told ∧ m.2.1.2 ∈ told) ∧ (tie m.1.1).evaluate h = true) ∧
    s.outer.Wrong (Paths.takeBoth (s.kernel.takeOnce s.onceFrame)) s.safeguardPart s.extractor s.safeguardExtractor (fun _ => s.ValidOutput) (fun _ => s.IsVerdict) (endRule.on h) m.2.1 log m.2.2
/-- After q queries that pay for a round, among n in all, with up to 8 + t digests. -/
def broughtError (t q n : ℕ) : ℝ≥0∞ := q / 2 ^ 128 + 1 / 2 ^ 119 + collisionErrorAt (53 + t) (n + 2 ^ 49) + 1 / 2 ^ 250 + setupError
namespace Proof
theorem briefly (q : Seat Stool) : (member chair program q).Brief (system chair q).calls (47 + 2 ^ 45) (2 ^ 47) := by
  have ok' := (placed · |>.toSeated)
  have G : (system chair q).Formed := Keyed.Brought.tagF ((Keyed.Brought.formed ok' q.1.1).onceTagged _) _
  have V : (system chair q).Vouched (1 / 2 ^ 128) perCheck := Keyed.Brought.tagV ((Keyed.Brought.formed ok' q.1.1).onceTagged _) _ ((Keyed.Brought.vouched ok' q.1.1).onceTagged _)
  exact Guarded.sealedOnce_few (A := system chair) (m := fun q => (Keyed.Brought.mode chair q.1.1, q.2.1)) (wide := fun q => Final.Proof.wide (chair q.1.1)) (z := fun q => Keyed.Brought.stamp chair (q.1.1, q.2)) (Knows := fun q => Keyed.Brought.Knows chair (q.1.1, q.2))
    (y := stamps chair fun i => ⟨Keyed.Brought.kern chair i, Keyed.Brought.mode chair i⟩) (Sees := Brought.Sees chair) (i := q) V.passes (fun _ _ => G) (.inr (placed _).vouched.2) fun b t e => stack_eq q b ▸ ((formedOnce placed _).1 b (stamped_is e).1.2).tagged _
theorem sides (q : Seat Stool) (n : (chair q.1.1).1.batch.length = 128 ∧ ∀ b, (side chair q.1.1 b).bound.length = 192) : let M := member chair program q
    let N := Guarded.underAll (fun _ : Unit => (q.1.1.1.1.files.kernel : Guarded p128)) (fun _ => q.1.1.2) (fun _ => Final.Proof.wide (chair q.1.1)) q.1.1.1.1.files.schedules.describe.length (fun _ => q.1.1.1.1.files.indexFrame) (fun _ => q.1.1.1.1.files.onceFrame) (((), q.1.2), q.2)
    (∀ c f, perhapsBy (M.onceKey false) M.model M.pieces c f = perhapsBy (N.onceKey false) N.model N.pieces c f) ∧ ∀ c f, perhapsBy (M.onceKey true) M.guard M.pieces c f = perhapsBy (N.onceKey true) N.guard N.pieces c f := by
  have e : stamps chair program q = (program q.1.1).1.stampBy (frames chair q.1.1) q.1.2 := funext fun b => if_pos ⟨n.2 b, n.1⟩
  unfold member Guarded.underAll Guarded.sealedOnce Guarded.stamped; simp only [e]; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem added {t q n} : q * up (1 / 2 ^ 128) + ((138 : ℕ) * up (1 / 2 ^ 128) + (4 * up (1 / 2 ^ 128) + up (perCheck + 3 / 2 ^ 140) + 3 * (1 / 2 ^ 256))) + setupError +
    collisionErrorAt (10 + 43 + t) (n + (138 + (Once.Proof.asked + 35 + 2 ^ 32 * 34))) + 1 / 2 ^ 250 ≤ broughtError t q n := by
  rw [broughtError, add_right_comm _ setupError, add_right_comm _ setupError]
  gcongr ?_ + ?_ + ?_ + _ + _
  · simp [up, div_eq_mul_inv]
  · exact le_of_eq_of_le (by simp [up, div_eq_mul_inv]) ((up_mono (show (138 / 2 ^ 128 + (4 / 2 ^ 128 + (perCheck + 3 / 2 ^ 140) + 3 / 2 ^ 256) : ℚ≥0) ≤ 1 / 2 ^ 119 by rw [← NNRat.cast_le (K := ℚ)]; norm_num)).trans_eq (by simp [up]))
  · have : n + (138 + (Once.Proof.asked + 35 + 2 ^ 32 * 34)) ≤ n + 2 ^ 49 := by unfold Once.Proof.asked; omega
    revert this; generalize n + (138 + _) = a, n + 2 ^ 49 = b; intro _
    rw [collisionErrorAt, collisionErrorAt]; gcongr
abbrev someSeat (x : Brings) : Stool := ⟨x, (Final.Proof.facts x.1.setup).2.1.some.sealed x.1.seal⟩
theorem loneAt {S : Guarded p128} (G : S.FormedOnce) (m wide front frame frames h) (t : Guarded.Seals) (taken : Check.at h (S.takeOnce frames false (t false)) = some () ∧ Check.at h (S.takeOnce frames true (t true)) = some ()) (c f) :
    let N := Guarded.underAll (fun _ : Unit => S) (fun _ => m) (fun _ => wide) front (fun _ => frame) (fun _ => frames) (((), t), someTag, []); let A := S.tagged front
    (Check.at h (Paths.Once.perhaps (S.onceKey false (t false)) (A.model.scheme.dress A.model.schemeLayout).salted S.index.pieces c f) = some () → Check.at h (perhapsBy (N.onceKey false) N.model N.pieces c f) = some ()) ∧
    (Check.at h (Paths.Once.perhaps (S.onceKey true (t true)) (A.indexScheme.dress A.guardLayout).salted S.index.pieces c f) = some () → Check.at h (perhapsBy (N.onceKey true) N.guard N.pieces c f) = some ()) := by
  obtain ⟨_, u, -, v⟩ := Guarded.model_at (S := fun _ : Unit => S) (m := fun _ => m) (wide := fun _ => wide) (front := front) (frame := fun _ => frame) (frames := fun _ => frames) h () t someTag [] (G := G)
  obtain ⟨_, u', -, v'⟩ := Guarded.guard_at (S := fun _ : Unit => S) (m := fun _ => m) (wide := fun _ => wide) (front := front) (frame := fun _ => frame) (frames := fun _ => frames) h () t someTag [] (G := G)
  exact ⟨Once.Proof.perhaps_of u taken.1 v, Once.Proof.perhaps_of u' taken.2 v'⟩
theorem loneBy' {s : PublicFiles} (G : s.kernel.FormedOnce) (m wide h) (seals : Bool → Paths.Indexed Tag) (taken : Check.at h (Paths.takeBoth (s.kernel.takeOnce s.onceFrame) seals) = some ()) (c f) :
    let N := Guarded.underAll (fun _ : Unit => (s.kernel : Guarded p128)) (fun _ => m) (fun _ => wide) s.schedules.describe.length (fun _ => s.indexFrame) (fun _ => s.onceFrame) (((), fun b => ((seals b).tag, (seals b).sealed)), someTag, [])
    (Check.at h (@Paths.Once.perhaps _ _ s.tagged.names (s.outer.keys seals).1 s.tagged.model s.tagged.randomString c f) = some () → Check.at h (perhapsBy (N.onceKey false) N.model N.pieces c f) = some ()) ∧
    (Check.at h (@Paths.Once.perhaps _ _ s.tagged.names (s.outer.keys seals).2 s.safeguardPart s.tagged.randomString c f) = some () → Check.at h (perhapsBy (N.onceKey true) N.guard N.pieces c f) = some ()) := by
  obtain ⟨t, t'⟩ := (Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans taken)).choose_spec
  have k := loneAt G m wide s.schedules.describe.length s.indexFrame s.onceFrame h (fun b => ((seals b).tag, (seals b).sealed)) ⟨t, t'⟩ c f
  have e : s.outer.keys seals = (s.kernel.onceKey false ((seals false).tag, (seals false).sealed), s.kernel.onceKey true ((seals true).tag, (seals true).sealed)) := rfl
  have e' : s.tagged.randomString = s.kernel.index.pieces := rfl
  rw [e, e']
  refine ⟨fun a => k.1 a, fun a => k.2 a⟩
theorem lone (x : Brings) (seals : Bool → Paths.Indexed Tag) {h g} (tied : (tie x.1).evaluate g = true) (taken : Check.at h (Paths.takeBoth (x.1.files.kernel.takeOnce x.1.files.onceFrame) seals) = some ()) (c f) :
    let M := member chair program ((someSeat x, fun b => ((seals b).tag, (seals b).sealed)), someTag, []); let s := x.1.files
    (Check.at h (@Paths.Once.perhaps _ _ s.tagged.names (s.outer.keys seals).1 s.tagged.model s.tagged.randomString c f) = some () → Check.at h (perhapsBy (M.onceKey false) M.model M.pieces c f) = some ()) ∧
    (Check.at h (@Paths.Once.perhaps _ _ s.tagged.names (s.outer.keys seals).2 s.safeguardPart s.tagged.randomString c f) = some () → Check.at h (perhapsBy (M.onceKey true) M.guard M.pieces c f) = some ()) := by
  have k := sides ((someSeat x, fun b => ((seals b).tag, (seals b).sealed)), someTag, []) (lengths tied)
  have u := loneBy' x.2.1.2.1 (someSeat x).2 (Final.Proof.wide (chair (someSeat x))) h seals taken c f
  exact ⟨fun a => (congrArg (Check.at h) (k.1 c f)).trans (u.1 a), fun a => (congrArg (Check.at h) (k.2 c f)).trans (u.2 a)⟩
theorem batch (x : Brings) (π : x.1.files.KeyedProof) {g} (tied : (tie x.1).evaluate g = true) (h cs) : Check.at h ((member chair program (Brought.who ⟨x, π⟩)).batch cs π.2.2.1 π.2.2.2) = Check.at h (x.1.files.outer.batch cs π) := by
  let q := Brought.who ⟨x, π⟩
  have n : (chair q.1.1).1.batch.length = 128 ∧ ∀ b, (side chair q.1.1 b).bound.length = 192 := lengths tied
  refine (congrArg (fun B : _ → _ → _ → _ => Check.at h (B cs π.2.2.1 π.2.2.2)) (Brought.under (P := program) q n).1).trans ?_
  exact Guarded.underAll_batch (m := fun _ => Keyed.Brought.mode chair q.1.1) (wide := fun _ => Final.Proof.wide (chair q.1.1)) (front := (chair q.1.1).1.batch.length) x.1.files.kernel.bareKinds id
    (fun _ : Unit => Keyed.Brought.formed (placed · |>.toSeated) q.1.1) (kin placed q.1.1) h () π.1.2 π.2.1 cs π.2.2.1 π.2.2.2
theorem alone (q : Seat Stool) (c a b) : Few (checks (member chair program) c (.inl (q, a, b))) Once.Proof.asked Any := by
  have one {A} {k} {part : Committed ℕ A} {x c file n} (u : ∀ file, Few (loneBy k part x c file) n Any) : Few (perhapsBy k part x c file) n Any := by
    cases file; exacts [Counted.done trivial, Counted.step (u _) (fun _ _ => Counted.done trivial) le_rfl]
  have : (system chair q).calls ≤ 2 ^ 48 := (placed _).vouched.2
  exact Counted.step (one fun _ => ((briefly q).lone ..).1) (fun _ _ => Counted.step (one fun _ => ((briefly q).lone ..).2) (fun _ _ => Counted.done trivial) (by unfold Once.Proof.asked; omega)) (by unfold Once.Proof.asked; omega)
def sent (m : Message) : (Commitment × Commitment) × AnyFiles.Sent (Seat Stool) :=
  (m.2.1, m.2.2.map (fun y => (((someSeat m.1, fun b => ((y.1 b).tag, (y.1 b).sealed)), someTag, []), y.2)) fun y => (Brought.who ⟨m.1, y.2.2.1⟩, y.1, y.2.1, y.2.2.1.2.2, y.2.2.2))
theorem all (x : Brings) (π : x.1.files.KeyedProof) {g} (tied : (tie x.1).evaluate g = true) (h c p o y) :
    Check.at h (checks (member chair program) (c, π.2.2.1.safeguardCommitment) (.inr (Brought.who ⟨x, π⟩, p, o, π.2.2, y))) = Check.at h (x.1.files.outer.all (c, π.2.2.1.safeguardCommitment) p o π y) := by
  rw [checks, Paths.Outer.all, Check.at_bind, Check.at_bind, batch x π tied]; rfl
attribute [local irreducible] checks Paths.Outer.all in
theorem missed {h told log m} (wins : Wins h told log m) : let x := sent m
    ((x.1.1 ∈ told ∧ x.1.2 ∈ told) ∧ (tie (Picked.who x.2).1.1.1.1).evaluate h = true) ∧ ∃ r ∈ Check.at (endRule.on h) (checks (member chair program) x.1 x.2), Missed (member chair program) x.1 log x.2 r := by
  obtain ⟨x, cs, ⟨seals, a, b⟩ | ⟨p, o, π, y⟩⟩ := m <;> obtain ⟨first, yes, no⟩ := wins <;> refine ⟨first, ?_⟩ <;> dsimp only at first yes no ⊢ <;> generalize endRule.on h = g at yes no ⊢
  · let q : Seat Stool := ((someSeat x, fun b => ((seals b).tag, (seals b).sealed)), someTag, [])
    have u := (lone x seals first.2 yes.1 cs.1 a).1 yes.2.1; have v := (lone x seals first.2 yes.1 cs.2 b).2 yes.2.2
    refine ⟨[], ?_, fun k => no ⟨fun s => ?_, fun s => ?_⟩⟩
    · show Check.at g (checks _ cs (.inl (q, a, b))) = _
      rw [checks, Check.at_bind, u, Option.bind_some, Check.at_bind, v]; rfl
    · obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (k.1 s); exact Option.isSome_iff_exists.2 ⟨_, (extracted q).1 e⟩
    · obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (k.2 s); exact Option.isSome_iff_exists.2 ⟨_, (extracted q).2.1 e⟩
  obtain ⟨l, pass, no⟩ := no
  let q := Brought.who ⟨x, π⟩
  obtain ⟨c₁, c₂⟩ := cs; cases yes
  exact ⟨l, (all x π first.2 g c₁ p o y).trans pass, rfl, fun ⟨w, a, g, b, valid, right⟩ => no ⟨w, (extracted q).1 a, g, (extracted q).2.1 b, (extracted q (c := default) (log := [])).2.2 valid, fun v m => (Final.Proof.right_iff ..).1 (right v m)⟩⟩
end Proof
open Picked.Proof in
/-- **No file is fixed ahead**, and honest steps before the digests pay only for their loud queries. -/
theorem broughtGame (t : ℕ) : Game (8 + t) Wins (broughtError t) :=
  (memberGame (t := t) (Brought.roster (P := program) placed rfl) Final.Proof.rare (queries := Once.Proof.asked) (fields := 43) (tests := 138) narrowed (Brought.brief (P := program) placed rfl) alone
    (fun _ => ⟨fun _ => ⟨1, [], le_rfl, le_rfl, rfl⟩, fun _ => ⟨1, [], le_rfl, le_rfl, rfl⟩⟩)
    (Final.Keyed.Proof.tiedGives (S := system Brought.chair) (m := fun q => (Keyed.Brought.mode Brought.chair q.1.1, q.2.1)) (wide := fun q => Final.Proof.wide (Brought.chair q.1.1))
      fun q => Keyed.Brought.tagV ((Keyed.Brought.formed (placed · |>.toSeated) q.1.1).onceTagged _) _ ((Keyed.Brought.vouched (placed · |>.toSeated) q.1.1).onceTagged _))
    (tie ·.1.1.1.1) (fun _ => tie_few _) opensAt).via sent (fun _ _ _ _ => missed) fun _ _ => added
end KL.Picked
