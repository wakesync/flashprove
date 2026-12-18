-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SeatOnce.lean: seats whose one-time proofs hash fixed tags. After KL/FinalKeyedWays. -/
import KL.FinalKeyedHall
import KL.CourtUpTo
import KL.FinalOnceBench
import KL.FinalRingOnce
import KL.RecastAlongside
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Ahead VerifiableInference Counted
open scoped ENNReal Classical
open Compiler.Joint
namespace Seat
theorem farFromStamped (s : Seat) (T : s.Tables) (made) {a d} {m : s.Tagged} {d'} (k : s.Apart a) : a ++ d ≠ ((s.stampedTroupe T made).room m.1).describe m.2 ++ d' := by
  obtain s | ⟨s, y⟩ | ⟨j, P, b, r⟩ := s; rotate_right; · exact farFromTagged _ T k
  all_goals have front (f : PublicFiles) (b : Seal) (m) : ((f.names b).describe m).take b.batch.length = b.batch := by obtain ⟨_, _, _ | _⟩ := f; exacts [List.take_length, List.take_left' rfl]
  · let b := (s.rooms.stamped s.rooms.own made).at m.1
    exact fun e => (k m.1).ne d (m.2.2.1 ++ (((s.rooms.setup m.1).names b).describe m.2.1).drop b.batch.length ++ d') (e.trans ((congrArg (· ++ m.2.2.1 ++ _ ++ d') (front (s.rooms.setup m.1) b m.2.1)).trans (by simp only [List.append_assoc]; rfl)))
  · let b := (s.rooms.stamped y made).at m.1
    exact fun e => (k m.1).ne d (m.2.2.1 ++ (((s.rooms.setup m.1).names b).describe m.2.1).drop b.batch.length ++ d') (e.trans ((congrArg (· ++ m.2.2.1 ++ _ ++ d') (front (s.rooms.setup m.1) b m.2.1)).trans (by simp only [List.append_assoc]; rfl)))
set_option maxHeartbeats 800000 in
theorem foundStamped {s : Seat} (T : s.Tables) (x : s.Secrets) (made) (formed : s.Formed) (turns queries bitChecks) : HoldsInEveryRun (I := turnsAt s.Tagged) ((s.stampedNode T made).service x) (Limits.withLinks ⟨fun m => s.Fits T x ⟨m.1, m.2.1⟩, turns, queries, bitChecks⟩) fun h view => (SearchesFind h →
    (s.stampedTroupe T made).Shows (s.plans.links s.papers.pair) s.someTagged (s.blank T) (fun _ => True) (2 ^ 26) x s.budget h view) ∧ KL.Keyed.Lies view :=
  let r := (steadyTagged T formed).1; let N := s.stampedNames made; let C := s.tagged T
  (Troupe.Steady.servesFound (C := C.named N) (V := fun _ => True) s.someTagged (s.blank T) (2 ^ 26) (r.1.named (C := C) N) (r.2.namedLink (C := C) N) x s.budget ⟨fun m => s.Fits T x ⟨m.1, m.2.1⟩, turns, queries, bitChecks⟩
    fun m l k => (congrFun₃ (Troupe.same_named (C := C) N).1 ..).mpr (met T x formed m l k)).both ((C.named N).lies ..).1
namespace Tie
variable {s : Seat} {T g} (t : s.Tie T g) (made : Stamps)
theorem copyStamped {t : s.Tie T g} (made) : t.site.member.base.copyShape = (s.stampedTroupe T made).copyShape := by cases t; rfl
/-- The member's first file is as written, and the twin or bond passes on it under the tags. -/
def HeldAt (h : Hash) (y : Commitment × ProofFiles × Bytes) : Prop := let S := t.site.member.base.kernel
  (t.joined.bound.wideAt fun g => (Guarded.stack S g).bound ++ S.tagsOf made g).Passes h y
set_option maxHeartbeats 1000000 in
theorem heldStamped {g' s'} {F : Footing s'} (t' : Joined F g') (same : g = g' ∧ t.joined.told = t'.told) {x x' y y'} (k : t.joined.Matches (t.own x) y) (k' : t'.Matches x' y') (rows : y = y') (hash blank some) :
    let h := endRule.on hash; let A := s.stampedNode T made; let B := t.joined.free.bond some; ∀ r ∈ (A.honest.sample.run h).support, ∀ (d : _ × Salts) (o : _ × Salts), d.2.Full 32 → o.2.Full 40 →
    let both := (Ride.released A.honest x r).evaluate h; let a := (A.sides x r).evaluate h; let b := ((t'.free.stock blank).release (t'.secret k') d).evaluate h
    t.HeldAt made h (Star.filed g both.1.commitment (Ride.shownBy both) b.1 ((B.make (t.joined.secret k, t.draws r.1, Tied.retape [t.joined.told.1.tail - 1, t.joined.told.1.rows - 1] d.1) o a.1 (B.order b.2 a.2)).evaluate h)) := by
  obtain ⟨s, T, g, t⟩ := t; obtain ⟨rfl, told⟩ := same
  intro h A B r m d o u v
  let M := s.member; let F := M.footing T; let S := M.base.kernel; let C := (kit s).stampedTroupe T made; let U : Spun p128 := C.S; let c := (U.workers C.H C.W U.bareKinds id id).committers x r.1
  have e : (Ride.released A.honest x r).evaluate h = ((U.stack _ c false ((drawString U.index.pieces).evaluate h) r.2).evaluate h, (U.stack _ c true ((drawString U.index.pieces).evaluate h) (upper r.2)).evaluate h) := Ride.release_at (P := C.firstAt (kit s).someTagged) rfl _ h
  let z : t.bound.Hands := ⟨_, (t.under (t.secret k).1).hand x⟩; let z' : t'.bound.Hands := ⟨_, (t'.under (t'.secret k').1).hand x'⟩
  cases g <;> exact _root_.cast (by computes) (Bound.passesBy t.bound t'.bound ⟨rfl, told⟩ (fun g => (Guarded.stack S g).bound ++ S.tagsOf made g) S.describe F.passes F.meets.totals (x := z) (F.meets.totals.owes _) (x' := z')
    ((if_pos rfl).trans (rows.trans (if_pos rfl).symm)) hash z' (z, r.1) (A := A) (z := x) (r' := r) r d o ⟨salts_full (x := CodeToy.uniform _) (fun _ => trivial) m, u, v⟩ rfl rfl (heq_of_eq (e.trans (by computes))))
end Tie
theorem markedStamped (s : Seat) (T : s.Tables) (made x r h) : ((Ride.released (s.stampedNode T made).honest x r).evaluate h).1.weightsFile.head? = some 0 :=
  let C := s.stampedTroupe T made
  (congrArg (·.1.weightsFile.head?) (Ride.release_at (P := C.firstAt s.someTagged) rfl _ h)).trans (Committed.release_mark (Name := ℕ) _ _ fun _ _ _ => rfl)
namespace Ways
def OnceServed : {s : Seat} → {T : s.Tables} → s.Ways T → type_of% s.OnceServed
  | kit s, _, o => (kit (s.runBy o.1)).OnceServed | sealed s b, _, o => (sealed (s.runBy o.1) b).OnceServed | judge j P b r, _, _ => (judge j P b r).OnceServed
set_option maxHeartbeats 800000 in
theorem servedOnce {s : Seat} {T : s.Tables} (o : s.Ways T) (x : s.Secrets) (made) (formed : s.FormedOnce) {hash} {u : ServiceView (turnsAt s.Tagged)} {v : ServiceView (keyedTurns s.Places)} (made' : made = s.making.evaluate (endRule.on hash))
    (shows : (s.stampedTroupe T made).Shows (s.plans.links s.papers.pair) s.someTagged (s.blank T) (fun _ => True) (2 ^ 26) x s.budget (endRule.on hash) u) (lies : KL.Keyed.Lies u)
    (tags : ∀ y ∈ u.batches, ∀ m ∈ y.1, s.TagsAt made (endRule.on hash) m) (e : v.onRequests (o.tag x) = (s.stamping made).view (endRule.on hash) u) : o.OnceServed x hash v := by
  obtain s | ⟨s, y⟩ | ⟨j, P, b, r⟩ := s; rotate_right; · exact Seat.servedAt T x made formed made' shows lies tags e
  all_goals obtain ⟨other, ⟨_, fits⟩, ⟨⟩⟩ := o
  · exact Seat.servedAt (s := kit (s.runBy other)) ⟨T.1, fits⟩ x made formed (made'.trans (by computes)) (_root_.cast (by computes) shows) lies (_root_.cast (by computes) tags) (_root_.cast (by computes) e)
  exact Seat.servedAt (s := sealed (s.runBy other) y) ⟨T.1, fits⟩ x made formed (made'.trans (by computes)) (_root_.cast (by computes) shows) lies (_root_.cast (by computes) tags) (_root_.cast (by computes) e)
end Ways
end Seat
end KL.Final
