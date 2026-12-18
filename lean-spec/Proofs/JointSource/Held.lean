-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.JointSource.Defs
import Proofs.Masters.Under
/-! Ties on first files whose proofs hash the tags of their indexes. The proofs follow KL/SeatOnce and KL/FinalOnceHalls. -/
set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
attribute [local irreducible] FlashProve.Compiler.withSalts
namespace JoinedBy
variable {setup : Setup} {provider : Footing setup} {guard : Bool} (t : JoinedBy provider guard)
/-- The tie passes the check under the key of this stamp. -/
def TakesOnce (own : Seal) (hash : Hash) (stamp : Tag × Bytes) (y : Commitment × ProofFiles × Bytes) : Prop :=
  (bondCheck setup t.root guard own t.labels (y.1, y.2.1.safeguardCommitment) ((t.request.1, t.request.2, (y.2.1, none, none), [y.2.2]), stamp)).evaluate hash = true
end JoinedBy
namespace Chair.TieBy
variable {s : Chair} {T g} (t : s.TieBy T g) (made : Stamps)
/-- The tie passes on the member's first file as written under the tags. -/
def HeldAt (h : Hash) (y : Commitment × ProofFiles × Bytes) : Prop := let b := t.site.member.base.stamped t.bytes made
  (t.joined.bound.wideBy b.oneTime b.safeguardOneTime b.frame b.safeguardFrame t.joined.labels).Passes h y
set_option maxHeartbeats 1000000 in
theorem heldStamped {g' s'} {F : Footing s'} (t' : JoinedBy F g') (same : g = g' ∧ t.joined.told = t'.told) {x x' y₀ y'} (k : t.joined.Matches (t.own x) y₀) (k' : t'.Matches x' y') (rows : y₀ = y') (hash blank some) :
    let h := endRule.on hash; let A := s.stampedNode T made; let B := t.joined.free.bond some; ∀ r ∈ (A.honest.sample.run h).support, ∀ (d : _ × Salts) (o : _ × Salts), d.2.Full 32 → o.2.Full 40 →
    let both := (Ride.released A.honest x r).evaluate h; let a := (A.sides x r).evaluate h; let b := ((t'.free.stock blank).release (t'.secret k') d).evaluate h
    t.HeldAt made h (Star.filed g both.1.commitment (Ride.shownBy both) b.1 ((B.make (t.joined.secret k, t.draws r.1, Tied.retape [t.joined.told.1.tail - 1, t.joined.told.1.rows - 1] d.1) o a.1 (B.order b.2 a.2)).evaluate h)) := by
  obtain ⟨s, y, T, g, t⟩ := t; obtain ⟨rfl, told⟩ := same
  have labels : t'.labels = { t.labels with batch := t'.labels.batch } := congrArg₂ (RootSeal.mk · · _) (congrArg (·.2.2.1) told).symm (congrArg (·.2.2.2) told).symm
  intro h A B r m d o u v
  let M := s.member; let F := M.footing T; let S := M.base.kernel; let C := (sealed s y).stampedTroupe T made; let U : Spun p128 := C.S; let c := (U.workers C.H C.W U.bareKinds id id).committers x r.1
  have e : (Ride.released A.honest x r).evaluate h = ((U.stack _ c false ((drawString U.index.pieces).evaluate h) r.2).evaluate h, (U.stack _ c true ((drawString U.index.pieces).evaluate h) (upper r.2)).evaluate h) := Ride.release_at (P := C.firstAt (sealed s y).someTagged) rfl _ h
  let z : t.bound.Hands := ⟨_, (t.under (t.secret k).1).hand x⟩; let z' : t'.bound.Hands := ⟨_, (t'.under (t'.secret k').1).hand x'⟩
  have key := Bound.passesUnder t.bound (M.base.names (M.base.stamped (y.at 0) made)) t.labels F.passes F.meets.totals (x := z) (F.meets.totals.owes _) t'.bound (congrArg (·.1) told) (congrArg (·.2.1) told) t'.bare (x' := z')
    ((if_pos rfl).trans (rows.trans (if_pos rfl).symm)) t'.labels.batch
  rw [← labels] at key
  cases g <;> exact _root_.cast (by computes) (key hash z' (z, r.1) (A := A) (z := x) (r' := r) r d o ⟨salts_full (x := CodeToy.uniform _) (fun _ => trivial) m, u, v⟩ rfl rfl (heq_of_eq (e.trans (by computes))))
set_option maxHeartbeats 1000000 in
/-- **What is held passes under the member's key**, once the openings are added. -/
theorem takesOnce (formed : s.FormedOnce) {hash c} {f : ProofFiles} {root file} {made' : Stamps} : let h := endRule.on hash; let made := s.making.evaluate h
    (∀ g, (made' g).tag = (made g).tag) → t.HeldAt made' h (Star.filed g c f root file) →
    let u := ((t.site.member.base.outerUnder t.bytes).paste made (c, f.safeguardCommitment) (f.weights, f.safeguardWeights)).evaluate h
    t.joined.TakesOnce t.bytes hash (stampsOf made g) (Star.filed g c { f with weights := u.1, safeguardWeights := u.2 } root file) := by
  obtain ⟨s, b, T, g, t⟩ := t
  intro h made alike k
  have e (S : Guarded p128) : S.tagsOf made' = S.tagsOf ((s.rooms.outerUnder b).make.evaluate h) := funext fun g => by simp only [Guarded.tagsOf, alike]; rfl
  simp only [HeldAt, PublicFiles.stamped, e] at k
  exact t.bound.checksUnder (formed.2 0).1.2.1 (b.at 0) t.labels k
end Chair.TieBy
end KL.Final
