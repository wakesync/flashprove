-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.JointSource.Chair
import Proofs.Masters.TiesBy
/-! The halls of KL/FinalJointHall and KL/FinalJointPicked over JoinedBy and Trees, below classes and routes. Searches are any stocks. -/
set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
attribute [local irreducible] FlashProve.Compiler.withSalts
open Compiler.Joint (Who who)
namespace Seat
abbrev takesTagged (s : Seat) (T : s.Tables) (x : s.Secrets) : Option s.Tagged → List ClientRequest → Prop := (Limits.withLinks ⟨s.FitsTagged T x, 0, 0, 0⟩).admits
end Seat
namespace Chair
abbrev takesTagged (s : Chair) (T : s.Tables) (x : s.Secrets) : Option s.Tagged → List ClientRequest → Prop := (Limits.withLinks ⟨s.FitsTagged T x, 0, 0, 0⟩).admits
/-- The seat's secrets, for its provers under tags. -/
def hold (s : Chair) (T : s.Tables) (made : Stamps) (x : s.Secrets) : (s.stampedTroupe T made).Secrets := x
def keep (s : Chair) (T : s.Tables) (made : Stamps) (r : s.cast.S.Both s.planned × Salts) : (s.stampedNode T made).T.Randomness := r
abbrev taggedNode (s : Chair) (T : s.Tables) : Star.Node ℕ := (s.tagged T).node (s.plans.links s.papers.pair) s.someTagged (s.blank T) (2 ^ 26) s.budget
inductive TieBy : (s : Chair) → s.Tables → Bool → Type | mk (s : Site) (b T guard) (t : JoinedBy (s.member.footing T) guard) : TieBy (sealed s b) T guard
namespace TieBy
def site : ∀ {s : Chair} {T g}, s.TieBy T g → Site | _, _, _, mk s .. => s
def tables : ∀ {s : Chair} {T g} (t : s.TieBy T g), t.site.member.Tables | _, _, _, mk _ _ T .. => T
def bytes : ∀ {s : Chair} {T g}, s.TieBy T g → Final.Seal | _, _, _, mk _ b .. => b.at 0
def joined : ∀ {s : Chair} {T g} (t : s.TieBy T g), JoinedBy (t.site.member.footing t.tables) g | _, _, _, mk _ _ _ _ t => t
def own : ∀ {s : Chair} {T g} (t : s.TieBy T g), s.Secrets → t.site.member.Secrets | _, _, _, mk .. => id
def draws : ∀ {s : Chair} {T g} (t : s.TieBy T g), s.cast.S.Both s.planned → t.site.member.base.kernel.Both (t.site.member.footing t.tables).planned | _, _, _, mk .. => id
end TieBy
end Chair

structure FloorBy where
  (masters size : ℕ)
  leaves : Fin masters → ℕ
abbrev FloorBy.Drawn (G : FloorBy) : Type := Fin G.masters → Kits.Master (Slot p128 G.size)
def FloorBy.draw (G : FloorBy) : RandomizedOracleAlgorithm G.Drawn := RandomizedOracleAlgorithm.each fun j => Kits.master (Slot p128 G.size) (G.leaves j)

structure HallBy (G : FloorBy) where
  (n m k : ℕ)
  seat : Fin n → Chair
  formed : ∀ i, (seat i).Formed
  master : Fin n → Bool → Fin G.masters
  owner : Fin G.masters → Fin n × Bool
  owns : ∀ j, master (owner j).1 (owner j).2 = j ∧ ((seat (owner j).1).half (owner j).2).code.n = G.leaves j
  alike : ∀ i guard, let other := owner (master i guard); other.2 = guard ∧ (seat i).stamp guard = (seat other.1).stamp guard ∧ (guard → (seat i).papers.index.onWord = (seat other.1).papers.index.onWord)
  tables : ∀ i, (seat i).Tables
  memberOf : Fin k → Fin n
  rootOf : Fin k → Fin m
  guard : Fin k → Bool
  tie : ∀ e, (seat (memberOf e)).TieBy (tables _) (guard e)
  maker : Fin m → Fin k
  makes : ∀ j, rootOf (maker j) = j
  same : ∀ e, guard e = guard (maker (rootOf e)) ∧ (tie e).joined.told = (tie (maker (rootOf e))).joined.told
  marks : Fin n → Stamps

/-- What is needed of the searches. -/
structure Searches {r} (K : Fin r → Star.Stock) : Prop where
  few : r ≤ 16
  good : ∀ j, Nonempty ((K j).Good 0 0 ⟨2 * 2 ^ 20 + 1, 4 * 2 ^ 20 + 2, 2 ^ 20, 1, 2 ^ 48, 0⟩)
  alone : ∀ j, Compiler.Joint.Alone (K j)
  asks : ∀ j n, 2 ^ 41 ≤ n → ∀ y d, ((K j).id y d).asExperimentStep.QueryBound n

/-- Searches whose proofs hash any tags. -/
structure Shelf (r : ℕ) where
  base : Fin r → Star.Stock
  part : ∀ j, Bytes → Committed (base j).Name (base j).Secret
  committer : ∀ j t, (base j).Root → (base j).Drawn → (part j t).Prover
abbrev Shelf.at {r} (B : Shelf r) (u : Fin r → Bytes) (j : Fin r) : Star.Stock := { B.base j with part := B.part j (u j), committer := B.committer j (u j) }
namespace HallBy
variable {G : FloorBy} (J : HallBy G)
abbrev joined (e) := (J.tie e).joined
structure Secrets where
  own : ∀ i, (J.seat i).Secrets
  rows : Fin J.m → Rows
  tied : ∀ e, (J.joined e).Matches ((J.tie e).own (own _)) (rows (J.rootOf e))
def copies : ℕ := ∑ i, ((J.seat i).budget.links + 1)
structure HasRoom : Prop where
  renews : ∀ i, (J.seat i).Renews
  few : (J.n ≤ 16 ∧ J.k ≤ 32) ∧ J.copies ≤ 2 ^ 16 ∧ ∀ i, (J.seat i).budget.batches ≤ 2 ^ 15 ∧ max (J.seat i).planned.size (J.seat i).planned.guard.size ≤ G.size
  spares : ∀ i guard, (J.seat i).Spares guard
  tails : ∀ j, ∑ i, ∑ guard with J.master i guard = j, (J.seat i).points guard + 2 ≤ ((J.seat (J.owner j).1).half (J.owner j).2).reach
  apart : ∀ e i, (J.seat i).Apart (J.joined e).labels.batch
  members : ∀ i, let s := J.seat i; let opens := Scrolls.opens s.papers.pair; ∃ places more, (opens ≤ places ∧ places * (s.budget.batches + more) ≤ opens * s.plans.serves s.papers.pair) ∧
    (more ≤ 64 ∧ ∀ e, J.memberOf e = i → more ≠ 0) ∧ ∀ g, ∑ e with J.memberOf e = i ∧ J.guard e = g, (J.joined e).places ≤ more * places
  roots : ∀ j, let t := J.joined (J.maker j); ∑ e with J.rootOf e = j, (J.joined e).places ≤ t.places * t.plansOf.serves
abbrev node (i : Fin J.n) : Star.Node ℕ := (J.seat i).stampedNode (J.tables i) (J.marks i)
def star : Compiler.Star ℕ := ⟨J.n, J.m, J.k, fun i => J.node i, fun j => (J.joined (J.maker j)).free.stockBy (J.joined (J.maker j)).blank,
  fun e => (J.joined e).free.bondBy ((J.joined e).blank, fun _ _ => 0, fun _ _ => 0), J.memberOf, J.rootOf⟩
def plain : Fleet p128 := ⟨_, _, G.size, _, fun i => (J.seat i).tagged (J.tables i), fun i => (J.seat i).plans.links (J.seat i).papers.pair, fun i => (J.seat i).linksAt, fun i => (J.seat i).someTagged, fun i => (J.seat i).budget, J.master, J.owner⟩
def fleet : Fleet p128 := ⟨_, _, G.size, _, fun i => (J.seat i).stampedTroupe (J.tables i) (J.marks i), fun i => (J.seat i).plans.links (J.seat i).papers.pair, fun i => (J.seat i).linksAt, fun i => (J.seat i).someTagged, fun i => (J.seat i).budget, J.master, J.owner⟩
abbrev seated : Interface := ((Ride.Linked Unit ℕ).all fun i => Option (J.seat i).Tagged).also ((Fin J.m → Star.Posted) × (Fin J.k → List Bytes))
abbrev mark (t : Fin J.n → Stamps) : HallBy G := { J with marks := t }
variable {J} (x : J.Secrets)
abbrev Secrets.mark (t : Fin J.n → Stamps) : (J.mark t).Secrets := ⟨x.own, x.rows, x.tied⟩
def Secrets.held : J.fleet.Secrets := fun i => (J.seat i).hold (J.tables i) (J.marks i) (x.own i)
def Secrets.hands : J.star.Secrets := ⟨x.held, fun j => (J.joined (J.maker j)).secret (x.tied _), fun e r d => ((J.joined e).secret (x.tied e), (J.tie e).draws r.1, Tied.retape [(J.joined e).told.1.tail - 1, (J.joined e).told.1.rows - 1] d)⟩
def Secrets.Quiet : Prop := ∀ i, (J.seat i).Quiet (x.own i)
def Tied : Prop := ∀ i, let other guard := (J.owner (J.master i guard)).1; let rows i string := (((J.seat i).troupe (J.tables i)).W.load string (x.own i)).2.1
  (x.own i).1.1 = (x.own (other false)).1.1 ∧ rows i = rows (other true)
def outset (i) (drawn : G.Drawn) := Kits.outset (J.node i) (x.held i) (((J.seat i).stampedTroupe (J.tables i) (J.marks i)).written G.size (drawn ∘ J.master i))
/-- **The seats with their roots.** -/
def seats : Service J.seated := (Kits.together (I := Ride.Linked Unit ℕ) G.draw (fun i => (J.node i).service (x.held i)) (outset x)).also fun state => J.star.files x.hands fun i => (state.1 i).2.2.1
def seatsFrom (drawn : G.Drawn) : type_of% (seats x).start := (RandomizedOracleAlgorithm.each fun i => outset x i drawn).bind fun a => (J.star.files x.hands fun i => (a i).2.2.2.2.1).bind fun files =>
  .done (default, (fun i => ((a i).1, (a i).2.1), files), fun i => (a i).2.2, [])
theorem seats_start : (seats x).start = G.draw.bind (seatsFrom x) := (Ride.assoc ..).trans (congrArg _ (funext fun _ => Ride.assoc ..))
abbrev tells : VerifiableInference.Batch J.seated.Mode → Option (List Bool × List ℕ) × Option (List ℕ) := leakOfAll fun i => (J.node i).tells (x.held i)
abbrev takes (m : J.seated.Mode) : List ClientRequest → Prop := (J.seat m.1).takesTagged (J.tables _) (x.own _) m.2

section
variable (Note : Type) {n r} (K : Fin r → Star.Stock) (lines : ∀ j, (K j).Root) (other : Fin n → Chair) (T : ∀ j, (other j).Tables) (y : ∀ j, (other j).Secrets) (u : Fin n → Stamps)
/-- **With a board of notes, searches, and other seats on commitments of their own.** -/
def court := Compiler.Joint.court (Report := ℕ) (Mode := J.seated.Mode) (Files := J.seated.Published) (Other := fun j => (other j).Tagged) Note K
  (Compiler.Joint.member Note (seats x) fun j => ((other j).stampedNode (T j) (u j)).service ((other j).hold (T j) (u j) (y j))) lines
abbrev courtTells := leakOfAll fun i => (who i).told (Note := Note) (Other := fun j => (other j).Tagged) (tells x) (none, none) fun j => ((other j).stampedNode (T j) (u j)).tells ((other j).hold (T j) (u j) (y j))
abbrev courtTakes (i) := (who i).admits (Note := Note) (Other := fun j => (other j).Tagged) (takes x) fun j => (other j).takesTagged (T j) (y j)

variable (J r) in
abbrev face : Interface := Compiler.Joint.courtFace J.seated.Mode Note (fun j => (noNode j).T.Mode) J.seated.Published ℕ r
/-- The same without other seats, as a pick needs it. -/
def whole : Service (J.face Note r) := Compiler.Joint.court Note K (Compiler.Joint.member Note (seats x) fun j => (noNode j).service j.elim0) lines
abbrev Drawn (G : FloorBy) : Type := G.Drawn × ∀ j, (K j).Drawn × Salts
def wholeFrom : Drawn K G → type_of% (whole x Note K lines).start := Compiler.Joint.courtFrom Note K (seats x) _ (seatsFrom x) lines
abbrev wholeTells := leakOfAll fun i => (who i).told (Note := Note) (Other := fun j => (noNode j).T.Mode) (tells x) (none, none) fun j => (noNode j).tells j.elim0
abbrev wholeTakes (i) := (who i).admits (Note := Note) (Other := fun j => (noNode j).T.Mode) (takes x) fun j => (noNode j).takes
def held (j : Fin G.masters) := let o := J.owner j; let C := J.plain.C o.1; (o.2, ({ C.stamp o.2 with frame := (J.seat o.1).frame o.2 } : Stamp p128), (bif o.2 then C.S.index.pieces else []), C.rows o.2 (x.own o.1))
def id (drawn : Drawn K G) : Fin G.masters ⊕ Fin r → DeterministicOracleAlgorithm Commitment
  | .inl j => let y := held x j; y.2.1.id y.1 y.2.2.1 y.2.2.2 (drawn.1 j) | .inr j => (K j).id (lines j) (drawn.2 j)
variable {Note} in
def shownId (files : (J.face Note r).Published) : Fin G.masters ⊕ Fin r → Commitment
  | .inl j => (files.1 0).2.elim (fun own => let y := own.1 (J.owner j).1; bif (J.owner j).2 then (y.2.map (·.safeguardCommitment)).headD default else y.1) default | .inr j => (files.2 j).1
end
end HallBy

/-- A hall for each value of the named IDs, of masters or of the r searches. -/
structure HallsBy (G : FloorBy) (r : ℕ) where
  (k most : ℕ)
  named : Fin k → Fin G.masters ⊕ Fin r
  hall : (Fin k → Commitment) → HallBy G
  usual : Fin k → Commitment
namespace HallsBy
open Compiler.Joint
variable {G : FloorBy} {r} (J : HallsBy G r)
abbrev Ids : Type := Fin J.k → Commitment
abbrev Secrets : Type := ∀ ids, (J.hall ids).Secrets
def pick (ids : J.Ids) : J.Ids := if ids.Injective then ids else J.usual
abbrev face (Note : Type) : Interface := ownFace (Σ ids, ((J.hall ids).face Note r).Mode) (Σ ids, ((J.hall ids).face Note r).Published) ℕ
def HasRoom : Prop := J.k ≤ 64 ∧ ∀ ids, (J.hall ids).HasRoom ∧ (J.hall ids).copies ≤ J.most
variable {J} (x : J.Secrets) (Note : Type) (K : Fin r → Star.Stock) (lines : J.Ids → ∀ j, (K j).Root)
def SameHeld : Prop := ∀ ids, HallBy.Tied (x ids) ∧ ∀ i j, J.named i = .inl j → HallBy.held (x ids) j = HallBy.held (x J.usual) j
def SameLines : Prop := ∀ ids i j, J.named i = .inr j → lines ids j = lines J.usual j
def ids (lines : ∀ j, (K j).Root) (drawn : HallBy.Drawn K G) : DeterministicOracleAlgorithm J.Ids := do
  let all ← (List.finRange J.k).mapM fun i => HallBy.id (x J.usual) K lines drawn (J.named i)
  pure (all.getD · default)
/-- **The picked service.** -/
def service (B : Shelf r) (u : J.Ids → Fin r → Bytes) (lines : J.Ids → ∀ j, (B.base j).Root) : Service (J.face Note) := chosen (fun d => HallBy.whole (x d) Note (B.at (u d)) (lines d))
  (picking _ (firstDraw B.base G.draw) (ids x B.base (lines J.usual)) J.pick fun d => HallBy.wholeFrom (x d) Note (B.at (u d)) (lines d))
abbrev tells (y : VerifiableInference.Batch (J.face Note).Mode) := HallBy.wholeTells (x y.mode.1) Note ⟨y.mode.2, y.members⟩
abbrev takes (m : (J.face Note).Mode) := HallBy.wholeTakes (x m.1) Note m.2.1 m.2.2
end HallsBy
end KL.Final
