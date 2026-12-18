-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalOnceCourt
import Proofs.Blind.Kernel
import Proofs.JointSource.Picked
/-! Halls and courts ask little, and neither for samples nor for IDs of indexes. The proofs follow KL/HallOnce. -/
set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
set_option maxHeartbeats 1600000
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical Proofs.Blind.Kernel
attribute [local irreducible] FlashProve.Compiler.withSalts
open Compiler.Joint hiding Seat court
open Ahead (Timid Shy)

/-- What the step behind the indexers asks of a service. -/
def Mild {I : Interface} (v : Service I) (s b : ℕ) : Prop := Timid v ∧ v.start.QueryBound s ∧ ∀ σ, (∀ m l, (v.batch σ m l).QueryBound b) ∧ ∀ i y, (v.part σ i y).QueryBound 0

theorem Mild.mono {I : Interface} {v : Service I} {s b s' b'} (k : Mild v s b) (le : s ≤ s') (le' : b ≤ b') : Mild v s' b' :=
  ⟨k.1, Ride.qb_mono _ k.2.1 le, fun σ => ⟨fun _ _ => Ride.qb_mono _ ((k.2.2 σ).1 ..) le', (k.2.2 σ).2⟩⟩

theorem Mild.court {Mode Note Files n r} {O : Fin n → Type} {s : Service (ownFace Mode Files ℕ)} {o : ∀ j, Service (Ride.Linked (O j) ℕ)} {K : Fin r → Star.Stock} {a b}
    (u : Mild s a b) (v : ∀ j, Mild (o j) a b) (searches : Searches K) (y) : Mild (Compiler.Joint.court Note K (member Note s o) y) ((n + 2) * a + 2 ^ 54) b := by
  refine ⟨Ahead.timid_court u.1 (fun j => (v j).1) searches.alone _, ?_, court_few u.2.2 fun j => (v j).2.2⟩
  have each : ∀ w, (member Note s o w).start.QueryBound a | .first => qb_done u.2.1 _ | .board => by trivial | .other j => qb_done (v j).2.1 _
  have few := searches.few
  have one j : (((K j).make (y j)).bind fun a => .done a.2.1).QueryBound (2 ^ 48 + 2) := qb_done
    (Nat.zero_add (2 ^ 48 + 2) ▸ ManyProofsKit.qb_bind (withSalts_noQuery (searches.alone j).1 ..) fun d => qb_done (FewAlg.queryBound ((searches.good j).some.asks (y j) d.1 d.2).2) _) _
  have all : (posts K y).QueryBound (2 ^ 54) := Ride.qb_mono _ (Star.qb_each one) (by omega)
  exact ManyProofsKit.qb_bind (qb_done (Star.qb_each fun i => each (who i)) _) fun _ => qb_done all _

theorem troupe_mild {I} {C : Troupe p128 I} {L K first blank x} {budget : LinkBudget} {admits : C.Mode → List ClientRequest → Prop}
    (k : (C.Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧ (C.atLink L K).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180)) ∧
      L.passes C.S.toPair C.H ∧ C.S.toPair.sizes.start ≤ 2 ^ 48 ∧ (Spun.atLink C.S).toPair.sizes.start ≤ 2 ^ 48)
    (met : ∀ m l, admits m l → C.Met x m l) (idle : ∀ m, C.Met blank m []) (f : Nonempty C.S.Mode ∧ (budget.batches ≤ C.H.serves ∧ budget.links * L.opens ≤ C.H.spare) ∧
      ∀ i, 37 * (C.room i).slots + effort ((C.room i).online false) + effort ((C.room i).online true) + C.S.index.counts.sum + 9 ≤ 2 ^ 53) :
    Mild ((C.node L first blank (2 ^ 26) budget).service x) (2 ^ 70) (2 ^ 55) := by
  obtain ⟨g⟩ := k.1.1.nodeGood (L := L) (trees := 2 ^ 26) (budget := budget) (first := first) (e := 2 ^ 53) (blank := blank) (V := (· = x)) (admits := admits) k.1.2 k.2.1
    (by rintro y m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [met m l a, idle m]) (by norm_num) f.1.some f.2.2 (Nat.add_comm ..).le k.2.2 ⟨le_rfl, le_rfl⟩ f.2.1.2
  exact Mild.mono (s := 2 ^ 53 + 2 ^ 48) (b := 2 ^ 53 + 2 ^ 48) (And.intro (Ahead.Timid.node (Troupe.shaped g) x) (Star.Node.service_asks g x)) (by norm_num) (by norm_num)

theorem named_mild {I} {C : Troupe p128 I} (N : Names C.Mode) {L K first blank x} {budget : LinkBudget}
    (k : (C.Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧ (C.atLink L K).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180)) ∧
      L.passes C.S.toPair C.H ∧ C.S.toPair.sizes.start ≤ 2 ^ 48 ∧ (Spun.atLink C.S).toPair.sizes.start ≤ 2 ^ 48)
    (idle : ∀ m, C.Met blank m []) (f : Nonempty C.S.Mode ∧ (budget.batches ≤ C.H.serves ∧ budget.links * L.opens ≤ C.H.spare) ∧
      ∀ i, 37 * (C.room i).slots + effort ((C.room i).online false) + effort ((C.room i).online true) + C.S.index.counts.sum + 9 ≤ 2 ^ 53) :
    Mild (((C.named N).node L first blank (2 ^ 26) budget).service x) (2 ^ 70) (2 ^ 55) :=
  troupe_mild (C := C.named N) (K := K) (admits := fun _ _ => False) ⟨⟨k.1.1.named N, k.1.2.namedLink N⟩, PairLinks.passes_named N.bound N.guardBound k.2.1, k.2.2⟩
    nofun (fun m => (congrFun₃ (Troupe.same_named N).1 ..).mpr (idle m)) f

theorem Chair.mild (s : Chair) (T x made) (formed : s.Formed) (renews : s.Renews) : Mild ((s.stampedNode T made).service (s.hold T made x)) (2 ^ 70) (2 ^ 55) :=
  named_mild (C := s.tagged T) _ (Chair.steadyTagged T formed) (Chair.idleBlank T formed) (s.factsTagged T x formed renews).2.2

namespace HallBy
variable {G : FloorBy} {J : HallBy G} (x : J.Secrets) {standIn : J.Secrets} (room : J.HasRoom) (quiet : standIn.Quiet)
include room quiet

theorem shy : (∀ i, Shaped ((sites x standIn).node i)) ∧ ∀ h ok, Shy h ok → ∀ r, Star.Avoids h ok (J.star.files x.hands r) := by
  have nodes := (loose (x := x) room quiet).1
  let T := sites x standIn; let S := onSites T J.star J.memberOf
  have shaped i : Shaped (T.node i) := let ⟨_, _, ⟨g⟩⟩ := nodes i; Troupe.shaped g
  have files h ok (k : Shy h ok) := k.roots (T := S) shaped (fun j => (Ridden.formed (JoinedBy.each (J.joined (J.maker j)))).1 (J.joined (J.maker j)).blank)
    (fun e => (Ridden.formed (JoinedBy.each (J.joined e))).2 ((J.joined e).blank, fun _ _ => 0, fun _ _ => 0)) ⟨x.held, x.hands.y, x.hands.data⟩
  exact ⟨shaped, same% files⟩

theorem mild : Mild (seats x) (2 ^ 70) (2 ^ 55) ∧ (∀ μ, (seatsFrom x μ).QueryBound (2 ^ 70)) ∧ ∀ {r} {K : Fin r → Star.Stock} (Note : Type) lines ω h ok, (∀ j, Alone (K j)) → Shy h ok →
    Star.Avoids h ok (wholeFrom x Note K lines ω) := by
  obtain ⟨nodes, files⟩ := loose (x := x) room quiet
  obtain ⟨shaped, avoids⟩ := shy x room quiet
  let T := sites x standIn
  have few : T.m ≤ 16 := room.few.1.1
  have nodes' i : ∃ V g b z o, z.slots ≤ 2 ^ 24 ∧ Nonempty (((T.node i).narrow V g).Good b z o (2 ^ 53 + 2 ^ 48)) := let ⟨_, _, k⟩ := nodes i; ⟨_, _, _, _, _, le_rfl, k⟩
  have start μ := Ride.qb_mono _ ((from_asks (S := T) (files x) μ).1 x.held fun i => let ⟨_, _, g⟩ := nodes i; ⟨_, _, _, g⟩) (show _ ≤ 2 ^ 70 by omega)
  have all (z : Halls.Proof.Started J.seated G.Drawn) (e : z = ⟨bareSeats x standIn, serviceFrom T (J.star.files x.hands) x.held⟩) : Mild z.1 (2 ^ 70) (2 ^ 55) ∧ (∀ μ, (z.2 μ).QueryBound (2 ^ 70)) ∧
      ∀ {r} {K : Fin r → Star.Stock} (Note : Type) lines ω h ok, (∀ j, Alone (K j)) → Shy h ok → Star.Avoids h ok (courtFrom Note K z.1 (fun j => (noNode j).service j.elim0) z.2 lines ω) := by
    subst e
    refine ⟨⟨Ahead.timid_sites (S := T) shaped avoids _, ?_, fun σ => (turn_asks (S := T) (more := J.star.files x.hands) (sizes := ⟨0, 0, 0, _, 0, 0⟩) nodes' σ).imp_left fun u _ _ => Ride.qb_mono _ (u _ _) (by norm_num)⟩,
      start, fun Note lines ω h ok a k => Hall.Once.avoidsFrom k (S := T) shaped (avoids h ok k) _ a _ _ _ _⟩
    erw [service_from]
    exact Nat.zero_add (2 ^ 70) ▸ ManyProofsKit.qb_bind Kits.Sites.quiet start
  exact all _ (both_eq x standIn)
end HallBy
end KL.Final
