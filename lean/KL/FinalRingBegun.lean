-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRingBegun.lean: statements 4 and 5 for kits under roots where kits, masters, roots, twins and bonds are made at any turn, from a list fixed ahead. -/
import KL.FinalRingBegunKits
import KL.FinalOwnRingRoutine
noncomputable section
namespace FlashProve.Compiler.Star
open VerifiableInference Counted
variable (S : Star ℕ) (z : S.Secrets) {masters : ℕ} {Master : Type} (master : Fin masters → RandomizedOracleAlgorithm Master) (masterOf : Fin S.n → Bool → Fin masters)
  (written : ∀ i, (Bool → Master) → (S.node i).T.Randomness → (S.node i).T.Randomness) (labels : ∀ i, Labels (Option (S.node i).T.Mode) (Option ℕ)) (route : (Σ i, Option (S.node i).T.Mode) → List ClientRequest → Σ i, Option (S.node i).T.Mode)
/-- The parts of Star.files, each bond on the first copies of its service. -/
def spokes : Spokes (Ride.Linked Unit ℕ) fun i => Option (S.node i).T.Mode :=
  { masters, Master, master, masterOf, route, roots := S.m, ties := S.k, Posted, Tie := List Bytes, kitOf := S.nodeOf, rootOf := S.stockOf
    kit i := ((S.node i).service (z.x i)).grading (labels i)
    outset i drawn := Kits.outset (S.node i) (z.x i) (written i drawn)
    Root j := (S.stock j).Drawn × Posted × Side
    root j := (S.stock j).make (z.y j)
    posted _ root := root.2.1
    tie e state root := let B := S.bond e; let drawn := state.2.2.1
      ((S.node _).sides (z.x _) drawn).asExperimentStep.bind fun a => B.own.bind fun o => (B.make (z.data e drawn root.1) o a.1 (B.order root.2.2 a.2)).asExperimentStep }
variable {S z master} {a : ℕ} {once : ProverSizes} (nodes : ∀ i, ∃ V u b s o, Nonempty (((S.node i).narrow V u).Good b s o a)) (stock : ∀ j, ∃ room abort, Nonempty ((S.stock j).Good room abort once))
include nodes stock
variable (S) in
theorem spokes_parts : let P := S.spokes z master masterOf written labels route
    (∀ i, (∀ ν, (P.outset i ν).QueryBound a) ∧ ∀ σ, (∀ m l, ((P.kit i).batch σ m l).QueryBound a) ∧ ∀ t x, ((P.kit i).part σ t x).QueryBound 0) ∧ ∀ j, (P.root j).QueryBound (once.start + 2) :=
  ⟨fun i => let ⟨_, _, _, _, _, ⟨g⟩⟩ := nodes i
      ⟨fun _ => Nat.zero_add a ▸ ManyProofsKit.qb_bind g.form.draws.1 fun _ => qb_done (Node.start_asks g (z.x i) _) _, fun σ => ((Node.service_asks g (z.x i)).2 σ).imp_left fun k m _ => k m _⟩,
    fun j => let ⟨_, _, ⟨g⟩⟩ := stock j; Nat.zero_add (once.start + 2) ▸ ManyProofsKit.qb_bind (withSalts_noQuery g.draw ..) fun d => qb_done (FewAlg.queryBound (g.asks _ d.1 d.2).2) _⟩
end FlashProve.Compiler.Star
namespace KL.Final.Ring
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
variable (J : Ring)
/-- A kit's ID and first files, or a root's with those of a twin or bond. -/
abbrev Files : Type := Commitment × List ProofFiles ⊕ Star.Posted × List Bytes
/-- A turn is a turn of the underlying service, the beginning of a kit, or a twin or bond. -/
abbrev interfaceBegun : Interface := J.circle.interface.coming (Fin J.n ⊕ Fin J.ties.k) Files
abbrev limitsBegun [Lifetime] : Limits J.interfaceBegun.Mode := J.circle.limits.begun _
/-- One draw of Ring.draw. -/
def drawMaster (j : Fin J.masters) := Kits.master (Slot p128 J.size) ((J.site (J.owner j).1).half (J.owner j).2).code.n
variable {J} (x : J.circle.Secrets)
def scores (i) : Labels (Option (J.site i).member.Places) (Option ℕ) := { Member.classes with label := (J.site i).member.score (x.own i) }
variable {x}
namespace Proof
open _root_.KL.Final.Joined
theorem masterQuiet (j) : (J.drawMaster j).QueryBound 0 := fun _ => Twin2.quiet_bind (fun _ => qb_done (Twin2.drawBytes_quiet _) _) _ (Twin2.drawList_quiet ..)
theorem nodeGood (renews : J.circle.Renews) (i) : let P := (J.site i).provider.taking (J.tables i); let H := P.troupe.best.H
    Nonempty ((((provers J i).node (J.site i).budget).narrow (fun _ => False) fun _ _ => False).Good ⟨H.opens, H.serves, H.spare, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ P.links.opens (2 ^ 53 + 2 ^ 48)) :=
  let P i := (J.site i).provider.taking (J.tables i)
  let ⟨r, q, u⟩ := Rooms.Proof.steady (P i).toStaff; r.1.nodeGood (C := (P i).troupe.best) (trees := 2 ^ 26) (budget := (J.site i).budget) (asks := 2 ^ 53 + 2 ^ 48) (first := (P i).somePlaces) (blank := (P i).blank) (V := fun _ => False) (admits := fun _ _ => False) r.2 q
    (by rintro y m l (⟨⟨⟩, -⟩ | ⟨rfl, rfl⟩); exact (Rooms.Proof.idle (P i).toStaff m).met) (by norm_num) (Final.Proof.facts ((J.site i).rooms.setup 0)).2.1.some (Rooms.Proof.work (P i)) (Nat.add_comm ..).le u ⟨le_rfl, le_rfl⟩ (renews i).1
end Proof
end KL.Final.Ring
