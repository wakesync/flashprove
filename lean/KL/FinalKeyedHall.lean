-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedHall.lean: a hall whose seats hash the tags of their indexes, before the openings are added. The proofs follow KL/FinalJointHall and FinalOwnHall. -/
import KL.FinalKeyedWays
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
open Compiler.Joint
namespace Seat
abbrev FitsTagged (s : Seat) (T : s.Tables) (x : s.Secrets) (m : s.Tagged) : List ClientRequest → Prop := s.Fits T x ⟨m.1, m.2.1⟩
abbrev taggedAt (s : Seat) (T : s.Tables) (blank : s.Secrets) : Star.Node ℕ := (s.tagged T).node (s.plans.links s.papers.pair) s.someTagged blank (2 ^ 26) s.budget
namespace Tie
variable {s : Seat} {T g} (t : s.Tie T g)
theorem sharesTagged {x a r w d} : Spun.Shares s.cast.S s.planned (s.tagged T).W g x a r w d → t.site.member.base.kernel.Shares _ (t.site.member.footing t.tables).tables g (t.own x) a (t.draws r) w d := t.shares
end Tie
end Seat
namespace Hall
variable {G : Floor} (J : Hall G)
/-- All seats have the form that keys ask. -/
class Formed : Prop where seats : ∀ i, (J.seat i).Formed
instance [k : J.Formed] (other) : (J.runBy other).Formed := ⟨k.1⟩
def tfleet : Fleet p128 := ⟨_, _, G.size, _, fun i => (J.seat i).tagged (J.tables i), fun i => (J.seat i).plans.links (J.seat i).papers.pair, fun i => (J.seat i).linksAt, fun i => (J.seat i).someTagged, fun i => (J.seat i).budget, J.master, J.owner⟩
abbrev tseated : Interface := ((Ride.Linked Unit ℕ).all fun i => Option (J.seat i).Tagged).also ((Fin J.m → Star.Posted) × (Fin J.k → List Bytes))
abbrev TTurn (w : Who 0) : Type := w.Turn J.tseated.Mode Entry.Judge.Pairs fun j => (noNode j).T.Mode
abbrev tcourt : Interface := (J.face.all fun i => J.TTurn (who i)).also (Fin 0 → Star.Posted)
variable {J} (x : J.Secrets)
namespace Keyed

/-! ## Proofs -/

open _root_.KL.Final.Joined
open Halls.Proof (Started blanks unnarrowed named)
variable [formed : J.Formed]
variable (J) in
theorem facts (i T x) (renews : (J.seat i).Renews) : let s := J.seat i; let C := s.tagged T; (∀ m l, s.FitsTagged T x m l → C.Met x m l) ∧ (s.Quiet x → ∀ m, C.Met x m []) ∧ Nonempty C.S.Mode ∧ (s.budget.batches ≤ C.H.serves ∧ s.budget.links * Scrolls.reads s.papers.pair ≤ C.H.spare) ∧
    ∀ i, 37 * (C.room i).slots + effort ((C.room i).online false) + effort ((C.room i).online true) + C.S.index.counts.sum + 9 ≤ 2 ^ 53 :=
  ⟨Seat.met _ _ (formed.1 i), fun q m => Seat.met _ _ (formed.1 i) m [] (Seat.idle _ _ _ q _), ((J.seat i).facts T x renews).2.2⟩
theorem ready : J.tfleet.Ready := ⟨fun i => Seat.steadyTagged (J.tables i) (formed.1 i), (Proof.ready (J := J)).2, (Proof.ready (J := J)).3⟩
theorem masters (blank) : (J.tfleet.sites blank).masters = G.draw := (Fleet.masters_eq _ ready).trans (congrArg _ (funext fun j => congrArg (Kits.master _) ((congrArg Stamp.n (Seat.forms ..).1).trans (J.owns j).2)))
variable {x}
theorem tied (k : Tied x) : J.tfleet.Tied x.own := fun i => fun | false, _ => (k i).1 | true, s => congrFun (k i).2 s
variable (x) (standIn : J.Secrets)
abbrev sites := J.tfleet.narrowed standIn.own x.own fun i => (J.seat i).FitsTagged (J.tables i) (x.own i)
abbrev tellsAt (w : Who 0) : VerifiableInference.Batch (J.TTurn w) → Option (List Bool × List ℕ) × Option (List ℕ) := w.told (leakOfAll fun i => ((sites x standIn).node i).tells (x.own i)) (none, none) fun j => (noNode j).tells j.elim0
abbrev tells := leakOfAll fun i => tellsAt x standIn (who i)
abbrev takesAt (w : Who 0) : J.TTurn w → List ClientRequest → Prop := w.admits (fun m => ((sites x standIn).node m.1).takes m.2) fun j => (noNode j).takes
abbrev inner [Lifetime] (q : ℕ) : Limits J.tcourt.Mode := .all (fun i => takesAt x standIn (who i)) Lifetime.turns q (2 ^ 64)
end Keyed
end Hall
end KL.Final
