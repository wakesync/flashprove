-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRingKeyed.lean: statements 4 and 5 for kits under roots, under keys. Roots and twins have no index. After KL/FinalKeyedKits. -/
import KL.RingTagged
import KL.FinalKeyedKits
noncomputable section
namespace VerifiableInference.Recast
variable {I : Interface} {M P F : Type} (R : Recast I M P F)
/-- Further first files pass as they are. -/
def also (X : Type) : Recast (I.also X) M (P × X) F := { R with start c p := R.start c p.1, shows p k := (R.shows p.1 k, p.2) }
end VerifiableInference.Recast
namespace KL.Final.Ring
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
variable (J : Ring)
abbrev keyedInterfaceAsRun : Interface := ((keyedTurns Unit).all fun i => Option (J.site i).member.Places).also J.circle.Files
/-- A batch's file names the places that proved it, and has the tag and the seal of its index. -/
abbrev keyedInterface : Interface := naming J.keyedInterfaceAsRun
/-- Each kit makes the indexes of its rooms at the start, and adds their openings to the files of its batches. -/
def adding : Recast J.taggedFace J.circle.interface.Mode J.circle.interface.Published J.keyedInterfaceAsRun.BatchFile :=
  (Recast.all (I := Ride.Linked Unit ℕ) (fun i => (J.site i).rooms.adding.withLinks _) Beside.keyedPart).also _
variable {J} (x : J.circle.Secrets)
variable {x}
namespace Rules
variable (rules : Rules x)
/-- Roots, twins and bonds, as in Rules.asRun. -/
def files := filesOn x (fun i => let P := (J.site i).provider; ((rules.routine i).troupe.best.node P.links P.somePlaces (x.own i) (2 ^ 26) (J.site i).budget).parts) fun e => ⟨_, rules.hand e⟩
end Rules
namespace Keyed
open _root_.KL.Final.Joined Ring.Proof
variable (x) in
abbrev plain [Lifetime] : Limits J.circle.interface.Mode := .all (fun i => ((Ring.Proof.sites x x).node i).takes) Lifetime.turns (2 ^ 64) (2 ^ 64)
variable (x) in
abbrev tags [Lifetime] (q : ℕ) : Limits (Σ i, Option (J.Tagged i)) := .all (fun i move requests => move.elim (requests = []) ((J.staff i).tagged.Fits (x.own i) · requests)) Lifetime.turns q (2 ^ 64)
set_option maxHeartbeats 800000 in
/-- The files of roots and twins, at the tables that act as the routines. -/
theorem filed (rules : Rules x) : let y : (J.taking (adopting rules)).circle.Secrets := x.taking _; Tied y ∧ ∃ hands : Hands y, @Eq ((∀ i, J.circle.wheel.Drawn i × Salts) → RandomizedOracleAlgorithm J.circle.Files) rules.files (filesOn y (provers _) hands.held) := by
  let T := adopting rules
  have e j s : (T j).1.1.load s (x.own j) = (rules.routine j).tables.load s (x.own j) := (Spun.adopt_load ..).trans (by erw [if_pos rfl])
  have index j s : (rules.routine j).tables.index s (x.own j) = (T j).1.1.index s (x.own j) := Eq.symm (adopt_index ..)
  let held e : (J.circle.tie e).bound.Hand ((T (J.ties.memberOf e)).1.1, x.own _) := { rules.hand e with index g s z u := ((rules.hand e).index g s z u).trans (index ..) }
  refine ⟨fun i => ⟨(rules.tied i).1, fun s => show ((T i).1.1.load s (x.own i)).2.1 = ((T _).1.1.load s (x.own _)).2.1 by rw [e, e]; exact (rules.tied i).2 s⟩, ⟨held, rules.rows⟩, ?_⟩
  let F (P : ∀ i, Star.Parts (J.site i).member.Places (J.site i).member.Secrets (J.circle.wheel.Drawn i × Salts) ℕ) (E : ∀ e, Ridden p128 Unit (J.circle.wheel.Drawn (J.ties.memberOf e))) :=
    strapFiles (R := fun i => J.circle.wheel.Drawn i × Salts) J.ties.memberOf J.ties.rootOf J.ties.maker (fun e => (J.ties.tie e).cut) (fun e => (E e).via Prod.fst) fun i => ((P i).node (J.site i).budget).sides (x.own i)
  have k P held : @Eq ((∀ i, J.circle.wheel.Drawn i × Salts) → RandomizedOracleAlgorithm J.circle.Files) (filesOn x P held) (F (fun i => pinned (P i) (x.own i)) fun e => (J.circle.tie e).bound.wide.only (held e)) := rfl
  exact (k ..).trans ((congrArg₂ F (funext fun i => let P := (J.site i).provider; P.troupe.pinned_adopt (x.own i) (x.own i) (P.taking (T i)).blank P.links P.somePlaces (2 ^ 26) (J.site i).budget (rules.routine i).tables P.tables (rules.routine i).fill)
    (funext fun e => Bound.only_eq ..)).trans (k (fun i => (J.site i).member.parts (T i)) fun e => ⟨_, held e⟩).symm)
end Keyed
end KL.Final.Ring
