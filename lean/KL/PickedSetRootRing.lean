-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedSetRootRing.lean: KL/PickedRootRing for programs, with no first answer kept. -/
import KL.PickedSetKits
import KL.PickedRootTop
set_option linter.ambiguousOpen false
set_option linter.unusedVariables false
noncomputable section
namespace FlashProve.Compiler.Joint
open VerifiableInference Star Given
theorem closeAt {Report : Type} {l : QueryLog} {n X} {node : Fin n → Node Report} {x : ∀ i, (node i).Secrets} {s : Service ((nodes node).also X)} {P : Program _ _ _} {limits ε} (near : @Star.At.Below ⟨l⟩ _ s.world (P.world (leakOfAll fun i => (node i).tells (x i))) limits ε) :
    Close l (P.simulatorFrom (l.lookup ·)) s (leakOfAll fun i => (node i).leak (x i)) limits ε := fun run => by
  let _ : Star.At.Given := ⟨l⟩
  rw [show (leakOfAll fun i => (node i).leak (x i)) = fun b => PMF.pure (leakOfAll (fun i => (node i).tells (x i)) b) from funext fun b => congrFun (Node.leak_eq ..) _]
  have : s.world.SimulatedAt (P.simulatorFrom Star.At.table) _ limits ε := fun run => Star.At.Program.lazy _ _ run ▸ near.near run
  exact Star.At.chance_eq (α := ServiceView _) _ ▸ this run
end FlashProve.Compiler.Joint
namespace FlashProve.Compiler.OwnSlot
open VerifiableInference Prob Later Star Joint
open scoped Classical
theorem shutBare {Report : Type} {Tail X : Type} [Fintype Tail] [Nonempty Tail] (S : Kits.Sites Report Tail) (first) (more : _ → RandomizedOracleAlgorithm X) (k) {most} (small : ∀ e m, ((S.life e).Q m).slots ≤ most) (L leak n all) (room : n * most ≤ all) :
    Nonempty (Shut (cutWorld (firstSlots k) ((((program S first more).simulatorFrom L).extend (same _).forgetting).world leak n)) ((((programSome S first more k).simulatorFrom L).extend (same _).forgetting).world (trimmedLeak (Option.map (·.take k)) leak) n) (lawOf (drawBytes 32)) Hit n all) := by
  let g := Trim.before (Joint.turns S X) ((Trim.all (I := Ride.Linked Unit Report) (fun e => life (S.life e) k (S.life e).any (small e)) S.toKits.program.start).also (Joint.copies (more ∘ Joint.draws S first)).start)
  refine ⟨g.bare ?_ L leak n _ room⟩
  refine Ends.bind (P := fun s => ∀ e, (s.2.2.1 e).2.2.2.2 = []) ((Ends.any _).bind fun _ _ => (Ends.any _).bind fun _ _ => .done fun _ => rfl) fun s u => ?_
  refine (Ends.any _).bind fun y _ => .done ⟨⟨rfl, rfl, fun e => ⟨rfl, fun _ _ => rfl, ?_⟩⟩, ?_⟩
  · exact congrArg (_, _, ·) (by rw [u e]; rfl)
  · show ∑ e, Node.shut (s.2.2.1 e).2.2 = 0
    exact Finset.sum_eq_zero fun e _ => congrArg (List.countP _) (u e)
end FlashProve.Compiler.OwnSlot
namespace KL.Keyed.Ring
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference Given Final.Ring
open scoped ENNReal Classical
variable {J : Final.Ring} {l : QueryLog}
def wholeProgram (standIn : J.circle.Secrets) : Star.Program J.taggedFace (Option (List Bool × List ℕ)) (Option (List ℕ)) := .behind J.making.asExperimentStep fun made => programAt (tagsOf made) standIn (ownFiles (tagsOf made) standIn)
/-- The service's simulator as a program, at tables, secrets and rows of its own. It opens the first slot alone. -/
def firstProgram (standIn : J.circle.Secrets) : Star.Program J.taggedFace (Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  .behind J.making.asExperimentStep fun made => let t := tagsOf made; Compiler.Joint.programSome ((fleetAt t).sites standIn.own) ((fleetAt t).firsts standIn.own) (ownFiles t standIn) 1
variable [Lifetime] (formed : J.FormedOnce) (room : J.HasRoom) {standIn : J.circle.Secrets} (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn) {other : J.Other} {x : (J.runBy other).circle.Secrets}
include formed room quiet stands
set_option maxHeartbeats 1600000 in
attribute [local irreducible] Given.Close in
theorem tagsBy (k : Final.Ring.Tied x) (hands : Final.Ring.Proof.Hands x) (t : J.Tags) {q} (le : q + l.length ≤ Lifetime.turns * 2 ^ 50) : let K := J.runBy other
    Given.Close (I := J.taggedFace) l ((programAt t standIn (ownFiles t standIn)).simulatorFrom (l.lookup ·)) (taggedBesides (J := K) x (proversAt (J := K) t) (filesOf (J := K) x (proversAt (J := K) t) fun e => (K.circle.tie e).bound.wide.only (hands.held e)))
      (leakOfAll fun i => leakWithLinks ((K.staff i).tagged.best.tells (x.own i))) (Final.Ring.Keyed.tags (J := K) x q) (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 160 + 4 * stuckAt l) := by
  intro K
  let _ : Star.At.Given := ⟨l⟩
  have near := Final.Ring.Once.acrossAt t (Final.Ring.Once.formed' formed) hands room quiet stands k q (le.trans (Nat.mul_le_mul_left _ (by norm_num)))
  rw [if_pos (show q + Star.At.size ≤ _ from le), ← stuck_law] at near
  have z := Compiler.Joint.closeAt (node := (Final.Ring.Once.sites (J := K) t x standIn.own).node) near
  rw [Final.Ring.Once.besides_eq (J := K) t (Final.Ring.Once.formed' (J := K) formed) standIn.own]
  exact cast (by computes) z
set_option maxHeartbeats 1600000 in
attribute [local irreducible] Given.Close in
/-- With all slots, for any service that first makes the indexes and then serves by these rules under their tags. -/
theorem wholeBy (rules : Final.Ring.Rules x) {t : Service J.taggedFace} {q} (le : q + l.length + 2 ^ 46 ≤ Lifetime.turns * 2 ^ 50)
    (real : Mix.Real (I := J.taggedFace) J.making.asExperimentStep t fun made => let u := tagsOf (J := J.runBy other) made; taggedBesides (J := J.runBy other) x (rules.proversAt (J := J.runBy other) u) (rules.filesAt (J := J.runBy other) u)) :
    let C i := (Final.Rooms.Proof.adopting (rules.routine i)).tagged
    Given.Close (I := J.taggedFace) l ((wholeProgram standIn).simulatorFrom (l.lookup ·)) t (leakOfAll fun i => leakWithLinks ((C i).best.tells (x.own i)))
      (.all (fun i move requests => move.elim (requests = []) ((C i).Fits (x.own i) · requests)) Lifetime.turns q (2 ^ 64)) (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 160 + 4 * stuckAt l) := by
  intro C
  obtain ⟨k, hands, e⟩ := Final.Ring.Once.filed rules
  let o : J.Other := { other with tables := Final.Ring.Proof.adopting rules }; let y : (J.runBy o).circle.Secrets := x.taking _
  simp only [(e _ _).1, fun t => (e t (rules.filesAt t)).2] at real
  have n := room.roots.few.1
  have first : J.making.asExperimentStep.QueryBound (J.n * 2 ^ 42) := DeterministicOracleAlgorithm.each_asks fun i => (Rooms.cheap (formed.1 i)).1
  have z := Given.Close.behind (I := J.taggedFace) (X := J.Made) (l := l) (t := t) (s := fun made => let u := tagsOf (J := J) made; taggedBesides (J := J.runBy o) y (proversAt (J := J.runBy o) u) (filesOf (J := J.runBy o) y (proversAt (J := J.runBy o) u) fun e => ((J.runBy o).circle.tie e).bound.wide.only (hands.held e))) (S := fun made => (programAt (J := J) (tagsOf made) standIn (ownFiles (J := J) (tagsOf made) standIn)).simulatorFrom) first (cast (by computes) real) (Given.ideal_behind (I := J.taggedFace) fun made => programAt (J := J) (tagsOf made) standIn (ownFiles (J := J) (tagsOf made) standIn))
    fun made l' u => tagsBy formed room quiet stands (other := o) (x := y) k hands (tagsOf (J := J) made) (l := l') (q := q) (by omega)
  exact cast (by computes) z
set_option maxHeartbeats 1600000 in
attribute [local irreducible] Given.Close in
/-- Under the rule and with the first slot alone. -/
theorem firstBy (rules : Final.Ring.Rules x) {t : Service J.taggedFace} {q} (le : q + l.length + 2 ^ 46 ≤ Lifetime.turns * 2 ^ 50)
    (real : Mix.Real (I := J.taggedFace) J.making.asExperimentStep t fun made => let u := tagsOf (J := J.runBy other) made; taggedBesides (J := J.runBy other) x (rules.proversAt (J := J.runBy other) u) (rules.filesAt (J := J.runBy other) u)) :
    let C i := (Final.Rooms.Proof.adopting (rules.routine i)).tagged
    Given.Close (I := J.taggedFace) l ((firstProgram standIn).simulatorFrom (l.lookup ·)) ((t.underRule endRule).trimming (firstSlots 1)) (trimmedLeak (Option.map (·.take 1)) (leakOfAll fun i => leakWithLinks ((C i).best.tells (x.own i))))
      (.all (fun i move requests => move.elim (requests = []) ((C i).Fits (x.own i) · requests)) Lifetime.turns q (2 ^ 64))
      (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 160 + 4 * stuckAt l + stuckAt l + q * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))) :=
  Given.Close.trimmed OwnSlot.hit_rare _ (Given.ideal_same (Given.ideal_behind _)) (Given.ideal_same (Given.ideal_behind _)) (wholeBy formed room quiet stands rules le real).underRule
    fun made L n few => (OwnSlot.shutBare _ _ _ 1 (onceSlots (tagsOf made) standIn.own) _ _ n _ (Nat.mul_le_mul_right _ few)).some
end KL.Keyed.Ring
