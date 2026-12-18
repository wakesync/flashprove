-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Halls
import Proofs.Joint.Adding
import Proofs.JointSource.Indexes
import Proofs.JointSource.Late
import Proofs.JointSource.Meek

/-! Halls, courts and picked halls behind the indexers of their commit proofs. The proofs follow KL/FinalOnceHalls and KL/FinalOnceCourt. -/

set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 400
noncomputable section
namespace KL.Final
open KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Proofs.Joint (taggedTells hall_tells stamped_tells)
open scoped ENNReal Classical Proofs.Blind.Kernel
open Compiler.Joint hiding Seat court
attribute [local irreducible] FlashProve.Compiler.withSalts ZeroKnowledgeBy

theorem hides_congr {I : Interface} {A B} {sim : ServiceSimulator I A B} {s leak leak' limits ε} (e : leak = leak') (k : ZeroKnowledgeBy sim s leak limits ε) : ZeroKnowledgeBy sim s leak' limits ε := e ▸ k

namespace HallBy
variable {G : FloorBy} {J : HallBy G} {O : J.Other} {standIn : J.Secrets} {x : (J.redo O).Secrets} {ι : Type} {N : Indexes p128 ι}
abbrev Other.mark (O : J.Other) (t) : (J.mark t).Other := ⟨O.tables, O.tie, O.same, O.kin⟩
theorem HasRoom.mark {J : HallBy G} (k : J.HasRoom) (t) : (J.mark t).HasRoom := ⟨k.1, k.2, k.3, k.4, k.5, k.6, k.7⟩
abbrev seatsAt {J : HallBy G} (x : J.Secrets) (t) := seats (J := J.mark t) (x.mark t)
abbrev courtAt {J : HallBy G} (x : J.Secrets) (t) {n r} := court (J := J.mark t) (n := n) (r := r) (x.mark t)
theorem mild_whole {J : HallBy G} (x : J.Secrets) {standIn : J.Secrets} (room : J.HasRoom) (quiet : standIn.Quiet) {r} {K : Fin r → Star.Stock} (searches : Searches K) (lines) :
    let v := whole x Unit K lines; (Ahead.Timid v ∧ ∀ ω h ok, Ahead.Shy h ok → Star.Avoids h ok (wholeFrom x Unit K lines ω)) ∧ (∀ ω, (wholeFrom x Unit K lines ω).QueryBound (2 ^ 73)) ∧
      ∀ σ, (∀ m l, (v.batch σ m l).QueryBound (2 ^ 55)) ∧ ∀ i y, (v.part σ i y).QueryBound 0 := by
  have k := mild x room quiet
  have w := k.1.court (Note := Unit) (o := fun j => (noNode j).service j.elim0) (fun j => j.elim0) searches lines
  have few := searches.few
  exact ⟨⟨w.1, fun ω h ok u => k.2.2 Unit lines ω h ok searches.alone u⟩,
    fun ω => Ride.qb_mono _ (same% (startFrom_asks (K := K) (Z := fun w => (member Unit (seats x) (fun j => (noNode j).service j.elim0) w).State) (u := seatsFrom x) (room := fun _ => 0) k.2.1
      (fun j => (searches.good j).some) () lines ω) : _root_.id (wholeFrom x Unit K lines ω).QueryBound (2 ^ 70 + r * (2 ^ 48 + 2))) (by omega), w.2.2⟩
variable (at' : (ι → Bytes) → Fin J.n → Stamps)

abbrev seatsAhead (N : Indexes p128 ι) (standIn : J.Secrets) := N.simulator (I := J.seated) _root_.id fun t => seatsSimulator (standIn.mark (at' t))

section
variable {n r} (B : Shelf r) (tags : (ι → Bytes) → Fin r → Bytes) (other : Fin n → Chair) (T₀ : ∀ j, (other j).Tables) (u : (ι → Bytes) → Fin n → Stamps)
abbrev courtAhead (N : Indexes p128 ι) (standIn : J.Secrets) := N.simulator (I := courtFace J.seated.Mode Unit (fun j => (other j).Tagged) J.seated.Published ℕ r) _root_.id
  fun t => courtSimulator Unit (B.at (tags t)) (standIn.mark (at' t)) other T₀ (u t)
abbrev courtTagged {J : HallBy G} (x : J.Secrets) (T : ∀ j, (other j).Tables) (y : ∀ j, (other j).Secrets) :=
  leakOfAll fun i => (who i).told (Note := Unit) (Other := fun j => (other j).Tagged) (taggedTells x) (none, none) fun j => ((other j).taggedNode (T j)).tells (y j)
theorem court_tells {J : HallBy G} (x : J.Secrets) (T y v) : courtTells x Unit other T y v = courtTagged other x T y :=
  congrArg₂ (fun a b => leakOfAll fun i => (who i).told (Note := Unit) (Other := fun j => (other j).Tagged) a (none, none) b) (hall_tells x) (funext fun _ => stamped_tells ..)
end

variable (fair : N.Fair) (room : J.HasRoom) (quiet : standIn.Quiet) (stands : Tied standIn) (room' : (J.redo O).HasRoom) (k : Tied x)
include fair room quiet stands room' k

theorem seats_ahead [Lifetime] {asked : ℕ} (fewer : asked + 2 ^ 48 ≤ Lifetime.turns * 2 ^ 50) :
    ZeroKnowledgeBy (I := J.seated.also _) (seatsAhead at' N standIn) (Service.after (I := J.seated) N.making.asExperimentStep fun made => seatsAt x (at' (N.tags made))) (fun b => PMF.pure (taggedTells (J := J.redo O) x b))
      ⟨HallBy.takes (J := J.redo O) x, Lifetime.turns, asked, 2 ^ 64⟩ (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 143) := by
  have most := Lifetime.most
  have mild t := (mild (J := (J.redo O).mark (at' t)) (x.mark (at' t)) (standIn := (standIn.redo O).mark (at' t)) (room'.mark _) quiet).1
  refine fair.hides (I := J.seated) (T := fun t => seatsAt x (at' t)) (fun t => (mild t).1) (fun t => (mild t).2) (by dsimp only; omega) fun t => ?_
  have z := seats_cross (J := J.mark (at' t)) (O := O.mark _) (standIn := standIn.mark _) (x := x.mark (at' t)) fewer (room.mark _) quiet stands (room'.mark _) k
  exact hides_congr (congrArg (fun f b => PMF.pure (f b)) (hall_tells (x.mark (at' t)))) (same% z)

theorem court_ahead [Lifetime] {asked : ℕ} (fewer : asked + 2 ^ 48 ≤ 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 62) {n r} {B : Shelf r} (searches : ∀ t, Searches (B.at t)) (tags)
    (other : Fin n → Chair) (T₀ T : ∀ j, (other j).Tables) (u) (most : n ≤ 16) (renews : ∀ j, (other j).Formed ∧ (other j).Renews ∧ ∀ y, (other j).Quiet y) (lines : ∀ j, (B.base j).Root) (y) :
    let I := courtFace J.seated.Mode Unit (fun j => (other j).Tagged) J.seated.Published ℕ r
    ZeroKnowledgeBy (I := I.also _) (courtAhead at' B tags other T₀ u N standIn)
      (Service.after (I := I) N.making.asExperimentStep fun made => let t := N.tags made; courtAt x (at' t) Unit (B.at (tags t)) lines other T y (u t)) (fun b => PMF.pure (courtTagged other x T y b))
      (.all (courtTakes (J := J.redo O) x Unit other T y) Lifetime.turns asked (2 ^ 64))
      (J.copies * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 157 + (n * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167) + 1 / 2 ^ 143) := by
  intro I
  have few := Lifetime.most
  have mild t := ((mild (J := (J.redo O).mark (at' t)) (x.mark (at' t)) (standIn := (standIn.redo O).mark (at' t)) (room'.mark _) quiet).1.court (Note := Unit)
    (fun j => (other j).mild (T j) (y j) (u t j) (renews j).1 (renews j).2.1) (searches (tags t)) lines).mono (s' := 2 ^ 75) (by omega) le_rfl
  refine fair.hides (I := I) (T := fun t => courtAt x (at' t) Unit (B.at (tags t)) lines other T y (u t)) (fun t => (mild t).1) (fun t => (mild t).2) (by show _ + (asked + Lifetime.turns * _) ≤ _; omega) fun t => ?_
  have z := court_cross (J := J.mark (at' t)) (O := O.mark _) (standIn := standIn.mark _) (x := x.mark (at' t)) Unit fewer (room.mark _) quiet stands
    (room'.mark _) (searches (tags t)) other T₀ T (u t) most renews lines y k
  exact hides_congr (congrArg (fun f b => PMF.pure (f b)) (court_tells other (x.mark (at' t)) T y (u t))) (same% z)
end HallBy

namespace HallsBy
open HallBy hiding Secrets HasRoom id tells takes redo
variable {G : FloorBy} {r : ℕ} {J : HallsBy G r} {ι : J.Ids → Type} (N : ∀ d, Indexes p128 (ι d)) (at' : ∀ d, (ι d → Bytes) → Fin (J.hall d).n → Stamps) (tags : ∀ d, (ι d → Bytes) → Fin r → Bytes)

abbrev mark (J : HallsBy G r) (t : ∀ d, Fin (J.hall d).n → Stamps) : HallsBy G r := { J with hall d := (J.hall d).mark (t d) }
/-- What all halls' indexers would make of these results, and the tags. -/
abbrev Made : Type := ∀ d, (ι d → Indexed Tag) × (ι d → Bytes)
def madeOf (_ : J.Ids) (z : List (Tree × Ahead.Mark)) : Made (ι := ι) := fun d => ((N d).madeOf z, (N d).tagsOf (z.map (·.2)))
variable (B : Shelf r)

def aheadSimulator (standIn : J.Secrets) := Ahead.simulator (I := J.face Unit) ((fun d => (N d).jobs.dedup) ∘ J.pick) (madeOf N ∘ J.pick) (fun y => shownId (J := J.hall y.1) y.2 ∘ J.named) 128 fun L =>
  let t d := (N d).tagsOf (Ahead.marks L 0 (N d).jobs.dedup.length)
  simulator (J := J.mark fun d => at' d (t d)) Unit B (fun d => tags d (t d)) fun d => (standIn d).mark _

def ahead (x : J.Secrets) (lines : J.Ids → ∀ j, (B.base j).Root) := Ahead.picked (Mode := fun d => ((J.hall d).face Unit r).Mode) (Files := fun d => ((J.hall d).face Unit r).Published)
  (fun d m => let t := (N d).tagsOf m; whole ((x d).mark (at' d t)) Unit (B.at (tags d t)) (lines d)) (fun d m => let t := (N d).tagsOf m; wholeFrom ((x d).mark (at' d t)) Unit (B.at (tags d t)) (lines d))
  (fun d => (N d).jobs.dedup) (madeOf N) (firstDraw B.base G.draw) (ids x B.base (lines J.usual)) J.pick

abbrev wholeTagged (x : J.Secrets) (b : VerifiableInference.Batch (J.face Unit).Mode) :=
  leakOfAll (fun i => (who i).told (Note := Unit) (Other := fun j => (noNode j).T.Mode) (taggedTells (x b.mode.1)) (none, none) fun j => (noNode j).tells j.elim0) ⟨b.mode.2, b.members⟩

attribute [local irreducible] Star.Stock.id in
theorem ids_ask {H : HallBy G} {K : Fin r → Star.Stock} (base : Searches K) (x : H.Secrets) (lines ω) {α} (f : α → Fin G.masters ⊕ Fin r) :
    ∀ l : List α, (l.mapM fun i => HallBy.id x K lines ω (f i)).asExperimentStep.QueryBound (l.length * 2 ^ 49)
  | [] => trivial
  | i :: l => by
    erw [List.mapM_cons, Ride.step_bind, List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine ManyProofsKit.qb_bind ?_ fun _ => by erw [Ride.step_bind]; exact qb_done (ids_ask base x lines ω f l) _
    obtain j | j := f i; swap
    · rw [HallBy.id]; exact base.asks j _ (by norm_num) (lines j) (ω.2 j)
    have s := plainSteady (J := H) (H.owner j).1; have yes := Guarded.sides s.1.1.one.base.1.passes
    have : (H.plain.C (H.owner j).1).S.index.pieces.length ≤ 2 ^ 48 := (Index.length_pieces _).trans_le ((Nat.le_add_left ..).trans s.2.2.1)
    refine Ride.qb_mono _ (Stamp.id_asks _ _ ?_ ..) ?_ <;> simp only [HallBy.held] <;> cases (H.owner j).2
    exacts [(System.sizes _ yes.1).1, (System.sizes _ yes.2).1, show 0 + _ ≤ _ by omega, show List.length (Index.pieces _) + _ ≤ _ by omega]

variable {N B}
theorem picked_ahead [Lifetime] {asked : ℕ} (fewer : asked + 2 ^ 48 ≤ 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 62) (fair : ∀ d, (N d).Fair) (room : J.HasRoom) (base : Searches B.base) (searches : ∀ t, Searches (B.at t))
    (kept : ∀ t j y ω, (B.at t j).id y ω = (B.base j).id y ω) {standIn : J.Secrets} (quiet : ∀ d, (standIn d).Quiet) (held : SameHeld standIn)
    (O : ∀ d, (J.hall d).Other) (x : (J.redo O).Secrets) (lines) (room' : (J.redo O).HasRoom) (k : SameHeld x) (same : SameLines (J := J.redo O) B.base lines) :
    ZeroKnowledgeBy (I := (J.face Unit).also _) (aheadSimulator N at' tags B standIn) (ahead (J := J.redo O) N at' tags B x lines) (fun b => PMF.pure (wholeTagged x b))
      ⟨takes x Unit, Lifetime.turns, asked, 2 ^ 64⟩ (2 * (J.most * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 157 + Lifetime.turns / 2 ^ 167) + 1 / 2 ^ 143) := by
  have most := Lifetime.most
  let K := J.redo O
  have roomAt {J : HallsBy G r} (room : J.HasRoom) (t) : (J.mark t).HasRoom := ⟨room.1, fun d => ⟨(room.2 d).1.mark _, (room.2 d).2⟩⟩
  have mild d t := mild_whole (J := (K.hall d).mark (at' d t)) ((x d).mark _) (standIn := ((standIn d).redo (O d)).mark _) ((room'.2 d).1.mark _) (quiet d) (searches (tags d t)) (lines d)
  have meek : Ahead.Meek (Mode := fun d => ((K.hall d).face Unit r).Mode) (Files := fun d => ((K.hall d).face Unit r).Published)
      (fun d m => let t := (N d).tagsOf m; HallBy.whole ((x d).mark (at' d t)) Unit (B.at (tags d t)) (lines d)) (fun d m => let t := (N d).tagsOf m; wholeFrom ((x d).mark (at' d t)) Unit (B.at (tags d t)) (lines d))
      (fun d => (N d).jobs.dedup) (firstDraw B.base G.draw) (ids x B.base (lines J.usual)) 128 (41 * 2 ^ 35) (2 ^ 55) (2 ^ 73) (2 ^ 55) := by
    refine ⟨fun d => (fair d).jobs, firstDraw_quiet base.alone (masters (x K.usual).held ▸ Kits.Sites.quiet), fun ω => ⟨?_, fun h ok u => ?_⟩, fun d m => (mild d _).1, fun d m => (mild d _).2⟩
    · have : (J.redo O).k ≤ 64 := room.1
      erw [ids, Ride.step_bind]; exact Ride.qb_mono _ (qb_done (ids_ask base _ _ _ _ _) _) (by rw [List.length_finRange]; omega)
    · refine (Ride.only_mapM fun i _ => ?_).bind (Ride.only_pure _)
      obtain j | j := K.named i
      · exact (u.string _).bind (let y := HallBy.held (x K.usual) j; Halls.Once.shyCommit u (part := (Kits.filled (y.2.1.part y.1)).salted) ⟨nofun, nofun, rfl, rfl⟩ (KL.other false y.1 ⟨rfl, rfl⟩) _ _ _)
      · exact Halls.Once.shyCommit u (part := (B.base j).part.salted) (base.alone j).2.1 (base.alone j).2.2.1 _ _ _
  refine (Ahead.picked_hides (made := madeOf N) (pick := K.pick) (read := fun d y => shownId (J := K.hall d) y ∘ K.named) meek (by norm_num)
    (fun h d m ω _ y v => same% (shows (J := K.mark fun d => at' d ((N d).tagsOf m)) Unit (kept (tags d ((N d).tagsOf m))) (x := fun d => (x d).mark _) k same d h ω y (same% v)))
    (limits := ⟨takes x Unit, Lifetime.turns, asked, 2 ^ 64⟩)
    (sim := fun m => simulator (J := J.mark fun d => at' d ((N d).tagsOf (m d))) Unit B (fun d => tags d ((N d).tagsOf (m d))) fun d => (standIn d).mark _) fun m run => ?_).mono'
    (add_le_add le_rfl (Ahead.error_le (by norm_num) (by norm_num) (show 2 ^ 73 + (asked + Lifetime.turns * 2 ^ 55) ≤ _ by omega)))
  let t d := (N d).tagsOf (m d)
  have z := picked_cross (J := J.mark fun d => at' d (t d)) Unit (asked := asked + (128 * (41 * 2 ^ 35 + 1) + 1)) (by omega) (roomAt room _) (u := fun d => tags d (t d)) base (fun d => searches _) (fun d => kept _)
    (standIn := fun d => (standIn d).mark _) quiet held (fun d => (O d).mark _) (fun d => (x d).mark _) lines (roomAt room' _) k same
  replace z := hides_congr (leak' := fun b => PMF.pure (wholeTagged x b)) (funext fun b => congrArg (fun f => PMF.pure (leakOfAll (fun i => (who i).told (Note := Unit) (Other := fun j => (noNode j).T.Mode) f (none, none)
    fun j => (noNode j).tells j.elim0) ⟨b.mode.2, b.members⟩)) (hall_tells ((x b.mode.1).mark (at' _ (t _))))) z
  unfold ZeroKnowledgeBy at z
  exact (z run).1
end HallsBy
end KL.Final
