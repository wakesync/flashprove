-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedRootUnder.lean: kits under roots with any bytes in the places of digests, before openings are added, and their hiding after given answers. After KL/RingOnce. -/
import KL.PickedRootRing
set_option linter.unusedVariables false
noncomputable section
namespace KL
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
/-- The root's frame and first bytes, and the first bytes of the batch that ties it. -/
structure RootSeal where
  (frame oneTime batch : Bytes)
namespace Ridden
variable {p : ℕ} [Big p] {X R : Type}
/-- The same prover under these bytes. -/
def under (D : Ridden p X R) (r : RootSeal) : Ridden p X R := let N : Names D.B.Mode := ⟨D.B.bound, D.B.guard.bound, D.B.frame, D.B.guardFrame, fun _ => r.batch⟩
  { D with B := D.B.named N, W x := (D.W x).named N, A := { D.A with bound := r.oneTime, frame := r.frame }, once x := { D.once x with } }
variable {D : Ridden p X R} {Shared : X → List Bytes → R → ℕ × Iop.Size × (ℕ → Bytes) → Bytes → Prop} {certs tails ε moves asks}
theorem once_under {A : System p} (bare : A.once.near = none) (a b H) (W : Witness A) (w d s pt) : System.attemptOnce { A with bound := a, frame := b } H { W with } false w d s pt = A.attemptOnce H W false w d s pt := by
  have e : System.startOnce { A with bound := a, frame := b } H w d pt = A.startOnce H w d pt := by
    funext i; simp only [System.startOnce, System.seen, System.beyond, Programs.near, bare, Option.filter_none, Option.elim_none]; rfl
  unfold System.attemptOnce; rw [e]; rfl
theorem Fits.under {V} (k : D.Fits Shared V certs tails ε moves asks) (bare : D.A.once.near = none) (r) : (D.under r).Fits Shared V certs tails ε moves asks := by
  have one (P : Programs) (x) : ({ P with bound := x } : Programs).accepts = P.accepts := rfl
  have two (Q : Plans) (P : Programs) (x) : Q.accepts { P with bound := x } = Q.accepts P := rfl
  have total {A : System p} {H W} (k : A.Total H W) (a b) : System.Total { A with bound := a, frame := b } H { W with } := fun w => ⟨(k w).1, (k w).2.1, (k w).2.2⟩
  refine ⟨⟨Pair.passes_named _ _ k.passes.1, PairPlans.passes_named _ _ k.passes.2.1, fun s => ⟨(k.passes.2.2.1 s).1, ⟨(k.passes.2.2.1 s).2.1⟩⟩, PairPlans.hopeful_named _ _ k.passes.2.2.2.1, k.passes.2.2.2.2⟩, k.meets,
    ⟨(one D.A.toPrograms _).trans k.side.1, (two _ D.A.toPrograms _).trans k.side.2.1, k.side.2.2.1, fun x => total (k.side.2.2.2.1 x) _ _, k.side.2.2.2.2.1, ?_⟩,
    fun x point => le_of_eq_of_le (tsum_congr fun d => congrArg (_ * Iop.Prover.dropped ·) (once_under bare ..)) (k.drops x point), k.sizes, fun x s q d w u v a b => ?_⟩
  · have := k.side.2.2.2.2.2; unfold Ridden.under; dsimp only; revert this; cases D.front <;> exact id
  have e (S : Spun p) (N s H y r) : ((S.named N).at s).copies H y r = (S.at s).copies H y r ∧ ((S.named N).at s).Indexed H y r = (S.at s).Indexed H y r := ⟨rfl, rfl⟩
  have cp (A : System p) (a b w τ i) (k : System.CpIndex { A with bound := a, frame := b } w τ i) : A.CpIndex w τ i := k
  have o {α : Type} (a b : α) : (D.under r).rider.order a b = D.rider.order a b := by unfold Ride.Rider.order; rfl
  have := k.shares x s q d w u v a (cp _ _ _ _ _ _ b)
  simp only [o]
  exact ⟨(e D.B _ _ _ _ _).1.trans this.1, (congrFun₂ (e D.B _ _ _ _ _).2 _ _).mpr this.2⟩
theorem only_under (D : Ridden p X R) (r x) : (D.under r).only x = (D.only x).under r := rfl
theorem Each.under (k : D.Each Shared certs tails ε moves asks) (bare : D.A.once.near = none) (r) : (D.under r).Each Shared certs tails ε moves asks := fun x => (k x).imp fun _ u => u.under bare r
theorem batch_apart (D : Ridden p X R) {a y} (b : ∃ d, y = chainInput Ride.zeros "batch" (a ++ d)) : ¬ Star.Begins D.rider.part y := by
  obtain ⟨d, rfl⟩ := b
  have fit : ∀ a ∈ ["batch", "link", "link2", "weights", "safeguard", "sample", "sample2"], Ride.Fit a := by simp [Ride.Fit]; decide
  have no {l u v} (m : l ∈ ["link", "link2", "weights", "safeguard", "sample", "sample2"]) (e : chainInput Ride.zeros "batch" u = chainInput Ride.zeros l v) : False := by
    obtain rfl := (Ride.chainInput_inj Ride.length_zeros Ride.length_zeros (fit _ (.head _)) (fit _ (.tail _ m)) e).2.1; simp at m
  exact fun ⟨_, b⟩ => b.elim (no (l := bif D.front then "weights" else "safeguard") (by cases D.front <;> simp)) (no (l := bif D.front then "sample" else "sample2") (by cases D.front <;> simp) ·.2)
end Ridden
theorem Final.Strap.under {R R'} {E : Ridden p128 Unit R} {E' : Ridden p128 Unit R'} {cut Shared certs tails} (k : Final.Strap E E' cut Shared certs tails) (bare : E.A.once.near = none) (r r') : Final.Strap (E.under r) (E'.under r') cut Shared certs tails :=
  ⟨k.fits.imp fun _ u => u.under bare r, k.carried⟩
namespace Picked.Ring
open KL.Final KL.Final.Ring _root_.KL.Final.Joined Ring.Proof
variable {J : Final.Ring}
/-- Bytes for each kit, and for each twin or bond. -/
abbrev Seal (J : Final.Ring) : Type := (∀ i, (J.site i).rooms.Seal) × (Fin J.ties.k → RootSeal)
variable (t : Seal J)
abbrev namesAt (i) := (J.site i).rooms.namesTagged (t.1 i)
abbrev fleetAt : Fleet p128 := J.taggedFleet.named (namesAt t)
abbrev proversAt (i) : J.TaggedParts i := (((J.staff i).tagged.best.named (namesAt t i)).node (J.staff i).links (J.staff i).someTagged (J.staff i).blank (2 ^ 26) (J.site i).budget).parts
/-- Kits on one master have one frame, the first bytes of twins and of batches differ, and roots have no index. -/
def Fine : Prop := J.taggedFleet.Framed (namesAt t) ∧ (∀ e i room, Unrelated (t.2 e).batch ((t.1 i).at room).batch) ∧ ∀ e, ((J.ties.tie e).root.half (J.ties.guard e)).part.near = none
variable (x : J.circle.Secrets)
def filesBy (provers : ∀ i, J.TaggedParts i) (held : ∀ e, (J.circle.tie e).bound.Hands) := filesOf x provers fun e => ((J.circle.tie e).bound.wide.under (t.2 e)).only (held e)
def ownFiles := filesOf x (proversAt t) fun e => ((J.circle.tie e).free.under (t.2 e)).only ((J.circle.tie e).secret (x.tied e))
/-- The simulator's program under these bytes, with its own roots, twins and bonds. -/
def programAt := Compiler.Joint.program ((fleetAt t).sites x.own) ((fleetAt t).firsts x.own) (ownFiles t x)
abbrev sites (blank : ∀ i, (J.site i).member.Secrets) := (fleetAt t).narrowed blank x.own fun i => (J.staff i).tagged.Fits (x.own i)
variable {x}
def rulesAt (rules : Rules x) (i) : J.TaggedParts i := let P := (J.site i).provider.toStaff; (((rules.routine i).tagged.best.named (namesAt t i)).node P.links P.someTagged (x.own i) (2 ^ 26) (J.site i).budget).parts
def filesAt (rules : Rules x) := filesBy t x (rulesAt t rules) fun e => ⟨_, rules.hand e⟩
/-- **The service** by these rules, under these bytes. -/
def served (rules : Rules x) : Service J.taggedFace := taggedBesides x (rulesAt t rules) (filesAt t rules)
omit t in
theorem bare {setup base g} (t : Bound setup base g) (k : (t.root.half g).part.near = none) : t.wide.A.once.near = none := by cases g <;> exact k
omit t in
theorem freeBare {setup} {P : Footing setup} {g} (t : Final.Joined P g) (k : (t.root.half g).part.near = none) : t.free.A.once.near = none := by cases g <;> exact k
theorem slots [Lifetime] (own e m) : ((((fleetAt t).sites own).life e).Q m).slots ≤ 2 ^ 24 := by
  revert m
  simp only [Fleet.sites]
  generalize (fleetAt t).split e = u
  obtain ⟨kit, number⟩ := u
  cases (number.1 != 0) <;> exact fun m => (Keyed.Rooms.Proof.slots (J.staff kit) ⟨m.1, m.2.1⟩).2
variable (formed : J.Formed)
theorem apart {blank} (fine : Fine t) (e y) (b : ∃ d, y = chainInput Ride.zeros "batch" ((t.2 e).batch ++ d)) :
    ¬ Compiler.Joint.First ((fleetAt t).sites blank).toKits y := by
  obtain ⟨d, rfl⟩ := b
  have fit : ∀ a ∈ ["batch", "link", "link2", "weights", "safeguard", "sample", "sample2"], Ride.Fit a := by simp [Ride.Fit]; decide
  have front (s : PublicFiles) (b : Final.Seal) (m) : ((s.names b).describe m).take b.batch.length = b.batch := by obtain ⟨_, _, _ | _⟩ := s; exacts [List.take_length, List.take_left' rfl]
  refine fun f => (Fleet.first_form _ f).elim (fun ⟨i, ⟨r, m, u⟩, d', v⟩ => (fine.2.1 e i r).ne d (u.1 ++ ((((J.site i).rooms.setup r).names ((t.1 i).at r)).describe m).drop ((t.1 i).at r).batch.length ++ d') ((clash v).2.trans ?_)) fun ⟨_, m, _, u⟩ => ?_
  · exact (congrArg (· ++ u.1 ++ _ ++ d') (front ((J.site i).rooms.setup r) ((t.1 i).at r) m)).trans (by simp only [List.append_assoc])
  obtain rfl := (Ride.chainInput_inj Ride.length_zeros Ride.length_zeros (fit _ (.head _)) (fit _ (.tail _ m)) u).2.1; simp at m
set_option maxHeartbeats 800000 in
/-- Routines act as tables. -/
theorem adopted (rules : Rules x) : @Eq (∀ i, J.TaggedParts i) (fun i => pinned (rulesAt t rules i) (x.own i)) fun i => pinned (proversAt (J := J.taking (adopting rules)) t i) (x.own i) := funext fun i => by
  let P := (J.site i).provider
  have k := P.toStaff.tagged.pinned_named (namesAt t i) (x.own i) (x.own i) (P.taking (adopting rules i)).blank P.links P.toStaff.someTagged (2 ^ 26) (J.site i).budget (rules.routine i).tables P.tables fun s m => (rules.routine i).fill s ⟨m.1, m.2.1⟩
  exact cast (by computes) k
include formed
theorem ready (fine : Fine t) : (fleetAt t).Ready := (Keyed.ready formed).named fine.1
theorem masters (fine : Fine t) (blank) : ((fleetAt t).sites blank).masters = J.draw := (Fleet.masters_named (Keyed.ready formed) fine.1 blank).trans (Keyed.masters formed blank)
set_option maxHeartbeats 800000 in
theorem besides_eq (fine : Fine t) (blank more) : taggedBesides x (proversAt t) more = Compiler.Joint.service (sites t x blank) more x.own := by
  unfold taggedBesides; rw [← masters t formed fine blank]; computes
theorem nodes {blank : ∀ i, (J.site i).member.Secrets} (renews : J.circle.Renews) (idle : ∀ i m, (J.staff i).troupe.Fits (blank i) m []) (i) :
    ∃ bounds opens, Nonempty (((sites t x blank).node i).Good bounds ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ opens (2 ^ 53 + 2 ^ 48)) :=
  let ⟨_, q, u⟩ := Rooms.Proof.steady (J.staff i); let r := Final.Keyed.Proof.steady (formed i) (J.staff i); let C := (J.staff i).tagged.best; let N := namesAt t i; have e := (Troupe.same_named (C := C) N).1
  ⟨_, _, (r.1.named (C := C) N).nodeGood (C := C.named N) (trees := 2 ^ 26) (budget := (J.site i).budget) (first := (J.staff i).someTagged) (blank := blank i) (V := (· = x.own i)) (admits := (J.staff i).tagged.Fits (x.own i)) (r.2.namedLink (C := C) N) (PairLinks.passes_named _ _ q)
    (by rintro y m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [(congrFun₃ e ..).mpr a.met, (congrFun₃ e ..).mpr ((Final.Keyed.Proof.fits (formed i) (J.staff i) ..).2 (idle i _)).met]) (by norm_num) (((Final.Proof.facts ((J.site i).rooms.setup 0)).2.1).some)
    (Rooms.Proof.work ((J.site i).provider.taking (J.tables i))) (Nat.add_comm ..).le u ⟨le_rfl, le_rfl⟩ (renews i).1⟩
set_option maxHeartbeats 800000 in
theorem asks (fine : Fine t) (hands : Hands x) (room : J.HasRoom) : (taggedBesides x (proversAt t) (filesBy t x (proversAt t) hands.held)).AsksAtMost (2 ^ 61) (2 ^ 53 + 2 ^ 48) 0 := by
  let T := sites t x fun i => (J.staff i).blank
  have node := nodes t (x := x) formed (fun i => (room.renews i).1) fun i => Rooms.Proof.idle (J.staff i)
  let C := J.circle; let E e := (C.tie e).bound.wide.under (t.2 e); let U := (Once.wheel J).star (proversAt t) E hands.held; let z := (Once.wheel J).hands (proversAt t) E hands.held x.own hands.held
  let S := Compiler.Joint.onSites T U C.memberOf
  have most := room.roots.few
  have m : J.ties.m ≤ 32 := (by simpa using Fintype.card_le_of_surjective _ fun j => ⟨_, J.ties.makes j⟩ : J.ties.m ≤ J.ties.k).trans most.2
  have files r : (filesBy t x (proversAt t) hands.held r).QueryBound (2 ^ 60) := by
    have same {X : Fin J.ties.k → Type} (P) (E : ∀ e, Ridden p128 (X e) _) (held) : filesOf x P (fun e => (E e).only (held e)) = ((Once.wheel J).star P E held).files ((Once.wheel J).hands _ _ _ x.own held) := rfl
    rw [show filesBy t x (proversAt t) hands.held = U.files z from same _ E _, show U.files z = S.files ⟨x.own, z.y, z.data⟩ from rfl]
    exact QueryBound.mono' _ (show J.n * (2 ^ 53 + 2 ^ 48) + (J.ties.m * (2 ^ 53 + 2 ^ 48 + 2) + J.ties.k * (2 * (2 ^ 53 + 2 ^ 48) + 7)) ≤ _ by omega)
      (Star.files_few (S := S) (fun i => FewAlg.queryBound ((node i).choose_spec.choose_spec.some.turn.2 _ _).1.2) (fun j => ⟨_, _, ⟨Ridden.stockGood (Ridden.Each.under (C.tie (C.maker j)).bound.each (bare _ (fine.2.2 _)) _) _⟩⟩)
        fun e _ _ _ _ => Ridden.few_made (Ridden.Each.under (C.tie e).bound.each (bare _ (fine.2.2 _)) _) ((C.tie e).bound.facts.2.2.2.1.trans (Nat.le_add_right ..)) (hands.held e, fun _ _ => 0, fun _ _ => 0) _ _ _ _)
  rw [besides_eq t formed fine]
  exact (Compiler.Joint.service_asks (S := T) (x := x.own) files fun i => let ⟨_, _, g⟩ := node i; ⟨_, _, _, _, _, g⟩).imp fun _ u => And.intro (Ride.qb_mono _ u.1 (show J.n * _ + _ ≤ 2 ^ 61 by omega)) u.2
omit formed t in
theorem only_eq {setup base g} (t : Bound setup base g) {W W' x} (z : t.Hand (W, x)) (index r) : (t.wide.under r).only ⟨_, z⟩ = (t.wide.under r).only ⟨(W', x), { z with index }⟩ := by cases g <;> rfl
omit formed t in
set_option maxHeartbeats 800000 in
theorem filed (rules : Rules x) : let K := J.taking (adopting rules); let y : K.circle.Secrets := x.taking _; Tied y ∧ ∃ hands : Hands y, ∀ t more,
    taggedBesides x (rulesAt t rules) more = taggedBesides y (proversAt (J := K) t) more ∧ filesAt t rules = filesBy (J := K) t y (proversAt (J := K) t) hands.held := by
  let T := adopting rules
  have index j s : (rules.routine j).tables.index s (x.own j) = (T j).1.1.index s (x.own j) := Eq.symm (adopt_index ..)
  let held e : (J.circle.tie e).bound.Hand ((T (J.ties.memberOf e)).1.1, x.own _) := { rules.hand e with index g s z u := ((rules.hand e).index g s z u).trans (index ..) }
  let E (t : Seal J) e := ((J.circle.tie e).bound.wide.under (t.2 e)).only ⟨_, rules.hand e⟩
  refine ⟨(Keyed.filed rules).1, ⟨held, rules.rows⟩, fun t more => ⟨(Once.pins (E := E t) ..).1.trans ((congrArg (taggedBesides x · more) (adopted t rules)).trans (Once.pins (x := x) (E := E t) ..).1.symm), ?_⟩⟩
  unfold filesAt filesBy
  exact (Once.pins _ more _).2.trans ((congrArg₂ (filesOf x) (adopted t rules) (funext fun e => only_eq ..)).trans (Once.pins (x := x) _ more _).2.symm)
variable {other : J.Other} {x : (J.runBy other).circle.Secrets} {standIn : J.circle.Secrets}
set_option maxHeartbeats 1600000 in
theorem acrossAt [Star.At.Given] [Lifetime] (fine : Fine t) (hands : Hands x) (room : J.HasRoom) (quiet : standIn.Quiet) (k' : Tied standIn) (k : Tied x) (q) (le : q + Star.At.size ≤ Lifetime.turns * 2 ^ 56) : let T := sites (J := J.runBy other) t x standIn.own
    Star.At.Below (I := J.taggedFace) (Compiler.Joint.service T (filesBy (J := J.runBy other) t x (proversAt (J := J.runBy other) t) hands.held) x.own).world
      (Star.Program.world (I := J.taggedFace) (programAt t standIn) (leakOfAll fun i => (T.node i).tells (x.own i)))
      (.all (fun i => (T.node i).takes) Lifetime.turns q (2 ^ 64)) (J.copies * Lifetime.turns / 2 ^ (if q + Star.At.size ≤ Lifetime.turns * 2 ^ 50 then 156 else 154) + Lifetime.turns / 2 ^ 160 + 4 * Star.At.law Star.At.stuck) := by
  let K := J.runBy other; let P i := (J.site i).provider.taking (J.tables i); let C := J.circle; let F := fleetAt t; let G := fleetAt (J := K) t
  let B := F.duo (fun i => (G.C i).W) (fun i => (G.C i).tables) (fun i => (G.C i).verdict) x.own standIn.own
  choose places shows wide some fit using room.roots.members
  obtain ⟨-, -, m, -⟩ := alone standIn room quiet
  have idle i (m : J.Tagged i) := (Final.Keyed.Proof.fits (formed i) (J.staff i) (standIn.own i) m.1 m.2.1 m.2.2 []).2 (Rooms.Proof.fitted (J.staff i) _ _ [] (quiet i _) (Keyed.nothing _))
  have size i : _ ≤ J.size := Finset.le_sup (Finset.mem_univ i)
  replace size i : ∀ c, ((F.C i).S.plansOf (F.C i).H c).size ≤ J.size := fun | false => (le_max_left ..).trans (size i) | true => (le_max_right ..).trans (size i)
  let E (b : Bool) e : Ridden p128 Unit ((F.C (C.memberOf e)).S.Both (F.C _).H × Salts) := Ridden.under (bif b then ((K.circle.tie e).bound.wide.only (hands.held e)).via Prod.fst else (C.tie e).fixed (standIn.tied e) Prod.fst) (t.2 e)
  have front e : (E false e).front = C.guard e := (freeFacts (C.tie e)).1
  have opens e : (E false e).H.opens = (C.tie e).places := (freeFacts (C.tie e)).2.2.2.2.2.1
  have e i := Fleet.same_named (F := J.taggedFleet) (y := namesAt t) i
  have key := Fleet.Bands.ringedAt (B := B) (y := fun _ => true) (admits := fun i => (K.staff i).tagged.Fits (x.own i)) G.first standIn.own
    (Fleet.duo_ready (F := F) (first := G.first) (ready t formed fine) (ready (J := K) t formed fine)) (Fleet.Tied.named (F := K.taggedFleet) (Keyed.tied (J := K) k)) (Fleet.Tied.named (F := J.taggedFleet) (Keyed.tied k')) size
    (fun j => by simp only [F, (e _).1, Fleet.stamp_named]; exact (room.tails j).trans_eq (congrArg Stamp.reach (Beside.Proof.stamp _ (J.tables _) _)).symm)
    (fun i => by rintro _ m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [(congrFun₃ (Troupe.same_named (C := (K.staff i).tagged.best) (namesAt t i)).1 ..).mpr a.met, (congrFun₃ (Troupe.same_named (C := (J.staff i).tagged.best) (namesAt t i)).1 ..).mpr (idle i m).met])
    (fun i r c => (e i).2.2 r c ▸ show effort (((P i).troupe.best.room r).online c) ≤ _ from le_trans (by cases c <;> omega) (Rooms.Proof.work (P i) r))
    (fun i => ⟨(room.renews i).1.2.2, (room.renews i).2⟩) (fun | i, false => room.spares i false | i, true => room.spares i true) wide (fun _ => rfl) ⟨⟨room.roots.few.1, room.few⟩, m, room.roots.few.2⟩
    C.memberOf C.rootOf C.maker (fun e => (C.tie e).cut) some (E := E) (fun e => let ⟨D, u⟩ := (C.tie e).pairBy (standIn.tied e) (hands.held e) Prod.fst; ⟨D.under (t.2 e), fun b => congrArg (Ridden.under · (t.2 e)) (u b)⟩)
    (fun e => ⟨_, _, by
      rw [front]
      exact fun | true => Strap.under (E := ((K.circle.tie e).bound.wide.only (hands.held e)).via Prod.fst) (E' := ((K.circle.tie _).bound.wide.only (hands.held _)).via Prod.fst) ⟨((K.circle.tie e).bound.each (hands.held e)).imp fun _ u => u.via _ fun _ _ _ _ _ => id, fun d _ => (K.circle.tie e).bound.carried (K.circle.tie _).bound (C.same e).2 _ _ (hands.same e) d⟩ (bare _ (fine.2.2 e)) _ _ | false => Strap.under (strap (C.tie e) _ (C.same e).2 _ _ (congrArg standIn.rows (C.makes _).symm) _ _ fun _ _ _ _ => id) (freeBare _ (fine.2.2 e)) _ _⟩)
    (fun e => ⟨⟨(freeFacts (C.tie e)).2.1, (freeFacts (C.tie e)).2.2.1⟩, fun u => ⟨fun c => shapes _ _ (C.same e).2 ((C.tie e).blank, u.2.1) c,
      fun y b => ⟨apart t fine e y b, fun j => Ridden.batch_apart _ b⟩⟩⟩)
    (fun j => by simp only [opens]; exact (room.roots.roots j).trans_eq (freeFacts _).2.2.2.2.2.2.symm) (fun i g => le_of_eq_of_le (Finset.sum_congr (Finset.ext fun e => by simp only [Finset.mem_filter, front]; rfl) fun e _ => opens e) (fit i g)) q le
  exact cast (by computes) key
end Picked.Ring
end KL
