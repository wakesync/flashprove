-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RingOnce.lean: kits under roots whose one-time proofs hash fixed tags, before any openings are added. After KL/RingTagged. -/
import KL.FinalRingKeyed
import KL.FinalRootsOnce
import KL.OnceKits
import KL.FinalOnceRooms
import KL.JointIds
noncomputable section
open KL FlashProve FlashProve.Compiler in
set_option maxHeartbeats 1000000 in
theorem KL.Troupe.pinned_named {p I} [KL.Big p] (C : KL.Troupe p I) (N : KL.Names C.Mode) (x blank blank' : C.Secrets) (L) (first : C.Mode) (trees budget) (W W₀ : KL.Spun.Witnesses C.S) (t) :
    @Eq (FlashProve.Compiler.Star.Parts C.Mode C.Secrets (C.S.Both C.H × FlashProve.Compiler.Salts) ℕ) (KL.pinned (((C.taking W t C.verdict).best.named N).node L first blank trees budget).parts x)
      (KL.pinned (((C.taking (W.adopt W₀ x) t C.verdict).best.named N).node L first blank' trees budget).parts x) := by
  let T := List Bytes → (C.named N).Mode → (C.named N).Secrets → Texts → Leaves (ZMod p); let n (W : Spun.Witnesses C.S) : Spun.Witnesses (C.named N).S := W.named _
  let f (V) (u : T) : (C.named N).Acts := ((C.named N).taking V u C.verdict).acts x L first trees; let g (V) : T := ((C.named N).taking V t C.verdict).best.tables
  have k : f ((n W).adopt (n W₀) x) (g ((n W).adopt (n W₀) x)) = f (n W) (g (n W)) := (C.named N).acts_adopt x L first trees (n W) (n W₀) t C.verdict
  have best (D : Troupe p I) (y) : (D.named y).best = D.best.named y := by unfold Troupe.best Troupe.Serve; rfl
  have c W : g (n W) = (C.taking W t C.verdict).best.tables := eq_of_heq (congr_arg_heq Troupe.tables (best (C.taking W t C.verdict) N) :)
  rw [show (n W).adopt (n W₀) x = n (W.adopt W₀ x) from Spun.adopt_named .., c, c] at k
  let A (z : (C.named N).Acts) : Star.Parts C.Mode C.Secrets (C.S.Both C.H × Salts) ℕ := ⟨(C.named N).dressedTypes, _, _, _, (C.named N).firstAt, (C.named N).acting x first trees z, (C.named N).actingLater x L first trees z, fun _ _ => default⟩
  have a W u (blank : C.Secrets) : @Eq (Star.Parts C.Mode C.Secrets (C.S.Both C.H × Salts) ℕ) (pinned (((C.taking W u C.verdict).named N).node L first blank trees budget).parts x) (A (f (n W) u)) := rfl
  exact (a W (C.taking W t C.verdict).best.tables blank).trans ((congrArg A k.symm).trans (a _ (C.taking (W.adopt W₀ x) t C.verdict).best.tables blank').symm)
namespace KL.Final.Ring
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Ahead VerifiableInference Counted
open scoped ENNReal Classical
variable (J : Ring)
/-- The tags of all kits' one-time programs, and the bytes of a kit under them. -/
abbrev Tags : Type := Fin J.n × Bool → Bytes
variable {J} (t : J.Tags)
abbrev bytesAt (i) : (J.site i).rooms.Seal := (J.site i).rooms.own.stamped fun guard => t (i, guard)
abbrev namesAt (i) := (J.site i).rooms.namesTagged (bytesAt t i)
abbrev fleetAt : Fleet p128 := J.taggedFleet.named (namesAt t)
abbrev proversAt (i) : J.TaggedParts i := (((J.staff i).tagged.best.named (namesAt t i)).node (J.staff i).links (J.staff i).someTagged (J.staff i).blank (2 ^ 26) (J.site i).budget).parts
variable (x : J.circle.Secrets)
/-- Roots, twins and bonds on the first copies of these provers. -/
def filesOf (provers : ∀ i, J.TaggedParts i) (E : ∀ e, Ridden p128 Unit (J.circle.wheel.Drawn (J.ties.memberOf e))) : (∀ i, J.circle.wheel.Drawn i × Salts) → RandomizedOracleAlgorithm J.circle.Files :=
  strapFiles (R := fun i => J.circle.wheel.Drawn i × Salts) J.ties.memberOf J.ties.rootOf J.ties.maker (fun e => (J.ties.tie e).cut) (fun e => (E e).via Prod.fst) fun i => ((provers i).node (J.site i).budget).sides (x.own i)
/-- The simulator's program under these tags, with these files at the start, and its own roots, twins and bonds. -/
def programAt (more : (∀ i, J.circle.wheel.Drawn i × Salts) → RandomizedOracleAlgorithm J.circle.Files) := Compiler.Joint.program ((fleetAt t).sites x.own) ((fleetAt t).firsts x.own) more
def ownFiles := filesOf x (proversAt t) fun e => (J.circle.tie e).free.only ((J.circle.tie e).secret (x.tied e))
variable {x} in
def Rules.proversAt (rules : Rules x) (i) : J.TaggedParts i := let P := (J.site i).provider.toStaff; (((rules.routine i).tagged.best.named (namesAt t i)).node P.links P.someTagged (x.own i) (2 ^ 26) (J.site i).budget).parts
namespace Once
open _root_.KL.Final.Joined Ring.Proof
abbrev sites (blank : ∀ i, (J.site i).member.Secrets) := (fleetAt t).narrowed blank x.own fun i => (J.staff i).tagged.Fits (x.own i)
abbrev wheel (J : Ring) : Wheel := { J.circle.wheel with Mode i := J.Tagged i }
variable {x} (formed : J.Formed)
theorem framed : J.taggedFleet.Framed (namesAt t) := fun i => fun | false => congrArg (·.2.2.2) (J.alike i false).2.1 | true => congrArg (·.2.2.2) (J.alike i true).2.1
theorem files_eq (P) (held : ∀ e, (J.circle.tie e).bound.Hands) : filesOf x P (fun e => (J.circle.tie e).bound.wide.only (held e)) = ((wheel J).star P (J.circle.tie · |>.bound.wide) held).files ((wheel J).hands _ _ _ x.own held) := rfl
theorem apart {blank} (room : ∀ e i, (J.site i).member.Apart (J.ties.tie e).root.papers.describe) (e y) (b : ∃ d, y = chainInput Ride.zeros "batch" ((J.ties.tie e).root.papers.describe ++ d)) :
    ¬ Compiler.Joint.First ((fleetAt t).sites blank).toKits y := by
  obtain ⟨d, rfl⟩ := b
  have fit : ∀ a ∈ ["batch", "link", "link2", "weights", "safeguard", "sample", "sample2"], Ride.Fit a := by simp [Ride.Fit]; decide
  have front (s : PublicFiles) (b : Seal) (m) : ((s.names b).describe m).take b.batch.length = b.batch := by obtain ⟨_, _, _ | _⟩ := s; exacts [List.take_length, List.take_left' rfl]
  refine fun f => (Fleet.first_form _ f).elim (fun ⟨i, ⟨r, m, u⟩, d', v⟩ => (room e i r).ne d (u.1 ++ ((((J.site i).rooms.setup r).names ((bytesAt t i).at r)).describe m).drop ((bytesAt t i).at r).batch.length ++ d') ((clash v).2.trans ?_)) fun ⟨_, m, _, u⟩ => ?_
  · exact (congrArg (· ++ u.1 ++ _ ++ d') (front ((J.site i).rooms.setup r) ((bytesAt t i).at r) m)).trans (by simp only [List.append_assoc]; rfl)
  obtain rfl := (Ride.chainInput_inj Ride.length_zeros Ride.length_zeros (fit _ (.head _)) (fit _ (.tail _ m)) u).2.1; simp at m
set_option maxHeartbeats 800000 in
/-- Routines act as tables. -/
theorem adopted (rules : Rules x) : @Eq (∀ i, J.TaggedParts i) (fun i => pinned (rules.proversAt t i) (x.own i)) fun i => pinned (proversAt (J := J.taking (adopting rules)) t i) (x.own i) := funext fun i => by
  let P := (J.site i).provider
  have k := P.toStaff.tagged.pinned_named (namesAt t i) (x.own i) (x.own i) (P.taking (adopting rules i)).blank P.links P.toStaff.someTagged (2 ^ 26) (J.site i).budget (rules.routine i).tables P.tables fun s m => (rules.routine i).fill s ⟨m.1, m.2.1⟩
  exact cast (by computes) k
theorem pins (P more E) : taggedBesides x P more = taggedBesides x (fun i => pinned (P i) (x.own i)) more ∧ filesOf x P E = filesOf x (fun i => pinned (P i) (x.own i)) E := ⟨rfl, rfl⟩
include formed
theorem ready : (fleetAt t).Ready := (Keyed.ready formed).named (framed t)
theorem masters (blank) : ((fleetAt t).sites blank).masters = J.draw := (Fleet.masters_named (Keyed.ready formed) (framed t) blank).trans (Keyed.masters formed blank)
set_option maxHeartbeats 800000 in
theorem besides_eq (blank more) : taggedBesides x (proversAt t) more = Compiler.Joint.service (sites t x blank) more x.own := by
  unfold taggedBesides; rw [← masters t formed blank]; computes
theorem nodes {blank : ∀ i, (J.site i).member.Secrets} (renews : J.circle.Renews) (idle : ∀ i m, (J.staff i).troupe.Fits (blank i) m []) (i) :
    ∃ bounds opens, Nonempty (((sites t x blank).node i).Good bounds ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ opens (2 ^ 53 + 2 ^ 48)) :=
  let ⟨_, q, u⟩ := Rooms.Proof.steady (J.staff i); let r := Final.Keyed.Proof.steady (formed i) (J.staff i); let C := (J.staff i).tagged.best; let N := namesAt t i; have e := (Troupe.same_named (C := C) N).1
  ⟨_, _, (r.1.named (C := C) N).nodeGood (C := C.named N) (trees := 2 ^ 26) (budget := (J.site i).budget) (first := (J.staff i).someTagged) (blank := blank i) (V := (· = x.own i)) (admits := (J.staff i).tagged.Fits (x.own i)) (r.2.namedLink (C := C) N) (PairLinks.passes_named _ _ q)
    (by rintro y m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [(congrFun₃ e ..).mpr a.met, (congrFun₃ e ..).mpr ((Final.Keyed.Proof.fits (formed i) (J.staff i) ..).2 (idle i _)).met]) (by norm_num) (((Final.Proof.facts ((J.site i).rooms.setup 0)).2.1).some)
    (Rooms.Proof.work ((J.site i).provider.taking (J.tables i))) (Nat.add_comm ..).le u ⟨le_rfl, le_rfl⟩ (renews i).1⟩
set_option maxHeartbeats 800000 in
/-- Each kit shows what it owes, under one ID for each master, and the start's files are as they begin. -/
theorem found [Lifetime] (k : Tied x) {more} {Q : Hash → J.taggedFace.Published → Prop} (q)
    (start : ∀ h, ((Service.all (I := Ride.Linked Unit ℕ) fun i => ((proversAt t i).node (J.site i).budget).service (x.own i)).also fun state => more fun i => (state.1 i).2.2.1).Begins h fun _ y => Q h y) :
    HoldsInEveryRun (taggedBesides x (proversAt t) more) (Keyed.tags x q) fun h view => ((∀ i, let S := J.staff i; let v := ServiceView.only (I := Ride.Linked Unit ℕ) view.without i
      (SearchesFind h → (S.tagged.best.named (namesAt t i)).Shows S.links S.someTagged S.blank (fun _ => True) (2 ^ 26) (x.own i) (J.site i).budget h v) ∧ KL.Keyed.Lies v) ∧ OneId view.published) ∧ Q h view.published := by
  have begins h μ (d : μ ∈ (J.draw.run h).support) y m := Fleet.begins (F := fleetAt t) (fun i => (J.staff i).blank) (ready t formed) (Fleet.Tied.named (F := J.taggedFleet) (Keyed.tied k)) h μ (masters t formed _ ▸ d) y m
  refine holds_also (Q := fun h _ y => Q h y) (Kits.holds_after (I := Ride.Linked Unit ℕ) (M := fun i => Option (J.Tagged i)) (s := fun i => ((proversAt t i).node (J.site i).budget).service (x.own i)) (draw := J.draw) (Q := fun y => OneId (y, default))
    (holds_together (I := Ride.Linked Unit ℕ) (M := fun i => Option (J.Tagged i)) fun i => (Rooms.Once.Proof.bare (formed i) (J.staff i) (bytesAt t i) _ (x.own i) _ _ _).1.both (Rooms.Once.Proof.lies _ _ _ _ _)) begins) fun h a m => start h a ?_
  obtain ⟨_, u, v⟩ := Ride.mem_bind m; obtain ⟨μ, d, u'⟩ := Ride.mem_bind u; obtain ⟨y, u₀, rfl⟩ := Ride.mem_map_run u'
  exact into_bind (into_bind (Kits.into_each (begins _ μ d y (Star.mem_each u₀)).1) ((PMF.mem_support_pure_iff ..).2 rfl)) v
/-- It asks neither for samples nor for IDs of indexes, and asks little, if its further files do the same. -/
theorem meek (renews : J.circle.Renews) (few : J.n ≤ 16) {more} (shy : ∀ h ok, Shy h ok → ∀ r, Star.Avoids h ok (more r)) (files : ∀ r, (more r).QueryBound (2 ^ 60)) : let s := taggedBesides x (proversAt t) more
    Timid s ∧ s.AsksAtMost (2 ^ 61) (2 ^ 53 + 2 ^ 48) 0 ∧ s.start.QueryBound (2 ^ 61) ∧ ∀ σ, (∀ m l, (s.batch σ m l).QueryBound (2 ^ 55)) ∧ ∀ i y, (s.part σ i y).QueryBound 0 := by
  let T := sites t x fun i => (J.staff i).blank
  have node := nodes t (x := x) formed renews fun i => Rooms.Proof.idle (J.staff i)
  have asks := (Compiler.Joint.service_asks (S := T) (x := x.own) files fun i => let ⟨_, _, g⟩ := node i; ⟨_, _, _, _, _, g⟩).imp fun _ u => And.intro (Ride.qb_mono _ u.1 (show J.n * _ + _ ≤ 2 ^ 61 by omega)) u.2
  have most i : ∃ V g b z o, z.slots ≤ 2 ^ 24 ∧ Nonempty (((T.node i).narrow V g).Good b z o (2 ^ 53 + 2 ^ 48)) := let ⟨_, _, k⟩ := node i; ⟨_, _, _, _, _, le_rfl, k⟩
  dsimp only; rw [besides_eq t formed]
  exact ⟨timid_sites (S := T) (fun i => let ⟨_, _, ⟨g⟩⟩ := node i; Troupe.shaped g) shy _, asks, asks.choose_spec.1, fun σ => (Compiler.Joint.turn_asks (S := T) (more := more) (sizes := ⟨0, 0, 0, _, 0, 0⟩)
    most σ).imp_left fun u _ _ => Ride.qb_mono _ (u _ _) (by norm_num)⟩
set_option maxHeartbeats 800000 in
theorem filesMeek (hands : Hands x) (room : J.HasRoom) : let more := filesOf x (proversAt t) fun e => (J.circle.tie e).bound.wide.only (hands.held e)
    (∀ h ok, Shy h ok → ∀ r, Star.Avoids h ok (more r)) ∧ ∀ r, (more r).QueryBound (2 ^ 60) := by
  let T := sites t x fun i => (J.staff i).blank
  have node := nodes t (x := x) formed (fun i => (room.renews i).1) fun i => Rooms.Proof.idle (J.staff i)
  let C := J.circle; let U := (wheel J).star (proversAt t) (C.tie · |>.bound.wide) hands.held; let z := (wheel J).hands (proversAt t) (C.tie · |>.bound.wide) hands.held x.own hands.held
  let S := Compiler.Joint.onSites T U C.memberOf
  have most := room.roots.few
  have m : J.ties.m ≤ 32 := (by simpa using Fintype.card_le_of_surjective _ fun j => ⟨_, J.ties.makes j⟩ : J.ties.m ≤ J.ties.k).trans most.2
  dsimp only; rw [files_eq, show U.files z = S.files ⟨x.own, z.y, z.data⟩ from rfl]
  have shaped i : Compiler.Joint.Shaped (T.node i) := let ⟨_, _, ⟨g⟩⟩ := node i; Troupe.shaped g
  exact ⟨fun h ok u r => u.roots (T := S) shaped (fun j => (Ridden.formed (C.tie (C.maker j)).bound.each).1 _) (fun e => (Ridden.formed (C.tie e).bound.each).2 (hands.held e, fun _ _ => 0, fun _ _ => 0)) _ _,
    fun r => QueryBound.mono' _ (show J.n * (2 ^ 53 + 2 ^ 48) + (J.ties.m * (2 ^ 53 + 2 ^ 48 + 2) + J.ties.k * (2 * (2 ^ 53 + 2 ^ 48) + 7)) ≤ _ by omega)
    (Star.files_few (S := S) (fun i => FewAlg.queryBound ((node i).choose_spec.choose_spec.some.turn.2 _ _).1.2) (fun j => ⟨_, _, ⟨Ridden.stockGood (C.tie (C.maker j)).bound.each _⟩⟩)
      fun e _ _ _ _ => Ridden.few_made (C.tie e).bound.each ((C.tie e).bound.facts.2.2.2.1.trans (Nat.le_add_right ..)) (hands.held e, fun _ _ => 0, fun _ _ => 0) _ _ _ _)⟩
variable {other : J.Other} {x : (J.runBy other).circle.Secrets} {standIn : J.circle.Secrets}
set_option maxHeartbeats 1600000 in
theorem across [Lifetime] (hands : Hands x) (room : J.HasRoom) (quiet : standIn.Quiet) (k' : Tied standIn) (k : Tied x) (q) (le : q ≤ Lifetime.turns * 2 ^ 56) : let T := sites (J := J.runBy other) t x standIn.own
    Star.Below (I := J.taggedFace) (Compiler.Joint.service T (filesOf x (proversAt (J := J.runBy other) t) fun e => ((J.runBy other).circle.tie e).bound.wide.only (hands.held e)) x.own).world
      (Star.Program.world (I := J.taggedFace) (programAt t standIn (ownFiles t standIn)) (leakOfAll fun i => (T.node i).tells (x.own i)))
      (.all (fun i => (T.node i).takes) Lifetime.turns q (2 ^ 64)) (J.copies * Lifetime.turns / 2 ^ (if q ≤ Lifetime.turns * 2 ^ 50 then 156 else 154) + Lifetime.turns / 2 ^ 157) := by
  let K := J.runBy other; let P i := (J.site i).provider.taking (J.tables i); let C := J.circle; let F := fleetAt t; let G := fleetAt (J := K) t
  let B := F.duo (fun i => (G.C i).W) (fun i => (G.C i).tables) (fun i => (G.C i).verdict) x.own standIn.own
  choose places shows wide some fit using room.roots.members
  obtain ⟨-, -, m, -⟩ := alone standIn room quiet
  have idle i (m : J.Tagged i) := (Final.Keyed.Proof.fits (formed i) (J.staff i) (standIn.own i) m.1 m.2.1 m.2.2 []).2 (Rooms.Proof.fitted (J.staff i) _ _ [] (quiet i _) (Keyed.nothing _))
  have size i : _ ≤ J.size := Finset.le_sup (Finset.mem_univ i)
  replace size i : ∀ c, ((F.C i).S.plansOf (F.C i).H c).size ≤ J.size := fun | false => (le_max_left ..).trans (size i) | true => (le_max_right ..).trans (size i)
  let E (b : Bool) e : Ridden p128 Unit ((F.C (C.memberOf e)).S.Both (F.C _).H × Salts) := bif b then ((K.circle.tie e).bound.wide.only (hands.held e)).via Prod.fst else (C.tie e).fixed (standIn.tied e) Prod.fst
  have front e : (E false e).front = C.guard e := (freeFacts (C.tie e)).1
  have opens e : (E false e).H.opens = (C.tie e).places := (freeFacts (C.tie e)).2.2.2.2.2.1
  have e i := Fleet.same_named (F := J.taggedFleet) (y := namesAt t) i
  have key := Fleet.Bands.ringed (B := B) (y := fun _ => true) (admits := fun i => (K.staff i).tagged.Fits (x.own i)) G.first standIn.own
    (Fleet.duo_ready (F := F) (first := G.first) (ready t formed) (ready (J := K) t formed)) (Fleet.Tied.named (F := K.taggedFleet) (Keyed.tied (J := K) k)) (Fleet.Tied.named (F := J.taggedFleet) (Keyed.tied k')) size
    (fun j => by simp only [F, (e _).1, Fleet.stamp_named]; exact (room.tails j).trans_eq (congrArg Stamp.reach (Beside.Proof.stamp _ (J.tables _) _)).symm)
    (fun i => by rintro _ m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [(congrFun₃ (Troupe.same_named (C := (K.staff i).tagged.best) (namesAt t i)).1 ..).mpr a.met, (congrFun₃ (Troupe.same_named (C := (J.staff i).tagged.best) (namesAt t i)).1 ..).mpr (idle i m).met])
    (fun i r c => (e i).2.2 r c ▸ show effort (((P i).troupe.best.room r).online c) ≤ _ from le_trans (by cases c <;> omega) (Rooms.Proof.work (P i) r))
    (fun i => ⟨(room.renews i).1.2.2, (room.renews i).2⟩) (fun | i, false => room.spares i false | i, true => room.spares i true) wide (fun _ => rfl) ⟨⟨room.roots.few.1, room.few⟩, m, room.roots.few.2⟩
    C.memberOf C.rootOf C.maker (fun e => (C.tie e).cut) some (E := E) (fun e => (C.tie e).pairBy (standIn.tied e) (hands.held e) Prod.fst)
    (fun e => ⟨_, _, by
      rw [front]
      exact fun | true => ⟨((K.circle.tie e).bound.each (hands.held e)).imp fun _ u => u.via _ fun _ _ _ _ _ => id, fun d _ => (K.circle.tie e).bound.carried (K.circle.tie _).bound (C.same e).2 _ _ (hands.same e) d⟩ | false => strap (C.tie e) _ (C.same e).2 _ _ (congrArg standIn.rows (C.makes _).symm) _ _ fun _ _ _ _ => id⟩)
    (fun e => ⟨⟨(freeFacts (C.tie e)).2.1, (freeFacts (C.tie e)).2.2.1⟩, fun u => ⟨fun c => shapes _ _ (C.same e).2 ((C.tie e).blank, u.2.1) c,
      fun y b => ⟨apart t room.roots.apart e y ((freeFacts (J.ties.tie e)).2.2.2.2.1 ▸ b), (Ring.Proof.apart (standIn := standIn) room.roots e y b).2⟩⟩⟩)
    (fun j => by simp only [opens]; exact (room.roots.roots j).trans_eq (freeFacts _).2.2.2.2.2.2.symm) (fun i g => le_of_eq_of_le (Finset.sum_congr (Finset.ext fun e => by simp only [Finset.mem_filter, front]; rfl) fun e _ => opens e) (fit i g)) q le le_rfl
  exact cast (by computes) key
end Once
end KL.Final.Ring
