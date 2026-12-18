-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalAgain.lean: lemmas in the older game of a service (KL/FinalOlder). 4 and 5 under roots and all keys, with further table records of one first table and further commit proofs on a first copy. Seal here is a table record, not an index's seal. Built only: no real run is an instance.
No program checks the premises: a pad on each first table and copy, places summed by tree with tries, equal codes and rows under both descriptions, that a commit proof begins with its own tree and opens no copy.
Not covered: records or kits begun later, a record without a kit or under the same description, faulty tries, a count that follows faults, judges, first programs in order. Which kits share a tree, and the count, show. After KL/FinalRingOnce. -/
import KL.FinalRingOnce
import KL.AgainBands
import KL.FinalAgainHeld
noncomputable section
namespace KL.Final.Ring
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Ahead VerifiableInference Counted
open RandomizedOracleAlgorithm (each)
open scoped ENNReal Classical
variable (J : Ring)
abbrev halfOf (j) := (J.site (J.owner j).1).half (J.owner j).2
/-- **Seals and tries.** Each master of the ring is a seal on a tree, which is named by one of its seals. Seals on one tree share code, rows and tails, and have other frames. The first copies of a kit are tied so many times more. -/
structure Again where
  tree : Fin J.masters → Fin J.masters
  tries : Fin J.n → ℕ
  same : ∀ j, let a := J.halfOf j; let b := J.halfOf (tree j); tree (tree j) = tree j ∧ (J.owner j).2 = (J.owner (tree j)).2 ∧ (a.code, a.rows, a.tail) = (b.code, b.rows, b.tail) ∧
    ((J.owner j).2 → (J.site (J.owner j).1).papers.index.onWord = (J.site (J.owner (tree j)).1).papers.index.onWord)
  frames : ∀ i j, tree i = tree j → (J.halfOf i).frame = (J.halfOf j).frame → i = j
namespace Again
variable {J} (G : J.Again)
def runBy (other : J.Other) : (J.runBy other).Again := ⟨G.tree, G.tries, G.same, G.frames⟩
/-- Copies and further tries. -/
def ties : ℕ := J.copies + ∑ i, G.tries i
/-- The places of a tree that a kit's first proof, further tries and renewals open. -/
def points (i : Fin J.n) (guard : Bool) : ℕ := (J.site i).points guard + G.tries i * asked (((J.site i).papers.pair.side guard).offline false).moves given
/-- Beside Ring.HasRoom: a tree's coins cover the places of all proofs on it, its pad two entries for each seal, and a copy's pad the answers of all tries. -/
structure HasRoom : Prop where
  ring : J.HasRoom
  few : G.ties ≤ 2 ^ 16 ∧ ∀ i, G.tries i ≤ 16
  tails : ∀ j, let half := J.halfOf j; ∑ i, ∑ guard with G.tree (J.master i guard) = j, G.points i guard ≤ half.code.skip ∧ 2 * (Finset.univ.filter (G.tree · = j)).card + half.code.skip ≤ half.tail
  pads : ∀ i, G.tries i = 0 ∨ ∀ guard, let plans := (J.site i).provider.plans 0; ((J.site i).papers.pair.side guard).Tries (bif guard then plans.guard else plans.model).1.view (G.tries i)
abbrev Files : Type := ∀ i, Fin (G.tries i) → List ProofFiles
abbrev taggedFace : Interface := ((Ride.Linked Unit ℕ).all fun i => Option (J.Tagged i)).also (J.circle.Files × G.Files)
variable (x : J.circle.Secrets) (provers : ∀ i, J.TaggedParts i)
/-- **A further try** keeps tails and salts of masters and copies, and draws all else anew. -/
def further (kept : ∀ i, J.circle.wheel.Drawn i × Salts) : RandomizedOracleAlgorithm G.Files := each fun i => each fun _ => let node := (provers i).node (J.site i).budget
  (Kits.outset node (x.own i) fun drawn => ((graft (kept i).1.1 drawn.1.1, graft (kept i).1.2 drawn.1.2), Compiler.Again.grafted (kept i).2 drawn.2)).bind fun y => .done y.2.1
variable (roots : (∀ i, J.circle.wheel.Drawn i × Salts) → RandomizedOracleAlgorithm J.circle.Files)
def files (kept : ∀ i, J.circle.wheel.Drawn i × Salts) : RandomizedOracleAlgorithm (J.circle.Files × G.Files) := (G.further x provers kept).bind fun tries => (roots kept).bind fun made => .done (made, tries)
/-- As Ring.taggedBesides, on the trees, with the further tries at the start. -/
def tagged : Service G.taggedFace := let node i := (provers i).node (J.site i).budget
  (Kits.together (I := Ride.Linked Unit ℕ) J.draw (fun i => (node i).service (x.own i))
    fun i drawn => Kits.outset (node i) (x.own i) ((J.site i).provider.troupe.written J.size (drawn ∘ G.tree ∘ J.master i))).also fun state => G.files x provers roots fun i => (state.1 i).2.2.1
abbrev Published : Type := J.circle.interface.Published × G.Files
/-- As Ring.stamping. The files of a further try get the openings of the one-time indexes too. -/
def stamping (made : J.Made) : Recast G.taggedFace J.circle.interface.Mode G.Published J.keyedInterfaceAsRun.BatchFile :=
  let R := Ring.stamping made
  { Known := R.Known × G.Files, shows p k := (R.shows (p.1, p.2.1) k.1, k.2), mode k := R.mode k.1, back := R.back, back_mode k := R.back_mode k.1, file k := R.file k.1, part := R.part
    start c p := do pure (← R.start c (p.1, p.2.1), ← .each fun i => .each fun t => let files := (p.2.2 i t).headD CodeToy.Argument.noFiles
      do pure [newly (← (J.site i).rooms.outer.paste (made i) ((p.1 i).1, files.safeguardCommitment) (files.weights, files.safeguardWeights)) files]) }
abbrev interfaceAsRun : Interface := { J.keyedInterfaceAsRun with Published := G.Published × (Fin J.n → Bool → Tag × Bytes) }
abbrev interface : Interface := naming G.interfaceAsRun
def adding : Recast (G.taggedFace.also J.Made) J.circle.interface.Mode G.interfaceAsRun.Published J.keyedInterfaceAsRun.BatchFile :=
  Recast.behind G.stamping _ Beside.keyedPart (fun made => back made) fun made published => (published, fun i => stampsOf (made i))
def across (tagged : J.Tags → Service G.taggedFace) : Service G.interface := routed (I := G.interfaceAsRun) (Circle.route x)
  (Service.grading (I := G.interfaceAsRun) ((Service.after J.making.asExperimentStep fun made => tagged (tagsOf made)).recast G.adding :) (Proof.labels x))
variable {x} (rules : Rules x)
def unruled : Service G.interface := G.across x fun t => G.tagged x (rules.proversAt t) (rules.filesAt t)
/-- **The service**, as Rules.onceService. -/
def service : Service G.interface := (G.unruled rules).underRule endRule
def drawnBy {count} (rules : Fin (count + 1) → Rules x) (keys : Option (KeyPlan G.interface.Call)) : Service G.interface := Service.underRule endRule <| fromKeys keys <| drawnService fun c => G.unruled (rules c)
/-- Seals on one tree hold the same rows. -/
def Tied (rows : Fin J.n → Bool → List Bytes → List ℕ → ZMod p128) : Prop := ∀ j, rows (J.owner j).1 (J.owner j).2 = rows (J.owner (G.tree j)).1 (J.owner j).2
def _root_.KL.Final.Ring.Rules.held (rules : Rules x) (i) (guard : Bool) (string : List Bytes) := bif guard then ((rules.routine i).tables.load string (x.own i)).2.1 else (x.own i).1.1
variable (x)
def _root_.KL.Final.Ring.rowsHeld (i) (guard : Bool) (string : List Bytes) := bif guard then ((J.tables i).1.1.load string (x.own i)).2.1 else (x.own i).1.1
def fleet (t : J.Tags) : Fleet p128 := { fleetAt t with base i guard := G.tree (J.master i guard) }
def program (t : J.Tags) : Star.Program G.taggedFace (Option (List Bool × List ℕ)) (Option (List ℕ)) := Compiler.Joint.program ((G.fleet t).sites x.own) ((G.fleet t).firsts x.own) (G.files x (proversAt t) (ownFiles t x))
/-- **The simulator** seals and tries as the service does, at these stand-in secrets. -/
def simulator : ServiceSimulator G.interface (J.circle.interface.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  routedSimulator (I := G.interfaceAsRun) (ServiceSimulator.grading (I := G.interfaceAsRun)
    (G.adding.simulator (J.indexes.simulator (I := G.taggedFace) Function.curry fun t => (G.program x t).simulator.extend (Star.same _).remembering)) Member.classes)
/-- As OnceServed: one ID for each seal. -/
def Served (hash : Hash) (view : ServiceView G.interface) : Prop := OnceServed x hash { view with published := (view.published.1.1, view.published.2) }
def error [Lifetime] : ℝ≥0∞ := (G.ties + 1) * Lifetime.turns / 2 ^ 156
namespace Proof
open _root_.KL.Final.Joined Ring.Proof Ring.Keyed Ring.Once
variable {x} {X : Type}
/-- As tagged, with any further files. -/
def taggedWith (x : J.circle.Secrets) (provers : ∀ i, J.TaggedParts i) (more : (∀ i, J.circle.wheel.Drawn i × Salts) → RandomizedOracleAlgorithm X) : Service (((Ride.Linked Unit ℕ).all fun i => Option (J.Tagged i)).also X) := let node i := (provers i).node (J.site i).budget
  (Kits.together (I := Ride.Linked Unit ℕ) J.draw (fun i => (node i).service (x.own i))
    fun i drawn => Kits.outset (node i) (x.own i) ((J.site i).provider.troupe.written J.size (drawn ∘ G.tree ∘ J.master i))).also fun state => more fun i => (state.1 i).2.2.1
abbrev sitesOn (t : J.Tags) (x : J.circle.Secrets) (blank : ∀ i, (J.site i).member.Secrets) := ((fleetAt t).onTrees G.tree).narrowed blank x.own fun i => (J.staff i).tagged.Fits (x.own i)
theorem pinned_eq (P more) : G.tagged x P more = G.tagged x (fun i => pinned (P i) (x.own i)) more := rfl
theorem adopted_eq (rules : Rules x) (t more) : G.tagged x (rules.proversAt t) more = tagged (J := J.taking (adopting rules)) ⟨G.tree, G.tries, G.same, G.frames⟩ (x.taking _) (proversAt t) more :=
  (pinned_eq G ..).trans ((congrArg (G.tagged x · more) (adopted t rules)).trans (pinned_eq (J := J.taking (adopting rules)) ⟨G.tree, G.tries, G.same, G.frames⟩ (x := x.taking _) ..).symm)
abbrev bare (u : ServiceView G.taggedFace) : ServiceView J.taggedFace := { u with published := (u.published.1, u.published.2.1) }
section
variable (t : J.Tags) (formed : J.Formed)
theorem stamp (j) : (fleetAt t).stampOf j = let h := J.halfOf j; ⟨h.code.n, h.code.len, h.rows, h.tail, h.frame, clip [2 ^ 35 - 1] fun l => KL.Word.point (l.headD 0), h.code.skip⟩ :=
  (show ∀ i c, ((fleetAt t).C i).stamp c = let h := (J.site i).half c; ⟨h.code.n, h.code.len, h.rows, h.tail, h.frame, clip [2 ^ 35 - 1] fun l => KL.Word.point (l.headD 0), h.code.skip⟩ from fun _ c => by cases c <;> rfl) _ _
theorem trees : (fleetAt t).Trees G.tree := ⟨fun j => ⟨(G.same j).1, (G.same j).2.1, by have := (G.same j).2.2.1; simp only [Prod.mk.injEq] at this; erw [stamp, stamp]; simp only [this], fun g => (congrArg Index.pieces ((G.same j).2.2.2 g) :)⟩,
  fun i j u v => G.frames i j u (by erw [stamp, stamp] at v; exact v)⟩
theorem on (g : G.Tied (rowsHeld x)) (j s) : let o := J.owner j; ((fleetAt t).C o.1).rows o.2 (x.own _) s = ((fleetAt t).C (J.owner (G.tree j)).1).rows o.2 (x.own _) s := by
  have := congrFun (g j) s; revert this; dsimp only; cases (J.owner j).2 <;> exact id
variable {G} in
theorem tails (room : G.HasRoom) (j) : let F := fleetAt t; ∑ i, ∑ c with G.tree (F.base i c) = j, ((G.tries i + 1) * (F.C i).points false c + (F.budget i).links * ((0 + 1) * (F.C i).points true c)) ≤ (F.stampOf j).skip ∧
    2 * (Finset.univ.filter (G.tree · = j)).card + (F.stampOf j).skip ≤ (F.stampOf j).tail := by
  dsimp only; rw [stamp]
  refine (room.tails j).imp_left (le_of_eq_of_le (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_))
  simp only [(Fleet.same_named (F := J.taggedFleet) (y := namesAt t) _).1]; unfold points Site.points; rw [Nat.zero_add, Nat.one_mul, Nat.add_mul, Nat.one_mul, Nat.add_comm (_ * _), Nat.add_right_comm]; rfl
include formed
set_option maxHeartbeats 800000 in
theorem with_eq (blank) (more : _ → RandomizedOracleAlgorithm X) : taggedWith G x (proversAt t) more = Compiler.Joint.service (sitesOn G t x blank) more x.own := by
  unfold taggedWith; rw [← Once.masters t formed blank]; computes
set_option maxHeartbeats 800000 in
theorem foundWith [Lifetime] (k : Ring.Tied x) {more : _ → RandomizedOracleAlgorithm X} {Q : Hash → _ × X → Prop} (q)
    (start : ∀ h, ((Service.all (I := Ride.Linked Unit ℕ) fun i => ((proversAt t i).node (J.site i).budget).service (x.own i)).also fun state => more fun i => (state.1 i).2.2.1).Begins h fun _ y => Q h y) :
    HoldsInEveryRun (taggedWith G x (proversAt t) more) (Keyed.tags x q) fun h view => ((∀ i, let S := J.staff i; let v := ServiceView.only (I := Ride.Linked Unit ℕ) view.without i
      (SearchesFind h → (S.tagged.best.named (namesAt t i)).Shows S.links S.someTagged S.blank (fun _ => True) (2 ^ 26) (x.own i) (J.site i).budget h v) ∧ KL.Keyed.Lies v) ∧ OneId (view.published.1, default)) ∧ Q h view.published := by
  have trees h μ (d : μ ∈ (J.draw.run h).support) : μ ∘ G.tree ∈ (J.draw.run h).support := Kits.into_each fun j => by
    have := Star.mem_each d (G.tree j); rwa [← show (J.halfOf j).code = (J.halfOf (G.tree j)).code from congrArg (·.1) (G.same j).2.2.1] at this
  have begins h μ (d : μ ∈ (J.draw.run h).support) y m := Fleet.begins (F := fleetAt t) (fun i => (J.staff i).blank) (Once.ready t formed) (Fleet.Tied.named (F := J.taggedFleet) (Keyed.tied k)) h (μ ∘ G.tree) (Once.masters t formed _ ▸ trees h μ d) y m
  refine holds_also (Q := fun h _ y => Q h y) (Kits.holds_after (I := Ride.Linked Unit ℕ) (M := fun i => Option (J.Tagged i)) (s := fun i => ((proversAt t i).node (J.site i).budget).service (x.own i)) (draw := J.draw) (Q := fun y => OneId (y, default))
    (holds_together (I := Ride.Linked Unit ℕ) (M := fun i => Option (J.Tagged i)) fun i => (Rooms.Once.Proof.bare (formed i) (J.staff i) (bytesAt t i) _ (x.own i) _ _ _).1.both (Rooms.Once.Proof.lies _ _ _ _ _)) begins) fun h a m => start h a ?_
  obtain ⟨_, u, v⟩ := Ride.mem_bind m; obtain ⟨μ, d, u'⟩ := Ride.mem_bind u; obtain ⟨y, u₀, rfl⟩ := Ride.mem_map_run u'
  exact into_bind (into_bind (Kits.into_each (begins _ μ d y (Star.mem_each u₀)).1) ((PMF.mem_support_pure_iff ..).2 rfl)) v
omit formed in
theorem begins {I : Interface} {s : Service I} {Y h Q} {a : s.State → RandomizedOracleAlgorithm Y} {b : s.State → RandomizedOracleAlgorithm X} (k : (s.also b).Begins h Q) :
    (s.also fun σ => (a σ).bind fun y => (b σ).bind fun z => .done (z, y)).Begins h fun c y => Q c (y.1, y.2.1) := fun _ m => by
  obtain ⟨_, u, v⟩ := Ride.mem_bind m; obtain ⟨_, v', rfl⟩ := Ride.mem_map_run v; obtain ⟨_, -, w⟩ := Ride.mem_bind v'; obtain ⟨_, w', rfl⟩ := Ride.mem_map_run w
  exact k _ (into_bind u (into_bind w' ((PMF.mem_support_pure_iff ..).2 rfl)))
theorem found [Lifetime] (k : Ring.Tied x) (hands : Hands x) (q) : HoldsInEveryRun (G.tagged x (proversAt t) (filesOf x (proversAt t) fun e => (J.circle.tie e).bound.wide.only (hands.held e))) (Keyed.tags x q) fun h view => Once.Shows x t h (bare G view) :=
  have := foundWith G t formed k (more := G.files x (proversAt t) (filesOf x (proversAt t) fun e => (J.circle.tie e).bound.wide.only (hands.held e))) (Q := fun h y => ∀ hash, endRule.on hash = h → Held t h (y.1, y.2.1)) q
    fun h => cast (by computes) (begins (a := fun σ => G.further x (proversAt t) fun i => (σ.1 i).2.2.1) (pass t hands h))
  cast (by computes) this
theorem meek (renews : J.circle.Renews) (few : J.n ≤ 16) {more : _ → RandomizedOracleAlgorithm X} (shy : ∀ h ok, Shy h ok → ∀ r, Star.Avoids h ok (more r)) (files : ∀ r, (more r).QueryBound (2 ^ 62)) : let s := taggedWith G x (proversAt t) more
    Timid s ∧ s.AsksAtMost (2 ^ 63) (2 ^ 53 + 2 ^ 48) 0 ∧ s.start.QueryBound (2 ^ 63) ∧ ∀ σ, (∀ m l, (s.batch σ m l).QueryBound (2 ^ 55)) ∧ ∀ i y, (s.part σ i y).QueryBound 0 := by
  let T := sitesOn G t x fun i => (J.staff i).blank
  have node := nodes t (x := x) formed renews fun i => Rooms.Proof.idle (J.staff i)
  have asks := (Compiler.Joint.service_asks (S := T) (x := x.own) files fun i => let ⟨_, _, g⟩ := node i; ⟨_, _, _, _, _, g⟩).imp fun _ u => And.intro (Ride.qb_mono _ u.1 (show J.n * _ + _ ≤ 2 ^ 63 by omega)) u.2
  have most i : ∃ V g b z o, z.slots ≤ 2 ^ 24 ∧ Nonempty (((T.node i).narrow V g).Good b z o (2 ^ 53 + 2 ^ 48)) := let ⟨_, _, k⟩ := node i; ⟨_, _, _, _, _, le_rfl, k⟩
  dsimp only; rw [with_eq G t formed]
  exact ⟨timid_sites (S := T) (fun i => let ⟨_, _, ⟨g⟩⟩ := node i; Troupe.shaped g) shy _, asks, asks.choose_spec.1, fun σ => (Compiler.Joint.turn_asks (S := T) (more := more) (sizes := ⟨0, 0, 0, _, 0, 0⟩)
    most σ).imp_left fun u _ _ => Ride.qb_mono _ (u _ _) (by norm_num)⟩
omit formed in
theorem outsets {n} {N : Fin n → Star.Node ℕ} {tries : Fin n → ℕ} (few : n ≤ 16 ∧ ∀ i, tries i ≤ 16) (shaped : ∀ i, Compiler.Joint.Shaped (N i)) {z} (node : ∀ i, ∃ b o, Nonempty ((N i).Good b z o (2 ^ 53 + 2 ^ 48))) (x : ∀ i, (N i).Secrets)
    (w : ∀ i, (N i).T.Randomness → _) : let a (r : ∀ i, _) := each fun i => each fun _ : Fin (tries i) => (Kits.outset (N i) (x i) (w i (r i))).bind fun y => .done y.2.1
    (∀ h ok, Shy h ok → ∀ r, Star.Avoids h ok (a r)) ∧ ∀ r, (a r).QueryBound (3 * 2 ^ 60) := by
  have le {a b c : ℕ} (u : a ≤ 16) (v : 16 * b ≤ c) : a * b ≤ c := (Nat.mul_le_mul_right _ u).trans v
  refine ⟨fun h ok u r => Star.Avoids.each fun i => Star.Avoids.each fun _ => (u.outset (shaped i) ..).map _, fun r => Ride.qb_mono _ (Star.qb_each (c := 3 * 2 ^ 56) fun i =>
    Ride.qb_mono _ (Star.qb_each (c := 2 ^ 53 + 2 ^ 48) fun _ => ?_) (le (few.2 i) (by norm_num))) (le few.1 (by norm_num))⟩
  obtain ⟨_, _, ⟨g⟩⟩ := node i
  exact qb_done (Nat.zero_add (2 ^ 53 + 2 ^ 48) ▸ ManyProofsKit.qb_bind g.form.draws.1 fun _ => qb_done (FewAlg.queryBound (Q := Any) (Counted.step (m := DeterministicOracleAlgorithm) (g.turn.2 (x i) _).1.1 (fun _ _ => Counted.done trivial) le_rfl)) _) _
theorem furtherMeek (renews : J.circle.Renews) (few : J.n ≤ 16 ∧ ∀ i, G.tries i ≤ 16) : (∀ h ok, Shy h ok → ∀ r, Star.Avoids h ok (G.further x (proversAt t) r)) ∧ ∀ r, (G.further x (proversAt t) r).QueryBound (3 * 2 ^ 60) := by
  let T := Once.sites t x fun i => (J.staff i).blank
  have node := Once.nodes t (x := x) formed renews fun i => Rooms.Proof.idle (J.staff i)
  have shaped i : Compiler.Joint.Shaped (T.node i) := let ⟨_, _, ⟨g⟩⟩ := node i; Troupe.shaped g
  exact cast (by computes) (outsets (N := T.node) few shaped node x.own fun i => ((fleetAt t).C i).retried)
variable {G} {other : J.Other} {x : (J.runBy other).circle.Secrets} {standIn : J.circle.Secrets}
set_option maxHeartbeats 1600000 in
theorem near [Lifetime] (hands : Hands x) (room : G.HasRoom) (quiet : standIn.Quiet) (k' : Ring.Tied standIn ∧ G.Tied (rowsHeld standIn)) (k : Ring.Tied x ∧ (G.runBy other).Tied (rowsHeld x)) (q) (le : q ≤ Lifetime.turns * 2 ^ 50) : let T := sitesOn (G.runBy other) t x standIn.own
    Star.Below (I := G.taggedFace) (Compiler.Joint.service T ((G.runBy other).files x (proversAt t) (filesOf x (proversAt (J := J.runBy other) t) fun e => ((J.runBy other).circle.tie e).bound.wide.only (hands.held e))) x.own).world (Star.Program.world (I := G.taggedFace) (G.program standIn t) (leakOfAll fun i => (T.node i).tells (x.own i)))
      (.all (fun i => (T.node i).takes) Lifetime.turns q (2 ^ 64)) (G.ties * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157) := by
  let K := J.runBy other; let P i := (J.site i).provider.taking (J.tables i); let F := fleetAt t; let E := fleetAt (J := K) t
  let B := F.duo (fun i => (E.C i).W) (fun i => (E.C i).tables) (fun i => (E.C i).verdict) x.own standIn.own
  have idle i (m : J.Tagged i) := (Final.Keyed.Proof.fits (formed i) (J.staff i) (standIn.own i) m.1 m.2.1 m.2.2 []).2 (Rooms.Proof.fitted (J.staff i) _ _ [] (quiet i _) (Keyed.nothing _))
  have size i : _ ≤ J.size := Finset.le_sup (Finset.mem_univ i)
  replace size i : ∀ c, ((F.C i).S.plansOf (F.C i).H c).size ≤ J.size := fun | false => (le_max_left ..).trans (size i) | true => (le_max_right ..).trans (size i)
  have e i := Fleet.same_named (F := J.taggedFleet) (y := namesAt t) i
  have ties : ∑ i, (G.tries i + 1 + (J.site i).budget.links * (0 + 1)) = G.ties := by simp only [ties, copies, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by omega
  choose places shows wide some fit using room.ring.roots.members
  obtain ⟨-, -, m, -⟩ := alone standIn room.ring quiet
  let C := J.circle
  let A (b : Bool) e : Ridden p128 Unit ((F.C (C.memberOf e)).S.Both (F.C _).H × Salts) := bif b then ((K.circle.tie e).bound.wide.only (hands.held e)).via Prod.fst else (C.tie e).fixed (standIn.tied e) Prod.fst
  have front e : (A false e).front = C.guard e := (freeFacts (C.tie e)).1
  have opens e : (A false e).H.opens = (C.tie e).places := (freeFacts (C.tie e)).2.2.2.2.2.1
  have key := Fleet.Bands.ringedOn (fun i link => bif link then 0 else G.tries i) (B := B) (y := fun _ => true) (admits := fun i => (K.staff i).tagged.Fits (x.own i)) E.first standIn.own
    (Fleet.duo_ready (F := F) (first := E.first) (Once.ready t formed) (Once.ready (J := K) t formed)) (trees G t) (Fleet.Tied.named (F := K.taggedFleet) (Keyed.tied (J := K) k.1)) (Fleet.Tied.named (F := J.taggedFleet) (Keyed.tied k'.1)) (cast (by computes) (on (G.runBy other) t k.2)) (cast (by computes) (on G t k'.2)) size
    (cast (by computes) (tails t room))
    (fun i => by rintro _ m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [(congrFun₃ (Troupe.same_named (C := (K.staff i).tagged.best) (namesAt t i)).1 ..).mpr a.met, (congrFun₃ (Troupe.same_named (C := (J.staff i).tagged.best) (namesAt t i)).1 ..).mpr (idle i m).met])
    (fun i r c => (e i).2.2 r c ▸ show effort (((P i).troupe.best.room r).online c) ≤ _ from le_trans (by cases c <;> omega) (Rooms.Proof.work (P i) r))
    (fun i => ⟨(room.ring.renews i).1.2.2, (room.ring.renews i).2⟩) (fun | i, false => room.ring.spares i false | i, true => room.ring.spares i true) (fun i => ⟨(room.pads i).imp_right fun u => fun | false => cast (by computes) (u false) | true => cast (by computes) (u true), .inl rfl⟩) wide (fun _ => rfl) ⟨⟨room.ring.roots.few.1, ties.trans_le room.few.1⟩, m, room.ring.roots.few.2⟩
    C.memberOf C.rootOf C.maker (fun e => (C.tie e).cut) some (E := A) (fun e => (C.tie e).pairBy (standIn.tied e) (hands.held e) Prod.fst)
    (fun e => ⟨_, _, by
      rw [front]
      exact fun | true => ⟨((K.circle.tie e).bound.each (hands.held e)).imp fun _ u => u.via _ fun _ _ _ _ _ => id, fun d _ => (K.circle.tie e).bound.carried (K.circle.tie _).bound (C.same e).2 _ _ (hands.same e) d⟩ | false => strap (C.tie e) _ (C.same e).2 _ _ (congrArg standIn.rows (C.makes _).symm) _ _ fun _ _ _ _ => id⟩)
    (fun e => ⟨⟨(freeFacts (C.tie e)).2.1, (freeFacts (C.tie e)).2.2.1⟩, fun u => ⟨fun c => shapes _ _ (C.same e).2 ((C.tie e).blank, u.2.1) c,
      fun y b => ⟨Once.apart t room.ring.roots.apart e y ((freeFacts (J.ties.tie e)).2.2.2.2.1 ▸ b), (Ring.Proof.apart (standIn := standIn) room.ring.roots e y b).2⟩⟩⟩)
    (fun j => by simp only [opens]; exact (room.ring.roots.roots j).trans_eq (freeFacts _).2.2.2.2.2.2.symm) (fun i g => le_of_eq_of_le (Finset.sum_congr (Finset.ext fun e => by simp only [Finset.mem_filter, front]; rfl) fun e _ => opens e) (fit i g)) q le
  rw [← ties]
  exact cast (by computes) key
end
variable (formed : J.FormedOnce)
include formed
omit formed in
theorem addsUpTo (few : ∀ i, G.tries i ≤ 16) (made : J.Made) {a b c d} (once : (Ring.stamping made).Asks a b) (cheap : ∀ i cs files, (((J.site i).rooms.outer.stamp (made i)).paste cs files).asExperimentStep.QueryBound c) (le : a + J.n * (16 * c) ≤ d) : (G.stamping made).Asks d b := by
  have both {α β γ : Type} {a : DeterministicOracleAlgorithm α} {b : DeterministicOracleAlgorithm β} {m n} (g : α → β → γ) (u : a.asExperimentStep.QueryBound m) (v : b.asExperimentStep.QueryBound n) :
      (a >>= fun y => b >>= fun z => pure (g y z)).asExperimentStep.QueryBound (m + n) := Ride.qb_bind (fun _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ v) _ _ u
  exact ⟨fun _ p => Ride.qb_mono _ (both _ (once.1 _ _) (DeterministicOracleAlgorithm.each_asks (c := 16 * c) fun i => Ride.qb_mono _ (DeterministicOracleAlgorithm.each_asks fun _ =>
    Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (cheap ..)) (Nat.mul_le_mul_right _ (few i)))) le, fun k => once.2 k.1⟩
theorem adds (few : J.n ≤ 16 ∧ ∀ i, G.tries i ≤ 16) (made : J.Made) : (G.stamping made).Asks (2 ^ 59) (5 * 2 ^ 47 + 4) :=
  addsUpTo G few.2 made (Once.adds formed made) (fun i => (Rooms.cheap (formed.1 i)).2 (made i)) (by omega)
set_option maxHeartbeats 1600000 in
theorem served [Lifetime] (k : Ring.Tied x) (hands : Hands x) : HoldsInEveryRun (I := G.interface) (G.across x fun t => G.tagged x (proversAt t) (filesOf x (proversAt t) fun e => (J.circle.tie e).bound.wide.only (hands.held e))) J.circle.limits
    fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → G.Served x hash view := by
  have start made h c p : (((G.stamping made).start c p).evaluate h).1 = ((Ring.stamping made).start c (p.1, p.2.1)).evaluate h := by simp only [stamping, evaluate_bind, evaluate_pure]
  have added := Recast.holdsBehind (R := G.stamping) (same := fun made => back made) (kept := fun (made : J.Made) published => (published, fun i => stampsOf (made i))) (first := J.making.asExperimentStep) (limits := Keyed.tags x (2 ^ 64)) (admits := (Keyed.plain x).admits)
    (fun made k => keepsStamped formed _ made k.1) (fun _ => rfl) (G := fun y => TagsAt (tagsOf y)) (fun y h c p m => Eq.mp (congrArg (fun k => TagsAt (tagsOf y) h ((Ring.stamping y).mode k m)) (start y h c p).symm) (tagsAt y h c _ m)) fun y => found G (tagsOf y) (formed' formed) k hands _
  have := Routing.holds (I := G.interfaceAsRun) (route := Circle.route x) (admits := J.circle.limits.admits) (back := fun m => ⟨m.1, (J.site _).member.standsFor m.2⟩) (keeps x x)
    (HoldsInEveryRun.onRequests (I := G.interfaceAsRun) (change := (labels x).tag) added fun _ _ => id)
  refine fun run h view seen finds hash e => (this run h view seen).imp_left ?_
  rintro ⟨y, m, u, ⟨shows, tags⟩, v⟩
  subst e
  dsimp only; rw [show view.published.2 = fun i => stampsOf (y i) from congrArg (·.published.2) v]
  refine servedOf formed ((PMF.mem_support_pure_iff ..).1 (Ride.run_step .. ▸ m)) finds shows tags ((congrArg (fun a : ServiceView G.interfaceAsRun => ({ a with published := a.published.1.1 } : ServiceView J.keyedInterfaceAsRun)) v).trans ?_)
  simp only [Recast.view, ← start]; rfl
abbrev queries [Lifetime] : ℕ := 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 59 + 2 ^ 48
attribute [local irreducible] ZeroKnowledgeBy in
set_option maxHeartbeats 800000 in
theorem hidden [Lifetime] (renews : J.circle.Renews) (few : J.n ≤ 16 ∧ ∀ i, G.tries i ≤ 16) {blank ε} {more : J.Tags → (∀ i, J.circle.wheel.Drawn i × Salts) → RandomizedOracleAlgorithm (J.circle.Files × G.Files)}
    (meekly : ∀ t, (∀ h ok, Shy h ok → ∀ r, Star.Avoids h ok (more t r)) ∧ ∀ r, (more t r).QueryBound (2 ^ 62)) {Y : J.Tags → Star.Program G.taggedFace _ _}
    (near : ∀ t, let T := sitesOn G t x blank; Star.Below (I := G.taggedFace) (Compiler.Joint.service T (more t) x.own).world
      (Star.Program.world (I := G.taggedFace) (Y t) (leakOfAll fun i => (T.node i).tells (x.own i))) (.all (fun i => (T.node i).takes) Lifetime.turns queries (2 ^ 64)) ε) : let s := G.across x fun t => taggedWith G x (proversAt t) (more t)
    s.AsksAtMost (2 ^ 64) (2 ^ 54) 0 ∧ ZeroKnowledgeBy (I := G.interface) (routedSimulator (I := G.interfaceAsRun) (ServiceSimulator.grading (I := G.interfaceAsRun)
      (G.adding.simulator (J.indexes.simulator (I := G.taggedFace) Function.curry fun t => (Y t).simulator.extend (Star.same _).remembering)) Member.classes)) s (Circle.leak x) J.circle.limits (ε + 1 / 2 ^ 143) := by
  let graded : Limits J.circle.interface.Mode := { Keyed.plain x with admits m l := (Keyed.plain x).admits m (l.map ((labels x).tag m)) }
  have meek t := meek G t (x := x) (formed' formed) renews few.1 (meekly t).1 (meekly t).2
  have := Lifetime.most
  have seam := Indexes.hides (good formed) ((List.length_product ..).trans_le (by rw [List.length_finRange]; show J.n * 2 ≤ _; omega)) makes (T := fun t => taggedWith G x (proversAt t) (more t)) (t := fun made => taggedWith G x (proversAt (tagsOf made)) (more (tagsOf made))) (fun _ => rfl)
    (fun t => (meek t).1) (fun t => (meek t).2.2) (limits := Keyed.tags x (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 59)) (by show 2 ^ 63 + (_ + _ + _ + Lifetime.turns * 2 ^ 55) ≤ _; omega)
    (sim := fun t => (Y t).simulator.extend (Star.same _).remembering) (leak := leakOfAll fun i => ((Keyed.sites x blank).node i).leak (x.own i)) (ε := ε) fun t => by rw [with_eq G t (formed' formed) blank]; exact Compiler.Joint.remembers (node := (sitesOn G t x blank).node) (near t)
  have added := Recast.hidesBehind (R := G.stamping) (same := fun made => back made) (part := Beside.keyedPart) (kept := fun (made : J.Made) published => (published, fun i => stampsOf (made i))) (limits := Keyed.tags x (2 ^ 64)) (admits := (Keyed.plain x).admits)
    (told := leakOfAll fun i => ((Ring.Proof.sites x x).node i).leak (x.own i)) (fun made k => keepsStamped formed _ made k.1) (fun | _, _, ⟨⟨_, none⟩, _⟩ => rfl | _, _, ⟨⟨_, some _⟩, _⟩ => rfl) (adds G formed few) seam
  have first : J.making.asExperimentStep.QueryBound (J.n * 2 ^ 42) := DeterministicOracleAlgorithm.each_asks fun i => (Rooms.cheap (formed.1 i)).1
  have asks := Recast.asks (I := G.taggedFace.also J.Made) (R := G.adding) (Recast.Asks.behind (R := G.stamping) (same := fun made => back made) (part := Beside.keyedPart) (kept := fun (made : J.Made) published => (published, fun i => stampsOf (made i))) (adds G formed few)) (Service.AsksAtMost.after (I := G.taggedFace) first fun made => (meek (tagsOf made)).2.1)
  refine ⟨Rooms.Proof.routed_asks (I := G.interfaceAsRun) (Guarded.asks_change asks _) (by omega) (by norm_num), ?_⟩
  rw [leak_eq x x]
  exact Routing.hides (I := G.interfaceAsRun) (back := fun m => ⟨m.1, (J.site _).member.standsFor m.2⟩) (limits := graded) (admits := J.circle.limits.admits) (keeps x x)
    (Grading.zeroKnowledge (I := G.interfaceAsRun) (labels x) (limits := Keyed.plain x) (grading := graded) ⟨rfl, rfl, rfl, fun _ _ => id⟩ (fun _ _ _ _ _ => trivial) added)
variable {G} {other : J.Other} {x : (J.runBy other).circle.Secrets} {standIn : J.circle.Secrets}
set_option maxHeartbeats 800000 in
theorem ruledBy [Lifetime] (rules : Rules x) (g : G.Tied rules.held) (room : G.HasRoom) (quiet : standIn.Quiet) (k' : Ring.Tied standIn ∧ G.Tied (rowsHeld standIn)) : let s := (G.runBy other).unruled rules
    (HoldsInEveryRun (I := G.interface) s J.circle.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → (G.runBy other).Served x hash view) ∧ s.AsksAtMost (2 ^ 64) (2 ^ 54) 0 ∧
    ZeroKnowledgeBy (I := G.interface) (G.simulator standIn) s (Circle.leak x :) J.circle.limits (G.ties * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 143) := by
  obtain ⟨k, hands, e⟩ := Once.filed rules
  let o : J.Other := { other with tables := adopting rules }; let y : (J.runBy o).circle.Secrets := x.taking _
  have few := And.intro room.ring.roots.few.1 room.few.2; have := Lifetime.least
  have same : rowsHeld y = rules.held := funext₃ fun i c s => by cases c; exacts [rfl, congrArg (·.2.1) (show (adopting rules i).1.1.load s (x.own i) = (rules.routine i).tables.load s (x.own i) from (Spun.adopt_load ..).trans (by erw [if_pos rfl]))]
  have near t := near t (formed' formed) (other := o) (x := y) hands room quiet k' ⟨k, Eq.mpr (congrArg (G.runBy o).Tied same) g⟩ queries (by unfold queries; omega)
  have renews i := (room.ring.renews i).1
  dsimp only; rw [unruled]; simp only [adopted_eq, fun t => (e t (rules.filesAt t)).2]
  have all := And.intro (served (G.runBy o) (x := y) formed k hands) (hidden (G.runBy o) formed renews few (fun t =>
    have u := furtherMeek (G.runBy o) (x := y) t (formed' formed) renews few; have v := filesMeek (J := J.runBy o) t (formed' formed) hands (roomBy (other := o) room.ring)
    ⟨fun h ok a r => (u.1 h ok a r).bind fun _ _ => (v.1 h ok a r).map _, fun r => Ride.qb_mono _ (ManyProofsKit.qb_bind (u.2 r) fun _ => qb_done (v.2 r) _) (by norm_num)⟩) near)
  exact cast (by computes) all
omit formed in
theorem ruled [Lifetime] : (G.ties * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 143 + 1 / 2 ^ 250 : ℝ≥0∞) ≤ G.error := by
  rw [error]; over_turns
end Proof
variable {G} (formed : J.FormedOnce) (room : G.HasRoom) {standIn : J.circle.Secrets} (quiet : standIn.Quiet) (stands : Ring.Tied standIn ∧ G.Tied (rowsHeld standIn)) {other other' : J.Other} {x : (J.runBy other).circle.Secrets} {x' : (J.runBy other').circle.Secrets}
include formed room quiet stands
/-- **Statements 4 and 5 with further table records and commit proofs**: one view sees them all, with roots, twins, batches, renewals and bit checks.
Records of one first table have kits of their own, which share its coins. Further commit proofs are up to 16 a kit, as the copy's pad allows, fixed ahead; none of them serves.
Also not covered: batches under two ties of one copy, sealed bytes, that a further proof passes. -/
theorem serves [Lifetime] :
    let Serves service error := HoldsInEveryRun (I := G.interface) service J.circle.limits ((G.runBy other).Served x :) ∧ ZeroKnowledgeBy (G.simulator standIn) service (Circle.leak x :) J.circle.limits error
    (∀ rules : Rules x, G.Tied rules.held → Serves ((G.runBy other).service rules) G.error) ∧
    ∀ count (rules : Fin (count + 1) → Rules x) keys, (∀ c, G.Tied (rules c).held) → Serves ((G.runBy other).drawnBy rules keys :) (G.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) := by
  have k rules g := Proof.ruledBy formed (x := x) rules g room quiet stands
  exact ⟨fun rules g => ⟨fun run h view seen => Compiler.Proof.underRule_of_found (k rules g).1 (fun _ _ _ => id) run h view seen h rfl, fun run => ((k rules g).2.2.underRule endRule_rare run).imp_left (·.trans Proof.ruled)⟩,
    fun _ rules keys g => ⟨keyed_holds (I := G.interface) keys (fun _ _ _ => id) fun c => (k (rules c) (g c)).1, undrawn (keyed_hides (I := G.interface) (e := G.ties * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 143) keys
      (fun c => (k (rules c) (g c)).2) Proof.ruled (Lifetime.price_le (a := 2 ^ 64 + 2 ^ 64) (b := 2 ^ 54) (by omega) (by omega)))⟩⟩
/-- The same with trials, proofs made twice, and proofs that wait or are lost. -/
theorem withheld [Lifetime] {count} (rules : Fin (count + 1) → Rules x) (tied : ∀ c, G.Tied (rules c).held) :
    ServesWithheld (I := G.interface) (fun c => (G.runBy other).unruled (rules c)) J.circle.limits ((G.runBy other).Served x :) (G.simulator standIn) (Circle.leak x :) G.error :=
  Final.Proof.withheld (fun _ _ _ => id) Proof.ruled ⟨show 2 ^ 64 + 2 ^ 64 ≤ _ by omega, by norm_num⟩ fun c => Proof.ruledBy formed (rules c) (tied c) room quiet stands
end Again
end KL.Final.Ring
