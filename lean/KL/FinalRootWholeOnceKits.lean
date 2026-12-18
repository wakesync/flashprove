-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRootWholeOnceKits.lean: statement 6 for kits under one root, under keys for batches and one-time files. -/
import KL.FinalRootWholeKits
import KL.FinalRingOnce
import KL.FinalRootOnce
import KL.FinalOnceCopies
import KL.OnceRooted
noncomputable section
namespace KL.Final.Grove
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Ahead VerifiableInference VerifiableInference.WithLinks CommitAndProve Counted
open scoped ENNReal Classical
variable {G : Grove}
abbrev OnceProof (G : Grove) : Type := (Commitment × Bond.Given × Tag × Bytes) × Sets.KeyedProof G.sets
abbrev OnceFiles (G : Grove) : Type := ((Fin (G.last + 1) → Commitment × List ProofFiles) × G.ring.circle.Files × (Fin (G.last + 1) → Tag × Bytes)) × Commitment
def toldOnce (files : G.OnceFiles) : Commitment := told ((files.1.1, files.1.2.1), files.2)
/-- With the twin go tag and seal of the index of the kit's one-time program for the weights. -/
def carriedOnce (files : G.OnceFiles) (kit : Fin (G.last + 1)) : Commitment × Bond.Given × Tag × Bytes := let own := carried ((files.1.1, files.1.2.1), files.2) kit; (own.1, own.2, files.1.2.2 kit)
def stampsFor (made : G.ring.Made) (kit : Fin (G.last + 1)) : Tag × Bytes := stampsOf (made kit) false
abbrev stampingAt (made : G.ring.Made) (kit : Fin (G.last + 1)) := Ring.stampingAt (J := G.ring) made kit
variable (under : Sets.UnderRoot G.sets) (fits : Fin (G.last + 1) → ClientRequest → Bool) {X : Type} (ask : X → ClientRequest) (copy : X → ℕ) (join : ClientRequest → ℕ → X)
def checksTwinOnce (told : Commitment) (proof : G.OnceProof) : Test := under.checkOnce proof.2.1 told proof.1.1 proof.1.2
abbrev stamping (made : G.ring.Made) := Recast.all (I := Ride.Linked Unit ℕ) (fun kit => (stampingAt made kit).withLinks _) Beside.keyedPart
variable (G) in
def addingOnce := Recast.rootedBehind (stamping (G := G)) (fun m => ⟨m.1, m.2.map fun z => ((G.sets m.1).named z).1⟩) Beside.keyedPart (fun _ => rfl) stampsFor G.ring.circle.Files
namespace Twinned
open _root_.KL.Final.Ring.Proof
variable {under fits ask copy join} {R : IndexedRelation G.Weights X Unit Unit}
attribute [local irreducible] Outer.check
variable (formed : G.ring.FormedOnce)
include formed
set_option maxHeartbeats 800000 in
theorem twinOnce (T) (checks : Checks under) {h} {made : G.ring.Made} (own : ∀ i, made i = (G.sets i).outer.make.evaluate (endRule.on h)) {kit e} (is : G.twinOf kit = e) (member : G.ties.memberOf e = kit) (root : G.ties.rootOf e = G.root) (guard : G.ties.guard e = false)
    {first : Fin (G.last + 1) → Commitment × List ProofFiles} {roots : G.ring.circle.Files} {f} (one : (first (G.ties.memberOf e)).2 = [f]) (zero : f.weights.head? = some 0)
    (yes : let J := G.ring.taking T; let i := G.ties.memberOf e; ((J.circle.tie e).bound.wideAt fun g => (Guarded.stack (J.site i).member.base.kernel g).bound ++ Ring.tagsOf made (i, g)).Passes (endRule.on h) (Star.filed (G.ties.guard e) (first i).1 f (roots.1 (G.ties.rootOf e)) (roots.2 e)))
    {files : G.OnceFiles} (shown : files.1.1 kit = let c := (first kit).1; let f := (first kit).2.headD CodeToy.Argument.noFiles
      (c, (first kit).2.map (newly (((G.sets kit).outer.paste (made kit) (c, f.safeguardCommitment) (f.weights, f.safeguardWeights)).evaluate (endRule.on h))))) (noted : files.1.2 = (roots, stampsFor made)) {π} :
    (checksTwinOnce under (toldOnce files) (carriedOnce files kit, ⟨kit, π⟩)).evaluate h = true := by
  subst member
  let J := G.ring.taking T; let i := G.ties.memberOf e
  have plain {M : Member} {T g} (t : Joined (M.footing T) g) (no : g = false) (formed : M.base.FormedOnce) {c f r m} : let z := M.base.outer.make.evaluate (endRule.on h)
      (t.bound.wideAt fun g => (Guarded.stack M.base.kernel g).bound ++ M.base.kernel.tagsOf z g).Passes (endRule.on h) (Star.filed g c f r m) → f.weights.head? = some 0 → ∀ other : Setup, t.root.on M.base.schedules false = t.root.on other.schedules false → TakesRoot other t.root →
      let y := Star.filed false c (newly ((M.base.outer.paste z (c, f.safeguardCommitment) (f.weights, f.safeguardWeights)).evaluate (endRule.on h)) f) r m
      (twinToOnce other t.root r.1 c ((t.request.1, t.request.2, (y.2.1, none, none), [y.2.2]), stampsOf z false)).evaluate h = true := by
    subst no; exact fun yes zero other same taken => t.bound.takesOnce formed yes zero other same taken
  have k := plain (M := (J.site i).member) (J.circle.tie e) guard ((formed.1 i).2 0).1 (c := (first i).1) (f := f) (r := roots.1 (G.ties.rootOf e)) (m := roots.2 e)
  dsimp only at k; erw [← own] at k
  have u := k yes zero ((G.sets i).setup (under.room i)) (((J.circle.member i).first (J.tables i) (J.staff i).blank h).1.2.2.2 _ ⟨_, rfl⟩ _ false nofun) (((checks i).1.trans (congrArg (fun e => (G.ties.tie e).root) is)) ▸ under.taken i :)
  obtain ⟨⟨a, b⟩, c⟩ := files; dsimp only at shown noted; subst noted
  have r : (G.ties.tie (G.twinOf (G.ties.memberOf e))).root = (G.ties.tie e).root ∧ (G.ties.tie (G.twinOf (G.ties.memberOf e))).request = (G.ties.tie e).request := ⟨congrArg (fun e => (G.ties.tie e).root) is, congrArg (fun e => (G.ties.tie e).request) is⟩
  simp only [checksTwinOnce, Sets.UnderRoot.checkOnce, toldOnce, carriedOnce, told, carried, (checks _).1, r.1, r.2, is, shown, one, List.map_cons, List.map_nil, List.headD_cons, ← root]
  exact u
variable {other : G.ring.Other} {x : (G.ring.runBy other).circle.Secrets} (rules : Ring.Rules x) {standIn : G.ring.circle.Secrets} (room : G.ring.HasRoom) (quiet : standIn.Quiet) (stands : Ring.Tied standIn)
include room quiet stands
set_option maxHeartbeats 1600000 in
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidesOnce [Lifetime] : let C i := (Rooms.Proof.adopting (rules.routine i)).troupe
    ZeroKnowledgeBy (G.addingOnce.simulator (G.ring.indexes.simulator (I := G.ring.taggedFace) Function.curry fun t => (Ring.programAt t standIn (Ring.ownFiles t standIn)).simulator.extend (Star.same _).remembering))
      ((Service.after (I := G.ring.taggedFace) G.ring.making.asExperimentStep fun made => Ring.taggedBesides (J := G.ring.runBy other) x (rules.proversAt (Ring.tagsOf made)) (rules.filesAt (Ring.tagsOf made))).recast G.addingOnce :) (leakOfAll fun i => leakWithLinks ((C i).best.tells (x.own i)))
      (.all (fun i move requests => move.elim (requests = []) ((C i).Fits (x.own i) · requests)) Lifetime.turns (2 ^ 64) (2 ^ 64)) (G.ring.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 143) := by
  intro C
  obtain ⟨k, hands, e⟩ := Ring.Once.filed rules
  let o : G.ring.Other := { other with tables := adopting rules }; let J := G.ring.runBy o; let y : J.circle.Secrets := x.taking _; have f := Ring.Once.formed' formed
  have n : G.ring.n ≤ _ := room.roots.few.1; have := Lifetime.least; have := Lifetime.most
  have near t := Ring.Once.across t f (other := o) (x := y) hands room quiet stands k G.ring.onceQueries (by unfold Ring.onceQueries; omega)
  rw [if_pos (by unfold Ring.onceQueries; omega)] at near
  let more (t : J.Tags) := Ring.filesOf y (Ring.proversAt (J := J) t) fun e => (J.circle.tie e).bound.wide.only (hands.held e)
  have meek t := let u := Ring.Once.filesMeek (J := J) t f hands (roomBy (other := o) room); Ring.Once.meek (J := J) t (x := y) f (fun i => (room.renews i).1) n u.1 u.2
  have seam := Indexes.hides (Ring.Once.good formed) ((List.length_product ..).trans_le (by rw [List.length_finRange]; show G.ring.n * 2 ≤ _; omega)) Ring.Once.makes (T := fun t => Ring.taggedBesides y (Ring.proversAt (J := J) t) (more t))
    (t := fun made => Ring.taggedBesides y (Ring.proversAt (J := J) (Ring.tagsOf made)) (more (Ring.tagsOf made))) (fun _ => rfl) (fun t => (meek t).1) (fun t => (meek t).2.2)
    (limits := Ring.Keyed.tags y (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + G.ring.n * (2 ^ 53 + 2 ^ 49))) (by show 2 ^ 61 + (_ + _ + _ + Lifetime.turns * 2 ^ 55) ≤ _; omega)
    (sim := fun t => (Ring.programAt t standIn (Ring.ownFiles t standIn)).simulator.extend (Star.same _).remembering) (leak := leakOfAll fun i => ((Ring.Keyed.sites y standIn.own).node i).leak (y.own i))
    fun t => by rw [Ring.Once.besides_eq (J := J) t f standIn.own]; exact Compiler.Joint.remembers (node := (Ring.Once.sites (J := J) t y standIn.own).node) (near t)
  have adds made : (stamping made).Asks (G.ring.n * (2 ^ 53 + 2 ^ 49)) (5 * 2 ^ 47 + 4) := Recast.Asks.all (I := Ride.Linked Unit ℕ) (part := Beside.keyedPart) fun i =>
    (Sealing.stamped_asks (Rooms.Keyed.Proof.addsAll (Ring.bytesAt (Ring.tagsOf made) i) (f i)) ((Rooms.cheap (formed.1 i)).2 (made i))).withLinks _
  let plain : Limits G.ring.circle.interface.Mode := .all (fun i move requests => move.elim (requests = []) ((C i).Fits (x.own i) · requests)) 0 0 0
  have added := Recast.hides (R := G.addingOnce) (limits := Ring.Keyed.tags y (2 ^ 64)) (admits := plain.admits)
    (by rintro _ ⟨i, _ | _⟩ _ a; exacts [a, (Final.Keyed.Proof.fits (f i) (J.staff i) ..).2 a]) (told := leakOfAll fun i => leakWithLinks ((C i).best.tells (x.own i)))
    (by rintro _ ⟨⟨_, _ | _⟩, _⟩ <;> rfl) (Recast.Asks.rootedBehind adds) seam
  simp only [(e _ _).1, fun t => (e t (rules.filesAt t)).2]
  exact added
end Twinned
theorem Twinned.rootOfFilesAt {weights} (crew : G.Crew weights) (checks : Checks under) (t hash r files) (c : files ∈ ((crew.rules.filesAt t r).run (endRule.on hash)).support) :
    let maker := G.ties.maker G.root; ∃ rows coins, (files.1 G.root).1 = (commitRoot (G.site (G.ties.memberOf maker)).member.base (G.ties.tie maker).root rows coins).evaluate hash ∧ ∀ kit, under.Of kit rows.1 (weights.1 kit) := by
  intro maker
  obtain ⟨_, -, c₁⟩ := Ride.mem_bind c; obtain ⟨roots, u, c₂⟩ := Ride.mem_bind c₁; obtain ⟨_, -, e⟩ := Ride.mem_map_run c₂
  obtain ⟨d, -, v⟩ := Ride.mem_bind (Star.mem_each u G.root); obtain ⟨_, v', w⟩ := Ride.mem_map_run v; rw [Ride.run_step, PMF.mem_support_pure_iff] at v'
  have plain {setup base g} (t : Bound setup base g) (no : g = false) (z : t.Hands) (d σ) : ∃ rows : RootRows t.root, rows.1 = z.2.rows ∧ ∃ coins,
      ((t.wide.rider.part.salted.release [] ((t.wide.rider.committer z d).salted σ)).evaluate (endRule.on hash)).commitment = (commitRoot setup t.root rows coins).evaluate hash := by
    subst no; exact ⟨_, rfl, Final.Twinned.rootCommits t z d σ hash⟩
  have equal {setup base g} (t : Bound setup base g) (no : g = false) {y} (z : t.Hand y) : Bond.Equal t.root.pairs y.2.1.1 z.rows := by subst no; exact z.equal.2
  have posted (K : Star.Stock) y d h : ((K.release y d).evaluate h).1.1 = ((K.part.salted.release [] ((K.committer y d.1).salted d.2)).evaluate h).commitment := by simp only [Star.Stock.release, evaluate_bind, evaluate_pure]
  let rules := crew.rules
  have no : G.ties.guard maker = false := by have := (G.ties.same (G.twinOf 0)).1; rw [(G.twins 0).2.1, (G.twins 0).2.2] at this; exact this.symm
  obtain ⟨rows, is, coins, k⟩ := plain _ no ⟨_, rules.hand maker⟩ d.1 d.2
  refine ⟨rows, coins, (congrArg (·.1 G.root |>.1) e).trans ((congrArg (·.2.1.1) w).trans ((congrArg (·.1.1) v').trans ((posted ..).trans k))), fun kit => ofTheRoot_ofEqual (under.taken kit) ?_⟩
  have := equal _ (G.twins kit).2.2 (rules.hand (G.twinOf kit))
  rw [rules.rows] at this; rw [(checks kit).1, is]
  have own (i) (e : i = kit) : (crew.secrets.own i).1.1 = ((weights.1 kit).at (under.room kit)).1 := by subst e; exact congrArg Subtype.val (crew.holds _)
  have same : (rules.hand maker).rows = _ := (rules.rows maker).trans (congrArg crew.secrets.rows ((G.ties.makes _).trans (G.twins kit).2.1.symm))
  exact own _ (G.twins kit).1 ▸ (congrArg (Bond.Equal _ _) same).mpr this
end KL.Final.Grove
