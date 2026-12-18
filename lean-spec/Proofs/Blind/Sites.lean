-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Joint.Adding
import Proofs.Late.Sites

open scoped Proofs.Conditions

/-! One simulator for all sites with the same public part. -/

set_option maxRecDepth 20000
set_option exponentiation.threshold 400
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical ENNReal
namespace Proofs.BlindSites
open Statements Proofs.Prover Proofs.Sites Proofs.Framing Proofs.Joint HashCore.F128
open Proofs.Witnesses (src)

/-- A site, apart from its files, the contents of its plans and its budget. -/
structure SiteRest (files : ParsedVerifierDescription) (contents : Fin (files.last + 1) → KL.Klv.Scrolls) (budget : ChosenProofBound) where
  isPartial : Fin (files.last + 1) → Bool
  accepted : files.rooms.Planned contents isPartial
  Fits : files.iop.Secrets → files.iop.BatchLayout → List (List Token × List Token) → Prop
  admitted : ∀ secrets p texts, Fits secrets p texts → files.iop.Admitted p (withoutScores texts)
  total : ∀ secrets (p : files.iop.BatchLayout) texts, isPartial p.1 = false → files.iop.Admitted p (withoutScores texts) → Fits secrets p texts
  renews : AllowsLinks (files.contents 0).schedules (contents 0) budget.links budget.batches
  alone : List Token × List Token → files.iop.BatchLayout

abbrev SiteRest.site {files contents budget} (r : SiteRest files contents budget) : CoService :=
  ⟨files, ⟨contents, r.isPartial, r.accepted, r.Fits, r.admitted, r.total⟩, budget, r.renews, r.alone⟩

abbrev siteRest (S : CoService) : SiteRest S.verifierDescription S.proverDescription.contents S.bound :=
  ⟨S.proverDescription.isPartial, S.proverDescription.accepted, S.proverDescription.Fits, S.proverDescription.admitted, S.proverDescription.total, S.renews, S.alone⟩

structure Rest (K : PublicCoServices) where
  own : ∀ i, SiteRest (K.verifierDescription i) (K.proverDescription i) (K.bound i)
  last : ℕ
  tables : Fin (last + 1) → ∀ i, Tables (K.verifierDescription i)
  areWitnesses : ∀ c i, (tables c i).AllWitnesses (K.proverDescription i) (own i).Fits
  named : ∀ k, ∃ i g, K.commitmentOf i g = k
  alike : ∀ i g j g', K.commitmentOf i g = K.commitmentOf j g' → g = g' ∧ (own i).site.form g = (own j).site.form g

abbrev Rest.sites {K} (r : Rest K) : CoServices :=
  ⟨K.count, fun i => (r.own i).site, r.last, r.tables, K.commitments, K.commitmentOf, r.named, r.alike⟩

scoped instance {K} (r : Rest K) : r.sites.Total := ⟨r.areWitnesses⟩

abbrev rest (J : CoServices) [J.Total] : Rest J.publicPart := ⟨fun i => siteRest (J.member i), J.last, J.tables, J.areWitnesses, J.named, J.alike⟩

/-- The same staff, with the site's own plans and given places. -/
def fixed {S T} (s : Staffed S T) (places : S.verifierDescription.rooms.Places) : Staffed S T where
  staff := ⟨S.proverDescription.contents, S.proverDescription.isPartial, S.proverDescription.accepted, s.staff.tables, s.of.plans ▸ s.staff.meets, s.staff.fill, s.staff.endTokens, places⟩
  of := by
    obtain ⟨⟨plans, _, _, _, _, _, _, _⟩, ⟨e, a, b, c, d⟩, _⟩ := s
    obtain rfl : plans = S.proverDescription.contents := e
    exact ⟨rfl, a, b, c, d⟩
  first := rfl

theorem undrawn {I : Interface} {A B : Type} {S : ServiceSimulator I A B} {n Z leak limits e}
    (k : ZeroKnowledgeBy (Keys.drawnSimulator fun _ : Fin (n + 1) => S) Z leak limits e) : ZeroKnowledgeBy S Z leak limits e := fun run => by
  have := k run
  rwa [Keys.drawn_ideal, PMF.bind_const] at this

theorem some_simulator {I : Interface} {A B : Type} (published : I.Published) (file : I.BatchString) (package : I.Package) : Nonempty (LateSimulator I A B) :=
  ⟨⟨Unit, fun _ => PMF.pure (default, published, ()), fun _ _ => PMF.pure default, fun _ _ _ _ => PMF.pure (file, fun _ => package, ()),
    fun _ _ _ _ => PMF.pure (none, ())⟩, fun _ _ _ _ _ => PMF.pure (none, ())⟩

/-- What the implementation asks of a fleet, apart from its secrets. -/
structure Roomy (F : KL.Fleet p128) : Prop where
  size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size
  room : ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach
  work : ∀ i r c, KL.effort (((F.C i).room r).online c) ≤ 2 ^ 53
  serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves ∧ (F.budget i).batches ≤ 2 ^ 15
  only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = KL.given → q.1 = KL.givenAns
  few : ∑ i, ((F.budget i).links + 1) ≤ 2 ^ 16

section
open KL.Final (Seat)
variable {J : CoServices} {c} (s : ∀ i, Staffed (J.member i) (J.tables c i)) (seat : Fin J.count → Seat) (T : ∀ i, (seat i).Tables)

/-- The sites on any seats. -/
@[reducible] def fleetOn : KL.Fleet p128 := ⟨J.count, J.commitments, size J, _, fun i => (seat i).tagged (T i), fun i => (seat i).plans.links (seat i).papers.pair,
  fun i => (seat i).linksAt, fun i => (seat i).someTagged, fun i => (seat i).budget, J.commitmentOf, owner J⟩

theorem roomyOn (fit : J.Fit) (same : ∀ i, (seat i).papers = (s i).seat.papers ∧ (seat i).plans = (s i).seat.plans ∧ (seat i).budget = (s i).seat.budget)
    (renews : ∀ i, (seat i).Renews) : Roomy (fleetOn seat T) := by
  have f i := (seat i).facts (T i) ((seat i).blank (T i)) (renews i)
  have half i g : (seat i).half g = (s i).seat.half g := by simp only [Seat.half, (same i).1]
  refine ⟨fun i g => ?_, fun k => ?_, fun i r c => show KL.effort ((((seat i).troupe (T i)).room r).online c) ≤ _ from le_trans (by cases c <;> omega) ((f i).2.2.2.2 r),
    fun i => ⟨(f i).2.2.2.1.1, (congrArg (·.batches) (same i).2.2).trans_le (fit.2 i).1⟩, fun i g => (Seat.forms _ (T i) g).2.2.2 ?_,
    (Finset.sum_congr rfl fun i _ => congrArg (·.links + 1) (same i).2.2).trans_le fit.1⟩
  · have e : (seat i).planned = (s i).seat.planned := by simp only [Seat.planned, (same i).1, (same i).2.1]
    refine le_trans (b := ((J.member i).offline g).cells) (le_of_eq ?_) (le_trans (by cases g; exacts [le_max_left .., le_max_right ..]) (Finset.le_sup (f := fun i =>
      max ((J.member i).offline false).cells ((J.member i).offline true).cells) (Finset.mem_univ i)))
    rw [(sized _ (s i).of.plans).cells]
    cases g
    exacts [congrArg (·.size) e, congrArg (·.guard.size) e]
  · have points i g : (seat i).points g = opens (J.member i) g := by
      rw [← points_eq (J.member i) (s i).staff g]; simp only [Seat.points, (same i).1, (same i).2.2]; rfl
    refine (congrArg (· + 2) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => (Seat.forms _ (T i) g).2.2.1.trans (points i g))).trans_le
      ((tails fit k).trans_eq (Eq.trans ?_ (congrArg KL.Stamp.reach (Seat.forms _ (T _) _).1).symm))
    simp only [Seat.stamp, half]; rfl
  · have := (spares_iff (s i).of.plans g).2 ((fit.2 i).2 g).1
    simp only [Seat.Spares, (same i).2.1]; exact this
end

theorem roomy {J : CoServices} {c} (s : ∀ i, Staffed (J.member i) (J.tables c i)) (fit : J.Fit) : Roomy (fleet s) :=
  roomyOn s (fun i => (s i).seat) (fun i => (s i).tables) fit (fun _ => ⟨rfl, rfl, rfl⟩) fun i => renews (s i).of.plans

variable {K : PublicCoServices} (places : ∀ i, (K.verifierDescription i).rooms.Places) {r₀ r : Rest K} (blank : r₀.sites.Secrets) (standIn : r.sites.Secrets) (c : Fin (r.last + 1))

abbrev crew (i) : Staffed (r.sites.member i) (r.sites.tables c i) := fixed (staffs standIn c i) (places i)

section
variable {J : CoServices} {c : Fin (J.last + 1)} (s : ∀ i, Staffed (J.member i) (J.tables c i)) (v : Frames J) (secrets : J.Secrets) (made : v.Made)

abbrev Turned : Type := Σ i, Option (s i).staff.tagged.Mode
abbrev Firsts (J : CoServices) : Type := Fin J.count → Commitment × List SrcFiles

/-- What the sites add to their batches, and their first proofs and keys. -/
def addsAt : Adds (Turned s) (Firsts J) (Σ i, Option (J.member i).verifierDescription.rooms.Places) (Firsts J × (Fin J.count → Setups)) :=
  noting (VerifiableInference.Recast.all (I := FlashProve.Compiler.Ride.Linked Unit ℕ) (fun i => ((J.member i).verifierDescription.rooms.addingUnder (v.bytes made i)).withLinks _) newPart)
    fun _ => notes fun i => Under.roomsMore _ (v.own i).b (made i)

theorem fine_at (fit : J.Fit) : Fine (addsAt s v made) (2 ^ 70) :=
  ((Fine.all fun i => seat_fine (s := .sealed (srcSite _ (s i).staff) (v.own i).b) (J.member i).verifierDescription.roomsFormedOnce (made i)).noting fun _ =>
    notes_few fun i => more_few (s := .sealed (srcSite _ (s i).staff) (v.own i).b) (J.member i).verifierDescription.roomsFormedOnce (made i)).mono (by have := count_le fit; omega)

/-- What a site tells, whatever the tags and frames. -/
def toldTagged (i) (b : VerifiableInference.Batch (Option (s i).staff.tagged.Mode)) : Told := (s i).told (secrets.own i) ⟨b.mode.map fun m => ⟨m.1, m.2.1⟩, b.members⟩

theorem leak_tagged : (VerifiableInference.leakOfAll fun i => VerifiableInference.leakWithLinks ((s i).staff.tagged.best.tells (ownOf secrets i))) =
    fun b => PMF.pure (VerifiableInference.leakOfAll (toldTagged s secrets) b) := funext fun b =>
  (congrFun (FlashProve.Compiler.Star.Node.leak_eq ((s b.mode.1).seat.taggedNode (s _).tables) (ownOf secrets _)) ⟨b.mode.2, b.members⟩).trans
    (congrArg PMF.pure (seat_tags (s b.mode.1).seat (s _).tables _ ⟨b.mode.2, b.members⟩))

abbrev takesAt (m : Turned s) := (s m.1).seat.takesTagged (s _).tables (ownOf secrets _) m.2

theorem keeps_at : Keeps (addsAt s v made) (fun m l => m.2.elim (l = []) ((s m.1).staff.troupe.Fits (ownOf secrets _) · l)) (VerifiableInference.leakOfAll fun i => (s i).told (secrets.own i))
    (takesAt s secrets) (VerifiableInference.leakOfAll (toldTagged s secrets)) :=
  ⟨fun | _, ⟨_, none⟩, _, y | _, ⟨_, some _⟩, _, y => y, fun | _, ⟨⟨_, none⟩, _⟩ | _, ⟨⟨_, some _⟩, _⟩ => rfl⟩

theorem back_at : (addsAt s v made).back = fun m => ⟨m.1, m.2.map fun z => ((J.member m.1).verifierDescription.rooms.named z).1⟩ := rfl

abbrev sourceAt : Src (Turned s) (Firsts J) := let x := heldAt s v made secrets; ((fleetAt s v made).sites x).service x

abbrev turnsAt (J : CoServices) := turnsAll (P := J.iop) fun i => (J.member i).verifierDescription.placementEquiv

set_option maxHeartbeats 2000000 in
theorem starts_at (h) : let made i := (v.own i).made h
    Starts (turnsAt J) (fun m => (J.provers secrets c m.1).score (secrets.own m.1).1) (innerBy c v secrets) (sourceAt s v secrets made) (J.limits secrets 0).admits h (addsAt s v made) (readSites J.iop) := by
  intro made
  have z := together_starts (P := fun i => (v.own i).iop) (H := proversBy c v secrets) (budget := fun i => (J.member i).bound) (secrets := secrets.own) (A := nodeAt s v secrets made)
    (admits := fun i p l => (J.member i).proverDescription.Fits (secrets.own i) p ((J.provers secrets c i).scored (secrets.own i).1 l)) (M := fun i => (J.member i).verifierDescription.rooms.Places)
    (μ := fun i => (J.member i).verifierDescription.placementEquiv) (Good := fun i => (J.member i).proverDescription.Fits (secrets.own i)) (x := ownOf secrets) (D := adderAt s v secrets made)
    (told := fun i => (s i).told (secrets.own i)) (draw := J.draw) (draw' := mastersAt s secrets) (start := startBy c v secrets) (outset := fun i ν => outsetAt s v secrets made i ν) (h := h)
    (fun i => (s i).stands (secrets.scoresToTry i) (secrets.own i) (v.own i) (ownOf secrets i) (v.bytes made i) (made i)) (byKernel% (starts s v secrets h)) 0
  rw [← masters_at s v secrets made] at z
  exact byKernel% z

theorem told_at (b : Batch (jointInterface J.iop).Mode) (ok : (J.limits secrets 0).admits b.mode (b.members.map (·.1))) :
    Tells (turnsAt J) (fun m => (J.provers secrets c m.1).score (secrets.own m.1).1) (fun m l => m.2.elim (l = []) ((s m.1).staff.troupe.Fits (ownOf secrets _) · l))
      (VerifiableInference.leakOfAll fun i => (s i).told (secrets.own i)) (J.leak secrets) b :=
  have := (J.member b.mode.1).faithful
  byKernel% (((s b.mode.1).stands (secrets.scoresToTry b.mode.1) (secrets.own b.mode.1) (.own _) (ownOf secrets b.mode.1) (J.member b.mode.1).verifierDescription.rooms.own fun _ => KL.Indexes.nothing).tells
    (fits := (s b.mode.1).staff.troupe.Fits (ownOf secrets b.mode.1)) (fun p l a => staff_fits_scored (s b.mode.1).of (J.provers secrets c b.mode.1) _ p l a) ⟨b.mode.2, b.members⟩ (byKernel% ok))

theorem making_few : v.making.asExperimentStep.QueryBound (J.count * 2 ^ 42) :=
  VerifiableInference.DeterministicOracleAlgorithm.each_asks fun i => (KL.Final.Rooms.cheapUnder (J.member i).verifierDescription.roomsFormedOnce _).1
end

/-- The same frames, for other sites with this public part. -/
abbrev reframed (v : Frames r₀.sites) (r : Rest K) : Frames r.sites := ⟨v.own, v.same⟩

abbrev modelAt (v : Frames r₀.sites) (made : v.Made) := (fleetAt (crew places blank 0) v made).sites (ownOf blank)

theorem asked_le (t : StepCount) {n} (le : n ≤ 2 ^ 60) : 2 ^ 64 + t.1 + t.1 * (5 * 2 ^ 47 + 4) + 2 ^ 70 + n ≤ t.1 * 2 ^ 51 := by have := t.2.1; omega

theorem wide_congr {I : VerifiableInference.Interface} {A B n} {sim : _ → VerifiableInference.ServiceSimulator I A B} {s leak leak' limits ε} (e : leak = leak')
    (k : FlashProve.Compiler.After.Wide n sim s leak limits ε) : FlashProve.Compiler.After.Wide n sim s leak' limits ε := e ▸ k

theorem model_good (v : Frames r₀.sites) (made table) : KL.Final.LateSlots ((modelAt places blank v made).simulatorFrom table) fun m _ c => m.2.map fun _ => (c, List.range c.length) :=
  .fleet (fleetAt (crew places blank 0) v made) (ownOf blank) (fun i => (crew places blank 0 i).staff.fewSlots) table

variable {blank standIn} (fit : r₀.sites.Fit) (quiet₀ : blank.Quiet) (secrets : r.sites.Secrets)
include fit quiet₀
attribute [local irreducible] FlashProve.Compiler.After.Wide

set_option maxHeartbeats 2000000 in
theorem wide_cross (t : StepCount) (v : Frames r₀.sites) (made : v.Made) {n} (le : n ≤ 2 ^ 60) : let s := crew places secrets c
    FlashProve.Compiler.After.Wide (I := (fleet s).face) n (modelAt places blank v made).simulatorFrom (sourceAt s (reframed v r) secrets made)
      (fun b => PMF.pure (VerifiableInference.leakOfAll (toldTagged s secrets) b)) ⟨takesAt s secrets, t, 2 ^ 64 + t + t * (5 * 2 ^ 47 + 4) + 2 ^ 70, 2 ^ 64⟩
      (r.sites.copies * (9 * t) / 2 ^ 160 + (r.sites.copies * r.sites.copies * n * 2 ^ 54 : ℕ) * (1 / 2 ^ 256)) := by
  intro s
  let := Late.lifetime t
  let s₀ := crew places blank 0
  let x := ownOf secrets; let C i := (s i).staff.tagged.best
  have formed i : (s i).seat.Formed := (K.verifierDescription i).roomsFormed
  have k := roomy s₀ fit
  have z := KL.Fleet.namedWide (F := fleet s₀) (W := fun i => (C i).W) (t := fun i => (C i).tables) (v := fun i => (C i).verdict) (first := (fleet s₀).first) (x := x)
    (ready s₀) (byKernel% (ready s)) (asked_le t le) (framed s₀ v made) x (byKernel% (tied s secrets)) (tied s₀ blank) k.size k.room (admits := fun i => (s i).seat.FitsTagged (s i).tables (x i))
    (fun i m l => ⟨fun a => byKernel% (KL.Final.Seat.met (s := (s i).seat) (s i).tables (x i) (formed i) m l a), KL.Final.Seat.met (s := (s₀ i).seat) (s₀ i).tables _ (formed i) m []
      (KL.Final.Seat.idle (s₀ i).seat _ _ ((quiet (s₀ i).first _).2 (quiet₀ i)) _)⟩) k.work k.serves k.only k.few
  exact wide_congr (I := (fleet s).face) (leak_tagged s secrets) (byKernel% z)

/-- The error behind a first step of n queries. -/
abbrev wideError (N n t : ℕ) : ℝ≥0∞ := N * (9 * t) / 2 ^ 160 + (N * N * n * 2 ^ 54 : ℕ) * (1 / 2 ^ 256) + (1 / 2 ^ 249 + n * (n * (1 / 2 ^ 256)))

omit fit quiet₀ in
variable (blank) in
abbrev simulator : ServiceSimulator (jointInterface r₀.sites.iop) (List (Option ℕ × ℕ)) (List ℕ) := let s := crew places blank 0; let v := Frames.plain r₀.sites
  Joint.simulator (turnsAt r₀.sites) (behind (addsAt s v) (back_at s v)) (readSites r₀.sites.iop)
    (VerifiableInference.ServiceSimulator.after (I := (fleet s).face) v.making.asExperimentStep fun made => (modelAt places blank v made).simulatorFrom)

omit quiet₀ in
theorem usual : Bits.UsualBits (simulator places blank) := let s := crew places blank 0; let v := Frames.plain r₀.sites
  Joint.simulator_usual _ _ (Fine.behind (same := back_at s v) fun made => fine_at s v made fit)
    (KL.Final.LateSlots.after (M := (fleet s).face.Mode) (P := (fleet s).face.Published) v.making.asExperimentStep (join := fun m _ c => m.2.map fun _ => (c, List.range c.length)) fun made table => model_good places blank v made table)
    (tell' := fun m _ c => m.2.map fun _ => (c, List.range c.length)) (fun | _, ⟨_, none⟩ | _, ⟨_, some _⟩ => rfl) fun | ⟨_, none⟩, _ | ⟨_, some _⟩, _ => rfl

set_option maxHeartbeats 2000000 in
theorem inner_cross (t : StepCount) : ZeroKnowledgeBy (simulator places blank) (inner r.sites secrets c) (r.sites.leak secrets) (r.sites.limits secrets t)
    (wideError r.sites.copies (K.count * 2 ^ 42) t + 1 / 2 ^ 250) := by
  let s := crew places secrets c; let v := Frames.plain r.sites
  have w := FlashProve.Compiler.After.Wide.hides (I := (fleet s).face) (making_few v) fun made => wide_cross places c fit quiet₀ secrets t (Frames.plain r₀.sites) made
    (n := K.count * 2 ^ 42) (by have : K.count ≤ _ := count_le fit; omega)
  have y := transfer (τ := turnsAt r.sites) (read := readSites r.sites.iop) (Z := innerBy c v secrets) (admits := (r.sites.limits secrets 0).admits) (leak := r.sites.leak secrets)
    (Z' := VerifiableInference.Service.after (I := FlashProve.Compiler.Joint.ownFace (Turned s) (Firsts r.sites) ℕ) v.making.asExperimentStep (sourceAt s v secrets))
    (Fine.behind (same := back_at s v) fun made => fine_at s v made (byKernel% fit)) (Keeps.behind fun made => keeps_at s v secrets made) (own_all (H := r.sites.provers secrets c) (secrets := secrets.own))
    (fun h => Starts.behind (by rw [v.making_eq]; exact starts_at s v secrets h)) (told_at s secrets) (t := t) (ε := wideError r.sites.copies (K.count * 2 ^ 42) t)
    (sim := byKernel% (VerifiableInference.ServiceSimulator.after (I := (fleet (crew places blank 0)).face) (Frames.plain r₀.sites).making.asExperimentStep
      fun made => (modelAt places blank (Frames.plain r₀.sites) made).simulatorFrom)) (byKernel% w)
  exact byKernel% y

end Proofs.BlindSites
