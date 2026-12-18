-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.PickedSetWide
import Proofs.Blind.FramedSites
import Proofs.Core.SharedPlays

open scoped Proofs.Conditions

/-! The implementation's sites are simulated after given answers, and the page's services start as they do. -/

set_option maxRecDepth 20000
set_option exponentiation.threshold 400
set_option backward.isDefEq.respectTransparency false
set_option linter.ambiguousOpen false
noncomputable section
open scoped Classical ENNReal
namespace Proofs.Core.Shared
open Statements Proofs.Prover Proofs.Sites Proofs.Framing Proofs.Joint Proofs.BlindSites Proofs.Core.At HashCore.F128
open FlashProve.Compiler (endRule openingAt bitsInTurn)
open FlashProve.Compiler.Joint (ownFace)

section
variable {J : CoServices} {c : Fin (J.last + 1)} (s : ∀ i, Staffed (J.member i) (J.tables c i)) (v : Frames J) (secrets : J.Secrets)

abbrev Modes (J : CoServices) : Type := Σ i, Option (J.member i).verifierDescription.rooms.Places
/-- What is added to the files. -/
abbrev added : Adds (Turned s) (Firsts J × v.Made) (Modes J) (Firsts J × (Fin J.count → Setups)) := Joint.behind (addsAt s v) (back_at s v)
/-- The sites behind their indexers. -/
abbrev source : Src (Turned s) (Firsts J × v.Made) :=
  VerifiableInference.Service.after (I := FlashProve.Compiler.Joint.ownFace (Turned s) (Firsts J) ℕ) v.making.asExperimentStep (sourceAt s v secrets)
abbrev takes (m : Modes J) (l : List VerifiableInference.ClientRequest) : Prop := m.2.elim (l = []) ((s m.1).staff.troupe.Fits (ownOf secrets _) · l)
abbrev tells : VerifiableInference.Batch (Modes J) → Told := VerifiableInference.leakOfAll fun i => (s i).told (secrets.own i)
abbrev scores (m : (jointInterface J.iop).Mode) := (J.provers secrets c m.1).score (secrets.own m.1).1

theorem added_fine (fit : J.Fit) : Fine (added s v) (2 ^ 70) := Fine.behind (same := back_at s v) fun made => fine_at s v made fit

theorem source_starts (h) : Starts (turnsAt J) (scores (c := c) secrets) (innerBy c v secrets) (source s v secrets) (J.limits secrets 0).admits h (added s v) (readSites J.iop) :=
  Starts.behind (by rw [v.making_eq]; exact starts_at s v secrets h)

theorem source_tells (b : Batch (jointInterface J.iop).Mode) (ok : (J.limits secrets 0).admits b.mode (b.members.map (·.1))) :
    Tells (turnsAt J) (scores (c := c) secrets) (takes s secrets) (tells s secrets) (J.leak secrets) b := told_at s secrets b ok

end

def fleetOpens (F : KL.Fleet p128) (blank) (few : ∀ i r, ((F.C i).room r).slots ≤ 2 ^ 24) : Opener () openingAt bitsInTurn (2 ^ 24) (F.sites blank).program :=
  have small e m : (((F.sites blank).life e).Q m).slots ≤ 2 ^ 24 := by
    revert m
    simp only [KL.Fleet.sites]
    generalize F.split e = u
    obtain ⟨kit, number⟩ := u
    cases (number.1 != 0) <;> exact fun m => few kit m.1
  .ofLaid _ (FlashProve.Compiler.Bits.sites_start _ small)

theorem bare_congr {I : VerifiableInference.Interface} {A B n} {G : FlashProve.Compiler.Star.Program I A B} {s leak leak' limits ε} (e : leak = leak')
    (k : FlashProve.Compiler.After.Bare n G s leak limits ε) : FlashProve.Compiler.After.Bare n G s leak' limits ε := e ▸ k

variable {K : PublicCoServices} (places : ∀ i, (K.verifierDescription i).rooms.Places) {r₀ r : Rest K} (blank : r₀.sites.Secrets) (v : Frames r₀.sites) (fit : r₀.sites.Fit)

def programs (made : v.Made) : Sets (ownFace (Turned (crew places blank 0)) (Firsts r₀.sites) ℕ) := (modelAt places blank v made).program

/-- The simulator. -/
def stand : Stand (jointInterface r₀.sites.iop).Mode (jointInterface r₀.sites.iop).Published (turnsAt r₀.sites).slots := let s := crew places blank 0
  ⟨_, _, (turnsAt r₀.sites).mode, readSites r₀.sites.iop, above v.making (added s v) (programs places blank v), (above_opens (added_fine s v fit) fun made =>
    fleetOpens (fleetAt s v made) (ownOf blank) fun i r => (((KL.Final.Rooms.Proof.steady (s i).staff).1.1.1 [] (s i).staff.blank).small.2 r).1.1.2).some⟩

variable {blank} (c : Fin (r.last + 1)) (quiet₀ : blank.Quiet) (secrets : r.sites.Secrets)
include fit quiet₀
attribute [local irreducible] FlashProve.Compiler.After.Bare

set_option maxHeartbeats 2000000 in
theorem tight_cross (t : StepCount) (made : v.Made) {q n} (le : q + n ≤ t.1 * 2 ^ 51) : let s := crew places secrets c
    FlashProve.Compiler.After.Bare (I := (fleet s).face) n (modelAt places blank v made).program (sourceAt s (reframed v r) secrets made)
      (fun b => PMF.pure (VerifiableInference.leakOfAll (toldTagged s secrets) b)) ⟨takesAt s secrets, t, q, 2 ^ 64⟩ (r.sites.copies * (9 * t) / 2 ^ 160) := by
  intro s
  let := Late.lifetime t
  let s₀ := crew places blank 0
  let x := ownOf secrets; let C i := (s i).staff.tagged.best
  have formed i : (s i).seat.Formed := (K.verifierDescription i).roomsFormed
  have k := roomy s₀ fit
  have z := KL.Fleet.namedBare (F := fleet s₀) (W := fun i => (C i).W) (t := fun i => (C i).tables) (v := fun i => (C i).verdict) (first := (fleet s₀).first) (x := x)
    (ready s₀) (byKernel% (ready s)) le (framed s₀ v made) x (byKernel% (tied s secrets)) (tied s₀ blank) k.size k.room (admits := fun i => (s i).seat.FitsTagged (s i).tables (x i))
    (fun i m l => ⟨fun a => byKernel% (KL.Final.Seat.met (s := (s i).seat) (s i).tables (x i) (formed i) m l a), KL.Final.Seat.met (s := (s₀ i).seat) (s₀ i).tables _ (formed i) m []
      (KL.Final.Seat.idle (s₀ i).seat _ _ ((quiet (s₀ i).first _).2 (quiet₀ i)) _)⟩) k.work k.serves k.only k.few
  exact bare_congr (I := (fleet s).face) (leak_tagged s secrets) (byKernel% z)

attribute [local irreducible] Near VerifiableInference.Given.Close in
set_option maxHeartbeats 2000000 in
/-- **The sites, after given answers.** -/
theorem sites_backed (t : StepCount) (Q : Trace) {q} (few : q + Q.length ≤ 2 ^ 72) :
    (stand places blank v fit).Backs (innerBy c (reframed v r) secrets) (scores (c := c) secrets) (r.sites.limits secrets 0).admits (r.sites.leak secrets) (Q.lookup ·) t q
      (r.sites.copies * (9 * t) / 2 ^ 160 + (2 + 1) * stuckAt (Q.lookup ·)) := by
  let s := crew places secrets c
  let v' := reframed v r
  have count : K.count ≤ 2 ^ 16 := count_le fit
  have fine := added_fine s v' (byKernel% fit)
  have w := near_above (G := byKernel% (programs places blank v)) (s := sourceAt s v' secrets) (l := Q) (k := t) (q := q) (parts := 2 ^ 64) (ε := r.sites.copies * (9 * t) / 2 ^ 160) (c := 2) fine (making_few v')
    (Keeps.behind (same := back_at s v') fun made => keeps_at s v' secrets made) fun made l short => byKernel% ((tight_cross places v fit c quiet₀ secrets t made
      (q := q + t * (5 * 2 ^ 47 + 4) + 2 ^ 70) (n := Q.length + K.count * 2 ^ 42) (by have := t.2.1; omega)).close short)
  exact ⟨_, _, source s v' secrets, added s v', (takes s secrets :), (tells s secrets :), 2 ^ 64, fine.plain, t.2.2.trans (by norm_num),
    byKernel% (source_starts s v' secrets), byKernel% (source_tells s secrets), byKernel% w⟩

end Proofs.Core.Shared
