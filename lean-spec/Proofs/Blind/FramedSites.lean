-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Sites
import Proofs.Framing.AfterTurns
import Proofs.Framing.Fleet

open scoped Proofs.Conditions

/-! The same with framings. -/

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 400
set_option backward.isDefEq.respectTransparency false
set_option linter.ambiguousOpen false
noncomputable section
open scoped Classical ENNReal
namespace Proofs.BlindSites
open Statements Proofs.Prover Proofs.Sites Proofs.Framing Proofs.Joint HashCore.F128
open Proofs.Witnesses (src)
variable {K : PublicCoServices} (places : ∀ i, (K.verifierDescription i).rooms.Places) {r₀ r : Rest K} (blank : r₀.sites.Secrets) (first : RandomizedAlgorithm K.Labellings)

theorem done_few {α β : Type} {x : VerifiableInference.RandomizedOracleAlgorithm α} {n} (q : x.QueryBound n) (f : α → β) : (x.bind fun a => .done (f a)).QueryBound n :=
  VerifiableInference.ManyProofsKit.qb_bind (n := 0) q fun _ => trivial

/-- The framings, then the indexes under them. -/
def thenMake {J : CoServices} (first : RandomizedAlgorithm J.Labellings) : VerifiableInference.RandomizedOracleAlgorithm (J.Labellings × (Fin J.count → KL.Stamps)) :=
  first.toSrc.bind fun x => (framesOf x).making.asExperimentStep.bind fun made => .done (x, made)

abbrev addsAfter {J : CoServices} {c : Fin (J.last + 1)} (s : ∀ i, Staffed (J.member i) (J.tables c i)) :=
  above' (fun y : J.Labellings × (Fin J.count → KL.Stamps) => addsAt s (framesOf y.1) y.2) (fun y => back_at s (framesOf y.1) y.2) (·.1)

abbrev simulatorAfter : ServiceSimulator ((jointInterface r₀.sites.iop).also K.Labellings) (List (Option ℕ × ℕ)) (List ℕ) := let s := crew places blank 0
  Joint.simulator (A := _ × K.Labellings) (turnsAt r₀.sites) (addsAfter s) (readAbove (readSites r₀.sites.iop))
    (VerifiableInference.ServiceSimulator.after (I := (fleet s).face) (thenMake (J := r₀.sites) first) fun y => (modelAt places blank (framesOf y.1) y.2).simulatorFrom)

variable {blank first} (c : Fin (r.last + 1)) (fit : r₀.sites.Fit) (quiet₀ : blank.Quiet) (secrets : r.sites.Secrets)
include fit

theorem after_usual : Bits.UsualBits (simulatorAfter places blank first) := by
  let s := crew places blank 0
  have fine : Fine (addsAfter s) (2 ^ 70) := fine_above fun y => fine_at s _ y.2 fit
  have good := KL.Final.LateSlots.after (M := (fleet s).face.Mode) (P := (fleet s).face.Published) (thenMake (J := r₀.sites) first) (join := fun m _ c => m.2.map fun _ => (c, List.range c.length))
    fun y table => model_good places blank (framesOf y.1) y.2 table
  exact byKernel% (Joint.simulator_usual (A := _ × K.Labellings) (turnsAt r₀.sites) (readAbove (readSites r₀.sites.iop)) fine good
    (tell' := fun m _ c => m.2.map fun _ => (c, List.range c.length)) (fun | _, ⟨_, none⟩ | _, ⟨_, some _⟩ => rfl) fun | ⟨_, none⟩, _ | ⟨_, some _⟩, _ => rfl)

include quiet₀

theorem after_cross (short : first.QueryBound (2 ^ 32)) (t : StepCount) : ZeroKnowledgeBy (simulatorAfter places blank first)
    (Service.after first none fun x => innerWith (J := r.sites) x secrets c) (r.sites.leak secrets) (r.sites.limits secrets t)
    (wideError r.sites.copies (2 ^ 32 + K.count * 2 ^ 42) t + 1 / 2 ^ 250 + 1 / 2 ^ 250) := by
  let s := crew places secrets c
  have few : (thenMake (J := r.sites) first).QueryBound (2 ^ 32 + K.count * 2 ^ 42) :=
    VerifiableInference.ManyProofsKit.qb_bind ((first.queryBound_toSrc _).2 short) fun x => done_few (making_few (framesOf (J := r.sites) x)) _
  have w := FlashProve.Compiler.After.Wide.hides (I := (fleet s).face) few fun y => wide_cross places c fit quiet₀ secrets t (framesOf (J := r₀.sites) y.1) y.2
    (n := 2 ^ 32 + K.count * 2 ^ 42) (by have : K.count ≤ _ := count_le fit; omega)
  have y := transfer (A := _ × K.Labellings) (τ := turnsAt r.sites) (read := readAbove (readSites r.sites.iop)) (X := addsAfter s)
    (Z := Service.after (ruledFirst first) none fun x => innerWith (J := r.sites) x secrets c) (admits := (r.sites.limits secrets 0).admits) (leak := r.sites.leak secrets)
    (Z' := VerifiableInference.Service.after (I := FlashProve.Compiler.Joint.ownFace (Turned s) (Firsts r.sites) ℕ) (thenMake (J := r.sites) first) fun y => sourceAt s (framesOf y.1) secrets y.2)
    (fine_above fun y => fine_at s _ y.2 (byKernel% fit)) (keeps_above fun y => keeps_at s _ secrets y.2) (own_all (H := r.sites.provers secrets c) (secrets := secrets.own))
    (fun h => starts_above (e := fun x => (x, fun i => ((framesOf (J := r.sites) x).own i).made h)) (fun _ => rfl)
      (by simp only [thenMake, run_bind', Src.run_step, PMF.pure_bind, run_done, run_ruledFirst, RandomizedAlgorithm.run_toSrc, Frames.making_eq]; rfl)
      fun x => starts_at s (framesOf x) secrets h) (told_at s secrets) (t := t) (ε := wideError r.sites.copies (2 ^ 32 + K.count * 2 ^ 42) t)
    (sim := byKernel% (VerifiableInference.ServiceSimulator.after (I := (fleet (crew places blank 0)).face) (thenMake (J := r₀.sites) first)
      fun y => (modelAt places blank (framesOf y.1) y.2).simulatorFrom)) (byKernel% w)
  exact near_first (fun h e => by rw [run_ruledFirst, e]) (byKernel% y)

end Proofs.BlindSites
