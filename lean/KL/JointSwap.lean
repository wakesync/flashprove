-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JointSwap.lean: a world that is picked by IDs which it makes itself is near its twin, if each fixed one is. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. Parts adapted from cslib (Copyright (c) 2026 Samuel Schlesinger; Apache-2.0), modified by Anthropic, December 2026. -/
import KL.JointTurned
import KL.KitsFleet
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint
open VerifiableInference Prob Posting Function Ride Star HashCore HashCore.ZK
open Equiv (Perm)
local notation "RA" => RandomizedOracleAlgorithm
local notation "Bytes" => Compiler.Bytes
local notation "Seal" => HasUse [6, 23, 24, 26]
variable {α : Type}
/-- The program with other inputs and answers. -/
def through (π : BitString → BitString) (post : BitString → Perm Digest) : RA α → RA α
  | .done a => .done a
  | .sample n k => .sample n fun i => through π post (k i)
  | .query y k => .query (π y) fun d => through π post (k (post y d))
theorem through_run (π post h) : ∀ a : RA α, (through π post a).run h = a.run fun y => post y (h (π y))
  | .done _ => rfl
  | .sample _ k => congrArg (PMF.bind _) (funext fun i => through_run π post h (k i))
  | .query _ k => through_run π post h (k _)
theorem uniform_perm {X : Type} [Fintype X] [Nonempty X] (e : Perm X) : (PMF.uniformOfFintype X).map e = PMF.uniformOfFintype X := PMF.ext fun x => by
  rw [PMF.map_apply, tsum_eq_single (e.symm x) fun y ne => if_neg fun c => ne (by simp [c])]; simp
theorem through_law {π} (one : Injective π) (post) : ∀ (a : RA α) (T : Ans), lrun (through π post a) T = lrun a fun y => (T (π y)).map (post y)
  | .done _, _ => rfl
  | .sample _ k, T => congrArg (PMF.bind _) (funext fun i => through_law one post (k i) T)
  | .query y k, T => by
    simp only [through, lrun, askL, fun d => through_law one post (k d)]
    cases T (π y); swap; · simp only [Option.map_some, PMF.pure_bind]
    simp only [Option.map_none, PMF.bind_map]
    conv_rhs => rw [show unif Digest = (unif Digest).map (post y) by convert (uniform_perm (post y)).symm, PMF.bind_map]
    refine congrArg _ (funext fun d => congrArg (lrun (k (post y d))) (funext fun z => ?_))
    by_cases c : z = y; exacts [by simp [c], by simp [c, one.ne c]]
abbrev Naming := Bytes × Digest × Bytes × Digest × Bytes
def Naming.input (z : Naming) : BitString := chainInput zeros "batch" (z.1 ++ digestBytes z.2.1 ++ z.2.2.1 ++ digestBytes z.2.2.2.1 ++ z.2.2.2.2)
def Naming.Long (z : Naming) : Prop := z.2.2.1.length = 130 ∧ z.2.2.2.2.length = 64
variable (σ : Perm Digest)
def Naming.moved (z : Naming) : Naming := (z.1, σ z.2.1, z.2.2.1, σ z.2.2.2.1, z.2.2.2.2)
def renamed (y : BitString) : BitString := if c : ∃ z : Naming, z.Long ∧ y = z.input then (c.choose.moved σ).input else y
def madeAs (y : BitString) : Perm Digest := if HasUse [7] y then σ else 1
def turned (h : Hash) : Hash := fun y => madeAs σ y (h (renamed σ⁻¹ y))
theorem moved_at {z : Naming} (l : z.Long) : renamed σ z.input = (z.moved σ).input := by
  have c : ∃ z' : Naming, z'.Long ∧ z.input = z'.input := ⟨z, l, rfl⟩
  have fit : Ride.Fit "batch" := by simp [Ride.Fit]; decide
  obtain ⟨l', e⟩ := c.choose_spec
  rw [renamed, dif_pos c]; generalize c.choose = z' at l' e
  obtain ⟨e, v⟩ := List.append_inj' (chainInput_inj length_zeros length_zeros fit fit e).2.2 (l.2.trans l'.2.symm)
  obtain ⟨e, b⟩ := List.append_inj' e (by simp only [length_digestBytes]); obtain ⟨e, u⟩ := List.append_inj' e (l.1.trans l'.1.symm); obtain ⟨e, a⟩ := List.append_inj' e (by simp only [length_digestBytes])
  rw [Naming.moved, Naming.moved, e, u, v, CodeToy.digestBytes_injective a, CodeToy.digestBytes_injective b]
theorem moved_back (y) : renamed σ (renamed σ⁻¹ y) = y := by
  by_cases c : ∃ z : Naming, z.Long ∧ y = z.input
  · obtain ⟨z, l, rfl⟩ := c; rw [moved_at _ l, moved_at (z := z.moved _) _ l]; simp [Naming.moved]
  rw [show renamed σ⁻¹ y = y from dif_neg c]; exact dif_neg c
theorem not_use {l t x} (lt : t < 128) (off : ∀ u ∈ l, u < 128 ∧ u ≠ t) : ¬HasUse l (hashInput t x) := fun ⟨u, m, _, e⟩ => (off u m).2 (hashInput_inj lt (off u m).1 e).1.symm
theorem moved_use {l y} (u : HasUse l y) (off : ∀ u ∈ l, u < 128 ∧ u ≠ 2 := by decide) : renamed σ y = y := dif_neg fun ⟨_, _, e⟩ => not_use (by decide) off (e ▸ u :)
theorem isTurned (h) : Turned σ h (turned σ h) :=
  ⟨fun x => have u : HasUse [7] (bitsOfBytes (tagged 7 x)) := ⟨7, .head _, x, rfl⟩; by rw [turned, moved_use _ u, madeAs, if_pos u], fun a c u c' v l l' => by
    rw [turned, madeAs, if_neg (by exact not_use (by decide) (by decide))]
    exact congrArg h ((congrArg _ (moved_at σ (z := (a, c, u, c', v)) ⟨l, l'⟩).symm).trans (moved_back σ⁻¹ _)), fun y u v => by
    rw [turned, madeAs, if_neg fun ⟨_, m, x, e⟩ => u x (List.mem_singleton.1 m ▸ e), show renamed _ y = y from dif_neg fun ⟨_, _, e⟩ => v _ e]; rfl⟩
variable {I : Interface} (f : I.BatchFile → I.BatchFile) (g : I.Part → I.Part) (sched : ServiceView I → Option (VerifiableInference.Batch I.Mode))
/-- The adversary behind one that moves inputs, answers and files. -/
def swapped : Adversary I → ℕ → ServiceView I → Posting.Tree I (ServiceView I)
  | .stop, _, v | .nextBatch _, 0, v => .stop v
  | .query x next, k, v => .query (renamed σ⁻¹ x) fun d => swapped (next (madeAs σ x d)) k { v with queryLog := v.queryLog ++ [(x, madeAs σ x d)] }
  | .sample b next, k, v => .sample b fun d => swapped (next d) k { v with randomSamples := v.randomSamples ++ [d.val] }
  | .nextBatch next, k + 1, v => (sched v).elim (.stop v) fun b => .nextBatch v b fun y => let z := (y.1, f y.2.1, y.2.2); swapped (next z) k { v with batches := v.batches ++ [z] }
  | .askPart t a next, k, v => .askPart t a fun p => swapped (next (p.map g)) k { v with parts := v.parts ++ [(t, a, p.map g)] }
variable {σ f g sched}
theorem swapped_ok {ok} (fits : ∀ v, ∀ b ∈ sched v, ok b) : ∀ (D : Adversary I) k v q p s, D.Bounded q p s → (swapped σ f g sched D k v).Batches ok ∧ (swapped σ f g sched D k v).erase.Bounded q p s
  | .stop, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _ => by simp only [swapped]; exact ⟨trivial, trivial⟩
  | .sample _ next, k, _, _, _, _, b => have ih d v := swapped_ok fits (next d) k v _ _ _ (b d); ⟨fun d => (ih ..).1, fun d => (ih ..).2⟩
  | .query x next, k, _, _, _, _, b => have ih d v := swapped_ok fits (next d) k v _ _ _ (b.2 d); ⟨fun d => (ih ..).1, b.1, fun d => (ih ..).2⟩
  | .askPart _ _ next, k, _, _, _, _, b => have ih d v := swapped_ok fits (next d) k v _ _ _ (b.2.2 d); ⟨fun d => (ih ..).1, b.1, b.2.1, fun d => (ih ..).2⟩
  | .nextBatch next, k + 1, v, _, _, _, b => by
    have ih d v := swapped_ok fits (next d) k v _ _ _ (b d)
    rw [swapped]; cases e : sched v; exacts [⟨trivial, trivial⟩, ⟨⟨fits v _ e, fun _ => (ih ..).1⟩, fun _ => (ih ..).2⟩]
theorem swapped_out {h c m} (k : Follows h (turned σ h) c f g m) (a) : ∀ (D : Adversary I) n v s, (∀ y, c.laid s y ≠ none → Seal y) →
    ((c.world a).steps sched D n v (m s)).run (turned σ h) = ((swapped σ f g sched D n v).out (c.world a) n s).run h
  | .stop, _, _, _, _ | .nextBatch _, 0, _, _, _ => by simp only [swapped]; rfl
  | .sample _ next, _, _, _, u => congrArg (PMF.bind _) (funext fun i => swapped_out k a (next i) _ _ _ u)
  | .query x next, n, v, s, u => by
    refine ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (run_ask ..)).trans (PMF.pure_bind ..))).trans (Eq.symm (((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (run_ask ..)).trans (PMF.pure_bind ..))).trans ?_))
    have e : madeAs σ x ((c.laid s (renamed σ⁻¹ x)).getD (h (renamed σ⁻¹ x))) = (c.laid (m s) x).getD (turned σ h x) := by
      rw [k.laid, turned]
      by_cases shut : Seal x
      · obtain ⟨t, mem, z, rfl⟩ := id shut
        rw [moved_use _ shut, madeAs, if_neg (by exact not_use (by clear shut; revert t; decide) (by clear shut; revert t; decide))]; rfl
      rw [by_contra (mt (u x) shut), show c.laid s _ = none from by_contra fun c => shut ((moved_use σ (u _ c)).symm.trans (moved_back σ x) ▸ u _ c)]; rfl
    dsimp only; rw [e]; exact (swapped_out k a (next _) _ _ _ u).symm
  | .nextBatch next, n + 1, v, s, u => by
    rw [swapped, World.steps]
    obtain _ | b := sched v; · rfl
    exact ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (k.batch s b)).trans (PMF.bind_map ..))).trans ((bind_on fun y w => swapped_out k a (next _) _ _ _ ((k.seals s u).1 b y w)).trans (Ride.run_bind ..).symm)
  | .askPart t x next, n, v, s, u => ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (k.part s t x)).trans (PMF.bind_map ..))).trans ((bind_on fun y w => swapped_out k a (next _) _ _ _ ((k.seals s u).2 t x y w)).trans (Ride.run_bind ..).symm)
variable {k : ℕ} {Ω : Type} (f : Perm Digest → I.BatchFile → I.BatchFile) (g : Perm Digest → I.Part → I.Part) (files : Perm Digest → I.Published → I.Published) (read : I.Published → Fin k → Digest) (draw : RA Ω)
/-- IDs and worlds follow a permutation, and each world shows the IDs. -/
structure Swaps (ids : Ω → DeterministicOracleAlgorithm (Fin k → Digest)) (c : (Fin k → Digest) → Star.Layer I) (a : ∀ d, Ω → RA (Commitment × I.Published × (c d).State)) : Prop where
  ids_eq : ∀ (σ : Perm Digest) h h' ω, Turned σ h h' → (ids ω).evaluate h' = σ ∘ (ids ω).evaluate h
  follows : ∀ (σ : Perm Digest) h h' d, Turned σ h h' → ∃ m, Follows h h' (c d) (f σ) (g σ) m ∧ ∀ ω ∈ (lawOf draw).support, (a d ω).run h' = ((a d ω).run h).map fun y => (y.1, files σ y.2.1, m y.2.2)
  shows : ∀ h d, ∀ ω ∈ (lawOf draw).support, ∀ y ∈ ((a d ω).run h).support, read y.2.1 = (ids ω).evaluate h ∧ ∀ x, (c d).laid y.2.2 x = none
variable {f g files read draw} {limits : Limits I.Mode} (run : Run I limits) {pick : (Fin k → Digest) → Fin k → Digest}
local notation "Pr" => VerifiableInference.Prob
theorem swap_le {ids ids' c c' a a'} (one : Swaps f g files read draw ids c a) (two : Swaps f g files read draw ids' c' a') (quiet : draw.QueryBound 0) {e} (else' : ∀ d, ¬Injective d → pick d = e) {ε}
    (near : ∀ d, Below ((c d).world (draw.bind (a d))) ((c' d).world (draw.bind (a' d))) limits ε) (E) : let X (W : World RA I) := W.experiment run.scheduler run.adversary run.batchCount
    Pr (draw.bind fun ω => (ids ω).asExperimentStep.bind fun d => X ((c (pick d)).world (a _ ω))) E ≤ Pr (draw.bind fun ω => (ids' ω).asExperimentStep.bind fun d => X ((c' (pick d)).world (a' _ ω))) E + 2 * ε := by
  intro X
  obtain ⟨o, κ, turns⟩ : ∃ (o : Fin k → Digest) (κ : _ → Perm Digest), ∀ d, Injective d → κ d ∘ d = o := by
    by_cases some : ∃ o : Fin k → Digest, Injective o; swap; · exact ⟨e, 1, fun d u => absurd ⟨d, u⟩ some⟩
    obtain ⟨o, u⟩ := some
    choose! κ w using fun (d : Fin k → Digest) (v : Injective d) => Equiv.Perm.exists_extending_pair d o v u
    exact ⟨o, κ, fun d v => funext (w d v)⟩
  let S : Set (ServiceView I) := {v | Injective (read v.published)}
  let root (ρ : Perm Digest) id p := let σ := ρ * κ (read p); swapped σ (f σ) (g σ) run.scheduler (run.adversary id (files σ p)) run.batchCount { commitment := id, published := files σ p }
  have first {α β} h (d : DeterministicOracleAlgorithm α) (k : α → RA β) : (d.asExperimentStep.bind k).run h = (k (d.evaluate h)).run h := by rw [Ride.run_bind, Ride.run_step, PMF.pure_bind]
  have law h : draw.run h = lawOf draw := run_quiet h (fun _ _ => false) _ quiet
  have parts {ids c a} (w : Swaps f g files read draw ids c a) : Pr (draw.bind fun ω => (ids ω).asExperimentStep.bind fun d => X ((c (pick d)).world (a _ ω))) E = Pr (X ((c e).world (draw.bind (a e)))) (E \ S) +
      expect (PMF.uniformOfFintype (Perm Digest)) fun ρ => let W := (c (pick (ρ ∘ o))).world (draw.bind (a _)); Pr (W.start.bind fun s => (root ρ s.1 s.2.1).out W run.batchCount s.2.2) (E ∩ S) := by
    have seen h d ω (m : ω ∈ (lawOf draw).support) v (u : v ∈ ((X ((c d).world (a d ω))).run h).support) : v ∈ S ↔ Injective ((ids ω).evaluate h) := by
      obtain ⟨y, p, q⟩ := mem_bind u; rw [← (w.shows h d ω m y p).1, show (v ∈ S) = Injective (read v.published) from rfl, Kits.published_eq _ _ _ _ q]
    have none {μ : PMF (ServiceView I)} {F} (u : ∀ v ∈ μ.support, v ∉ F) : eventProbability μ F = 0 := (PMF.toOuterMeasure_apply_eq_zero_iff ..).2 (Set.disjoint_left.2 u)
    have split (Y : RA (ServiceView I)) : Pr Y E = Pr Y (E \ S) + Pr Y (E ∩ S) := by
      simp only [prob_eq_lrun, pr_eq_expect, ← expect_add]; exact expect_congr _ fun x => by by_cases x ∈ E <;> by_cases x ∈ S <;> simp [*]
    have on' {F G : Ω → ℝ≥0∞} (u : ∀ ω ∈ (lawOf draw).support, F ω = G ω) : expect (lawOf draw) F = expect (lawOf draw) G := (expect_mono_support _ fun ω m => (u ω m).le).antisymm (expect_mono_support _ fun ω m => (u ω m).ge)
    rw [split]; congr 1
    · refine MeasureTheory.lintegral_congr fun h => ?_
      rw [show X ((c e).world (draw.bind (a e))) = draw.bind fun ω => X ((c e).world (a e ω)) from (Ride.assoc ..).trans (congrArg _ (funext fun ω => congrArg _ (funext fun _ => Kits.steps_start ((c e).world (a e ω)) ..)))]
      simp only [Ride.run_bind h _ draw, first, law, event_bind]
      refine on' fun ω m => ?_
      by_cases u : Injective ((ids ω).evaluate h); swap; · rw [else' _ u]
      exact (none fun v p q => q.2 ((seen h _ ω m v p).2 u)).trans (none fun v p q => q.2 ((seen h _ ω m v p).2 u)).symm
    have same (Y : RA (ServiceView I)) (σ : Perm Digest) F : Pr Y F = Pr (through (renamed σ⁻¹) (madeAs σ) Y) F := by rw [prob_eq_lrun, prob_eq_lrun, through_law (LeftInverse.injective (moved_back σ))]; rfl
    have free : (CodeToy.uniform (Perm Digest)).QueryBound 0 := fun _ => trivial
    rw [← expect_const (PMF.uniformOfFintype (Perm Digest)) (Pr _ _), expect_congr _ fun σ => same _ σ _, ← KL.law_uniform, ← prob_quiet free, ← prob_quiet free]
    refine MeasureTheory.lintegral_congr fun h => ?_
    have law' := (run_quiet h (fun _ _ => false) _ free).trans (KL.law_uniform _)
    simp only [Layer.world, Ride.assoc, Ride.run_bind h _ (CodeToy.uniform _), through_run, Ride.run_bind _ _ draw, law, law', first]
    rw [PMF.bind_comm, PMF.bind_comm (PMF.uniformOfFintype _), event_bind, event_bind]
    refine on' fun ω m => ?_
    conv_lhs => rw [← uniform_perm (Equiv.mulRight (κ ((ids ω).evaluate h))), PMF.bind_map]
    rw [event_bind, event_bind]
    refine expect_congr _ fun ρ => ?_
    let σ := ρ * κ ((ids ω).evaluate h); have t := isTurned σ h
    have out d b : ((a d ω).bind fun s => (root ρ s.1 s.2.1).out ((c d).world b) run.batchCount s.2.2).run h = (X ((c d).world (a d ω))).run (turned σ h) := by
      obtain ⟨μ, u, v⟩ := w.follows σ h _ d t
      refine (Ride.run_bind ..).trans (Eq.symm ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (v ω m)).trans ((PMF.bind_map ..).trans (bind_on fun y p => ?_)))))
      simp only [root, (w.shows h d ω m y p).1]
      exact (swapped_out u _ _ _ _ _ fun x n => absurd ((w.shows h d ω m y p).2 x) n).trans (congrArg (RandomizedOracleAlgorithm.run h) (Kits.out_start ((c d).world b) ..))
    refine Eq.trans ?_ (congrArg (eventProbability · _) (out ..).symm)
    show eventProbability ((X ((c (pick ((ids ω).evaluate (turned σ h)))).world (a _ ω))).run (turned σ h)) _ = _
    by_cases u : Injective ((ids ω).evaluate h); · rw [w.ids_eq σ h _ ω t, ← turns _ u]; rfl
    have no d v p (q : v ∈ E ∩ S) := u (w.ids_eq σ h _ ω t ▸ (seen _ d ω m v p).1 q.2 :).of_comp
    exact (none (no _)).trans (none (no _)).symm
  rw [parts one, parts two]
  refine (add_le_add (near e run _) ((expect_mono _ fun ρ => tree_near (near _).near (root ρ) run.few (fun _ _ => swapped_ok run.fits _ _ _ _ _ _ (run.bounded ..)) _).trans_eq
    ((expect_add ..).trans (congrArg _ (expect_const ..))))).trans_eq (by ring)
end FlashProve.Compiler.Joint
