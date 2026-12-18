-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Argument.Alone
import Proofs.Own.System
import Proofs.Steps.hides

/-! The system at any score: its proofs pass and hide. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Argument
open Statements Proofs.Prover Proofs.Serves Proofs.Steps Proofs.Wrapper
abbrev Text := List Token × List Token

section
variable {Pf : Type}
def watcher : MaliciousVerifier Pf → InstanceVerifier Text Pf
  | .stop => .stop
  | .query q next => .query q fun a => watcher (next a)
  | .sample b next => .sample b fun a => watcher (next a)
  | .requestProof next => .requestProof fun x π => watcher (next x π)
theorem bound_watcher (V : MaliciousVerifier Pf) (n) : (watcher V).QueryBound n ↔ V.QueryBound n := by
  induction V generalizing n <;> cases n <;> simp [watcher, InstanceVerifier.QueryBound, MaliciousVerifier.QueryBound, *]
def textView (v : InstanceView Commitment Text Pf) : View Pf := ⟨v.key, v.proofs, v.trace, v.randomDraws⟩

theorem steps_told {A B} (S : Simulator A B Pf) (told : List Token → List Token → B) (chooser) (V : MaliciousVerifier Pf) : ∀ k v s,
    simulatedSteps S told chooser V k (textView v) s = ((watcher V).steps (fun _ => PMF.uniformOfFintype _) S.answerQuery
      (fun s x _ => S.simulateProof s x (told x.1 x.2)) (fun v => (chooser (textView v)).map (·, ())) k v s).map textView := by
  induction V with
  | stop => intro k v s; simp only [InstanceVerifier.steps, watcher, simulatedSteps]; exact (PMF.pure_map ..).symm
  | query q next ih => intro k v s; simp only [InstanceVerifier.steps, watcher, simulatedSteps, bind, PMF.map_bind, ← ih]; rfl
  | sample b next ih => intro k v s; simp only [InstanceVerifier.steps, watcher, simulatedSteps, bind, PMF.map_bind, ← ih]; rfl
  | requestProof next ih =>
    rintro (_ | k) v s <;> simp only [InstanceVerifier.steps, watcher, simulatedSteps]
    · exact (PMF.pure_map ..).symm
    rcases e : chooser (textView v) with _ | x
    · exact (PMF.pure_map ..).symm
    · simp only [Option.map_some, bind, PMF.map_bind, ← ih]; rfl

theorem run_realSteps (system : ArgumentSystem) (h : Hash) (chooser w r) (V : MaliciousVerifier system.Proof) : ∀ n view,
    (realSteps system chooser w r V n view).run h = simulatedSteps (PublicParameters := Empty)
      ⟨Unit, nofun, fun _ q => PMF.pure (h q, ()), fun _ x _ => ((system.prove w r x.1 x.2).run h).map (·, ())⟩ (fun _ _ => ()) chooser V n view () := by
  induction V with
  | stop => intro n view; simp only [realSteps, simulatedSteps, RandomizedAlgorithm.run_pure]
  | query q next ih => intro n view; simp only [realSteps, simulatedSteps, RandomizedAlgorithm.run, PMF.pure_bind, ih]
  | sample b next ih => intro n view; simp only [realSteps, simulatedSteps, RandomizedAlgorithm.run, ih]
  | requestProof next ih =>
    rintro (_ | n) view <;> simp only [realSteps, simulatedSteps, RandomizedAlgorithm.run_pure]
    cases chooser view with
    | none => rfl
    | some x => simp only [RandomizedAlgorithm.bind_eq, RandomizedAlgorithm.run_bind, ih, PMF.bind_map]; rfl
end

variable {P : HolographicProtocol} {H : HonestProvers P}
abbrev asked (x : Text) (bits : ℕ) : ProofRequest := ⟨x.1.tail, x.2, x.1.headD 0, bits⟩
def outOf (p : P.BatchLayout) (bits : Option ℕ) (o : Option Own) : P.Proof × ℕ × Bytes := o.elim ((p, {}, .empty), 0, []) fun o => ((p, o.1), bits.getD 0, o.2)
def toldBits (alone : Text → P.BatchLayout) (s : P.Secrets) (x : Text) : Option ℕ := let b := P.bits (alone x) s.1 s.2 x.1 x.2
  if P.Holds (alone x) s.1 s.2 (asked x b) then some b else none

theorem run_prove (h s ρ) (x : Text) : (H.system.prove s ρ x.1 x.2).run h =
    (realProve H s h ρ (H.alone x) ((toldBits H.alone s x).map (asked x))).map (outOf (H.alone x) (toldBits H.alone s x)) := by
  obtain ⟨w, g⟩ := s
  by_cases ok : P.Holds (H.alone x) w g (asked x (P.bits (H.alone x) w g x.1 x.2))
  · rw [show toldBits H.alone (w, g) x = _ from if_pos ok]
    refine (congrArg (RandomizedAlgorithm.run h) (if_pos ok)).trans ((RandomizedAlgorithm.run_bind ..).trans (.symm ((PMF.map_comp some _ _).trans ?_)))
    generalize RandomizedAlgorithm.run h _ = a; rfl
  · rw [show toldBits H.alone (w, g) x = _ from if_neg ok]
    exact (congrArg (RandomizedAlgorithm.run h) (if_neg ok)).trans (PMF.pure_map (outOf (H.alone x) none) none).symm

theorem run_drawn (h : Hash) : H.system.sampleCommitmentRandomness.run h = salted H.sampleTape 32 h := by
  change RandomizedAlgorithm.run (α := H.Tape × Salts) h (do pure (← H.sampleTape, ← drawSalts 32)) = _
  simp only [salted, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure]
  generalize drawSalts 32 = d
  rfl

theorem commit_eq (h s) (ρ : H.Tape × Salts) : (H.system.commit s ρ).evaluate h = ((H.commitOutputs s ρ.1 none ρ.2 ρ.2).evaluate (ruledHash h)).1.commitment :=
  (release_commitments H s h ρ.1 none ρ.2 ρ.2).1.symm

/-- The system with other names for secrets and words in front of the prompts. -/
def behind (H : HonestProvers P) {W} (sec : W → P.Secrets) (tag : List Token → List Token) (next : W → List Token → Option Token) : ArgumentSystem :=
  { H.system with
    Weights := W, publicParameters _ := (), nextToken := next
    commit w := H.system.commit (sec w), prove w ρ x := H.system.prove (sec w) ρ (tag x), verify C x := H.system.verify C (tag x) }

variable (sim : ServiceSimulator (First P) (List (Option ℕ × ℕ)) (List ℕ))
def textSim (alone : Text → P.BatchLayout) (tag : List Token → List Token) : Simulator Unit (Option ℕ) (P.Proof × ℕ × Bytes) where
  State := sim.State × ℕ
  start _ k := (sim.start k).map fun y => (y.1, y.2.2, 0)
  answerQuery := simAnswer sim
  simulateProof z x b := (simProve sim z (alone (tag x.1, x.2)) (Encodable.encode x) (b.map (asked (tag x.1, x.2)))).map fun o => (outOf (alone (tag x.1, x.2)) b o.1, o.2)

theorem behind_hides (classes : H.scoresToTry = scoreIn) {W} (sec : W → P.Secrets) (tag next) {N} {ζ : ℕ → ℕ → ℝ≥0∞}
    (zk : ∀ s n, ∀ k ≤ N, ZeroKnowledgeBy sim (firstService H s) (firstLeak H s) ⟨P.Admitted, k, n, k⟩ (ζ n k))
    (fair : ∀ (s : P.Secrets) x b c, P.Holds (H.alone x) s.1 s.2 (asked x b) → P.Admitted (H.alone x) [sent c (asked x b)] ∧ Right s (H.alone x) (asked x b)) :
    ZeroKnowledge (behind H sec tag next) (textSim sim H.alone tag) (fun w x y => toldBits H.alone (sec w) (tag x, y)) N ζ := by
  intro w chooser V n k bound few simulated
  let D : Dress P Commitment Text (P.Proof × ℕ × Bytes) := ⟨fun C _ => C, fun x => H.alone (tag x.1, x.2), Encodable.encode, fun _ c => (Encodable.decode c).getD default, by simp,
    fun x => (toldBits H.alone (sec w) (tag x.1, x.2)).map (asked (tag x.1, x.2)), fun x => outOf (H.alone (tag x.1, x.2)) (toldBits H.alone (sec w) (tag x.1, x.2))⟩
  let E (v : InstanceView Commitment Text (P.Proof × ℕ × Bytes)) := (chooser (textView v)).map (·, ())
  have b : simulated = ((D.ideal sim (fun c => watcher (V c)) E k).map textView).toOuterMeasure :=
    congrArg PMF.toOuterMeasure ((PMF.bind_map ..).trans (.trans (congrArg _ (funext fun y => steps_told _ _ _ _ k { key := y.1 } _)) (PMF.map_bind ..).symm))
  have z := D.hides sim classes (zk (sec w) n k few) (fun c => watcher (V c)) E (fun c => (bound_watcher ..).2 (bound c)) (f := textView)
    (real := realExperiment (behind H sec tag next) V chooser w k) (fun v x u _ r m => by
      obtain ⟨b, m', rfl⟩ := Option.map_eq_some_iff.1 m
      obtain ⟨ok, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 m'
      exact fair _ _ _ _ ok) fun h => by
      refine (RandomizedAlgorithm.run_bind ..).trans ((congrArg (PMF.bind · _) (run_drawn (H := H) h)).trans (.trans (congrArg _ (funext fun ρ => ?_)) (PMF.map_bind ..).symm))
      rw [RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, run_realSteps]
      erw [commit_eq (H := H)]
      refine (steps_told _ _ _ _ k { key := _ } _).trans (congrArg (fun p => PMF.map _ (InstanceVerifier.steps _ _ p _ _ _ _ _)) (funext₃ fun _ x _ => ?_))
      exact (congrArg (PMF.map _) (run_prove (H := H) h (sec w) ρ (tag x.1, x.2))).trans (PMF.map_comp ..)
  rw [b]
  exact ⟨z.1, (PMF.toOuterMeasure_map_apply ..).trans z.2⟩

variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} [Proofs.KnownFormats scope] [Proofs.KnownOutputs scope] [Proofs.KnownVerdicts scope] {files : ParsedVerifierDescription scope}

theorem right_of [files.Faithful] {s : files.iop.Secrets} {p r} (a : files.iop.Admitted p [⟨r.prompt, r.output, 0⟩]) (ok : files.iop.Holds p s.1 s.2 r) : Right s p r :=
  ⟨ok.2.1, lt_of_lt_of_le a.1.1 (show (if _ then _ else _) ≤ _ by split; exacts [Nat.div_le_self .., le_rfl]), ok.2.2.trans (first_verdict files _ _ _ _ _ _ a ok.2.1)⟩

omit [KnownFormats scope] [KnownOutputs scope] [KnownVerdicts scope] in
theorem told_eq (alone : Text → files.iop.BatchLayout) (s : files.iop.Secrets) : ∀ x : Text, toldBits alone s x =
    if files.iop.Allows (alone x) x.1 ∧ files.iop.ValidOutput s.1 x.1 x.2 then some (files.iop.bits (alone x) s.1 s.2 x.1 x.2) else none
  | ([], _) => (if_neg fun k => Nat.lt_irrefl 0 k.2.1.1.2.2.2.1).trans (if_neg fun k => Nat.lt_irrefl 0 k.2.1.2.2.2.1).symm
  | (_ :: _, _) => if_congr (and_congr_right' (and_iff_left rfl)) rfl rfl

omit [KnownFormats scope] [KnownOutputs scope] [KnownVerdicts scope] in
theorem room {own} (plans : ProverSetup files own) {s : files.iop.Secrets} {p b} : ∀ {x : Text}, files.iop.Holds p s.1 s.2 (asked x b) → files.iop.Admitted (plans.alone x) [⟨x.1.tail, x.2, 0⟩]
  | ([], _), k => (Nat.lt_irrefl 0 k.2.1.1.2.2.2.1).elim
  | (_ :: _, _), k => plans.hasRoom _ _ k.2.1.1

attribute [local irreducible] drawSalts withWorkFallback in
theorem plans_hide (contents alone tag) : ∃ S : Simulator Unit (Option ℕ) (files.iop.Proof × ℕ × Bytes), ∀ plans : ProverSetup files, plans.description = contents → plans.alone = alone →
    ∀ {W} (sec : W → _) next, ZeroKnowledge (behind plans.provers sec tag next) S (fun w x y => toldBits alone (sec w) (tag x, y)) plans.provers.onlineRunsPerCopy
      fun n k => firstBound k (n + k + 3 * 2 ^ 52) (most files) := by
  obtain ⟨sim, zk⟩ := first_service (files := files) contents
  refine ⟨textSim sim alone tag, ?_⟩
  rintro plans same rfl W sec next
  have := plans.faithful
  let plans' : ProverSetup files := { plans with scoresToTry := scoreIn }
  exact behind_hides (H := plans'.provers) sim rfl sec tag next (fun s n k few => zk plans' s same n k k few)
    fun s x b c ok => ⟨admitted_nonce files _ _ _ _ (room plans ok), right_of (room plans ok) ok⟩

set_option exponentiation.threshold 400 in
theorem firstBound_general (b n k : ℕ) : firstBound k (n + k + 3 * 2 ^ 52) b ≤ 17 / 16 * generalZeroKnowledgeError b 0 k (n + k + 2 ^ 54) := by
  have a : keyedBound 0 k (n + k + 3 * 2 ^ 52) b ≤ generalZeroKnowledgeError b 0 k (n + k + 2 ^ 54) := by
    rw [generalError_eq]; exact add_le_add_left (linkBound_mono (by omega)) _
  have e : (17 / 16 : ℝ≥0∞) = 1 + 1 / 16 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]; norm_num
  rw [firstBound, add_right_comm, e, add_mul, one_mul]
  refine add_le_add a (le_trans ?_ (mul_le_mul_right (le_trans le_add_self (le_self_add.trans (le_self_add.trans le_self_add))) _))
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_one, ENNReal.toReal_natCast]
  have u : (0 : ℝ) ≤ n := n.cast_nonneg
  have v : (0 : ℝ) ≤ k := k.cast_nonneg
  have w : (0 : ℝ) ≤ b := b.cast_nonneg
  push_cast
  linarith [mul_nonneg u v, mul_nonneg v v, mul_nonneg v w, mul_nonneg (mul_nonneg v v) w]

theorem ZeroKnowledge.mono {S B sim} {told : _ → _ → _ → B} {N N'} {ζ ζ' : ℕ → ℕ → ℝ≥0∞} (z : ZeroKnowledge S sim told N ζ) (few : N' ≤ N) (le : ∀ n, ∀ k ≤ N', ζ n k ≤ ζ' n k) :
    ZeroKnowledge S sim told N' ζ' := fun w c V n k b m => (z w c V n k b (m.trans few)).imp_left (·.trans (le n k m))

end Proofs.Argument
