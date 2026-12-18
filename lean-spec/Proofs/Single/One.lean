-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Argument.System
import Proofs.Earlier.SingleTheorem
import Proofs.Games.ManyToOne
import Proofs.Single.Services
import Proofs.Steps.Complete

/-! The three properties of the compiled protocol as an argument. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Single
open Statements Proofs.Argument Proofs.Prover Proofs.Serves Proofs.Steps Proofs.Games Proofs.Wrapper
variable {P : HolographicProtocol} {Takes : P.BatchLayout → ProofRequest → Prop} (H : P.Secrets → HonestProvers P)

theorem run_commit (h s) : ((P.argument Takes H).commit s).run h = (salted (H s).sampleTape 32 h).map fun ρ =>
    let made := ((H s).commitOutputs s ρ.1 none ρ.2 ρ.2).evaluate (ruledHash h); ((made.1.commitment, made.2.commitment), ⟨s, ρ⟩) := by
  simp only [HolographicProtocol.argument, salted, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind,
    PMF.map_bind, PMF.map_comp, release_commitments]
  generalize drawSalts 32 = d
  rfl

theorem verify_iff {h C C' p r π o} : (decides (α := Unit) do guard (Takes p r); P.checkAll C C' r (p, π) o).evaluate h = true ↔
    Takes p r ∧ (decides (P.checkAll C C' r (p, π) o)).evaluate h = true := by
  simp only [decides_eq, Check.at_bind, Check.at_guard]; split <;> simp [*]

theorem complete {Good : P.Secrets → _} (pass : ∀ s, BatchesPass (H s) s (Good s)) (good : ∀ s p r, Takes p r → Good s p [textOf r]) : (P.argument Takes H).Complete 0 := by
  rintro s ⟨p, r⟩ _ ⟨takes, ok⟩
  refine le_of_eq ((MeasureTheory.lintegral_congr fun h => (PMF.toOuterMeasure_apply_eq_zero_iff ..).2 (Set.disjoint_left.2 fun b m (no : b = false) => ?_)).trans MeasureTheory.lintegral_zero)
  simp only [RandomizedAlgorithm.run_bind, run_commit, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at m
  obtain ⟨_, ⟨ρ, drawn, rfl⟩, π, u, m⟩ := m
  obtain rfl := (PMF.mem_support_pure_iff ..).1 (DeterministicAlgorithm.run_toRandomized .. ▸ m :)
  exact absurd ((verify_iff.2 ⟨takes, (alone_passes (pass s) drawn (good s p r takes) ok u).2⟩).symm.trans no) nofun

theorem binding {E E' ε} (sound : SoundOnRequests P E E' ε) :
    (P.argument Takes H).Binding ⟨fun (C, C') Q => do pure (← E C Q, ← E' C' Q), fun _ _ _ _ _ => ()⟩ fun n n' => ε (n + n') 1 := by
  have rare := (soundOnRequests_iff_rare.1 sound).atOne (Out := (P.BatchLayout × ProofRequest) × Own)
    (bad' := fun h c log o => (decides (α := Unit) do guard (Takes o.1.1 o.1.2); P.checkAll c.1 c.2 o.1.2 (o.1.1, o.2.1) o.2.2).evaluate h = true ∧
      ¬ ∃ i ∈ (do pure (← E c.1 log, ← E' c.2 log) : Option P.Secrets), Takes o.1.1 o.1.2 ∧ P.Holds o.1.1 i.1 i.2 o.1.2)
    (fun o => (⟨[(textOf o.1.2).1], by simp, o.1.2.output⟩, (o.1.1, o.2.1), ⟨slotNumber o.2.1.2.slotString, o.1.2.bits, o.2.2⟩)) fun h c log o ⟨yes, no⟩ => by
      obtain ⟨takes, yes⟩ := verify_iff.1 yes
      obtain ⟨a, b, c, d⟩ := checkAll_iff.1 yes
      refine ⟨decide_eq_true (checkWithoutTexts_iff.1 d), rfl, _, ?_, fun ⟨w, u, g, v, k⟩ => no ⟨(w, g), by rw [u, v]; rfl, takes, a, k⟩⟩
      rw [bothAt, if_pos b]; exact List.mem_filter.2 ⟨.head _, c⟩
  intro n n' State C prover a b
  refine le_trans (le_of_eq ?_) (rare n n' State C a prover b)
  rw [prob_eq]
  refine congrArg chance (funext fun h => ?_)
  simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.map_bind, PMF.pure_map]
  refine congrArg _ (funext fun o => ?_)
  erw [← run_log h (prover o.1.2), PMF.bind_map]
  exact congrArg _ (funext fun _ => (congrArg (PMF.bind · _) (DeterministicAlgorithm.run_toRandomized ..)).trans (PMF.pure_bind ..))

def dress (P : HolographicProtocol) : Dress P (Commitment × Commitment) (P.BatchLayout × ProofRequest) Own where
  key := Prod.mk
  place := (·.1)
  code x := Encodable.encode (x.2.prompt, x.2.output, x.2.score, x.2.bits)
  back p c := let y := (Encodable.decode (α := List ℕ × List ℕ × ℕ × ℕ) c).getD default; (p, ⟨y.1, y.2.1, y.2.2.1, y.2.2.2⟩)
  back_code x := by simp only [Encodable.encodek, Option.getD_some]
  request := (·.2)
  out _ o := o.getD (({}, .empty), [])

variable (sim : ServiceSimulator (First P) (List (Option ℕ × ℕ)) (List ℕ)) (Takes) in
def oneSim : IndexSimulator (P.relation Takes) (Commitment × Commitment) Own where
  State := sim.State × ℕ
  start _ k := (sim.start k).map fun y => ((y.1, y.2.1.1.safeguardCommitment), y.2.2, 0)
  answerQuery := simAnswer sim
  simulateProof z x := (simProve sim z x.1 ((dress P).code x) x.2).map fun o => ((dress P).out x o.1, o.2)

abbrev coded (H : HonestProvers P) : HonestProvers P := { H with scoresToTry := scoreIn }

attribute [local irreducible] drawSalts withWorkFallback in
theorem hides {sim admits N} {ζ ζ' : ℕ → ℕ → ℝ≥0∞} (zk : ∀ s n, ∀ k ≤ N, ZeroKnowledgeBy sim (firstService (coded (H s)) s) (firstLeak (coded (H s)) s) ⟨admits, k, n, k⟩ (ζ n k))
    (fair : ∀ (s : P.Secrets) p r c, Takes p r → P.Holds p s.1 s.2 r → admits p [sent c r] ∧ Right s p r) (le : ∀ n, ∀ k ≤ N, ζ n k ≤ ζ' n k) :
    (P.argument Takes H).Private (steady (oneSim Takes sim)) fun n k => if k ≤ N then ζ' n k else 1 := by
  intro s E valid n k V bound real simulated
  let S := oneSim Takes sim
  have outer {α : Type} (μ : PMF α) (T) : μ.toOuterMeasure T ≤ 1 :=
    (MeasureTheory.measure_mono (Set.subset_univ T)).trans_eq ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _))
  have form : simulated = ((S.start () k).bind fun x => ideal (steady S) E (V x.1) k { key := x.1 } (x.2, [])).toOuterMeasure :=
    congrArg PMF.toOuterMeasure (PMF.bind_map ..)
  refine ⟨?_, form ▸ (PMF.toOuterMeasure_apply_eq_zero_iff ..).2 (Set.disjoint_left.2 fun u m no => no ?_)⟩
  swap
  · obtain ⟨x, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact steady_consistent S E _ k { key := x.1 } x.2 nofun u m
  dsimp only; split
  swap
  · refine iSup_le fun T => max_le (tsub_le_self.trans ?_) (tsub_le_self.trans (outer ..))
    exact (MeasureTheory.lintegral_mono fun _ => outer ..).trans (by simp)
  next few =>
  have b : (dress P).ideal sim V E k = (S.start () k).bind fun x => ideal S E (V x.1) k { key := x.1 } x.2 := .symm ((PMF.bind_map ..).trans rfl)
  refine (?_ : ∀ a, (∀ h, RandomizedAlgorithm.run h a = ((dress P).real (coded (H s)) s V E k h).map id) → statisticalDistance (Prob a) simulated ≤ _) _ fun h => ?_
  · intro a runs
    obtain ⟨near, c⟩ := (dress P).hides sim rfl (zk s n k few) V E bound (fun v x u e r m => by cases m; exact fair s _ _ _ (valid v x u e).1 (valid v x u e).2) runs
    rw [PMF.map_id, b] at near; rw [b] at c
    rw [form, Wrapper.bind_congr_support fun x m => steady_eq S E _ k { key := x.1 } x.2 fun u y =>
      not_not.1 (Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff ..).1 c) ((PMF.mem_support_bind_iff ..).2 ⟨x, m, y⟩))]
    exact near.trans (le n k few)
  rw [PMF.map_id]; refine (RandomizedAlgorithm.run_bind ..).trans ?_
  erw [run_commit, PMF.bind_map]
  refine congrArg _ (funext fun ρ => (Single.run_steps h _ E _ k _).trans (congrArg (fun p => InstanceVerifier.steps _ _ p _ _ _ _ _) (funext₃ fun _ x _ => ?_)))
  exact .symm ((PMF.map_comp some _ _).trans rfl)

variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} [Proofs.KnownFormats scope] [Proofs.KnownOutputs scope] [Proofs.KnownVerdicts scope] {files : ParsedVerifierDescription scope}

theorem first_same {H : HonestProvers P} {c o s} (k : Own.Same H c o s) : firstService H s = firstService (Own.swap H c o) s :=
  congrArg (fun Z : Service P.interface => ({ Z with
      start := do let made ← withWorkFallback P.indexer; let s ← Z.start; pure (s.1, (s.2.1, made), s.2.2)
      ask s i a := do let e ← Z.ask s i a; pure (e.1.map (Prod.map id (·.take 1)), e.2) } : Service (First P))) k.service.symm

theorem own_pass {s} (plans : ProverSetup files {s}) : BatchesPass plans.provers s (admittedTexts files.iop.Admitted) :=
  have := plans.faithful
  have k := Own.total_same plans plans.scoresToTry
  pass_of_same k.committers k.online (batchesPass files.outputsAgree files.verdictsAgree (Own.total plans) s)

theorem own_first (contents) : ∃ sim, ∀ s (plans : ProverSetup files {s}), plans.description = contents → ∀ n, ∀ k ≤ plans.provers.onlineRunsPerCopy,
    ZeroKnowledgeBy sim (firstService (coded plans.provers) s) (firstLeak (coded plans.provers) s) ⟨files.iop.Admitted, k, n, k⟩ (firstBound k (n + k + 3 * 2 ^ 52) (most files)) := by
  refine (first_service (files := files) contents).imp fun sim zk s plans same n k few => ?_
  have := plans.faithful
  let plans' : ProverSetup files {s} := { plans with scoresToTry := scoreIn }
  show ZeroKnowledgeBy sim (firstService plans'.provers s) (firstLeak plans'.provers s) _ _
  rw [(firstService_eq plans').1, (firstService_eq plans').2]
  exact zk (Own.total plans') s same n k k few

end Proofs.Single
