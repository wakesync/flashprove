-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.AheadLater
import Proofs.JointSource.Chair

/-! The indexes of seats and searches, where one frame names one indexer. The proofs follow KL/AheadOnce. -/

noncomputable section
namespace KL.Indexes
open FlashProve FlashProve.Compiler FlashProve.Compiler.Ahead VerifiableInference Paths HashCore.F128
open scoped ENNReal Classical
variable {ι : Type} {N : Indexes p128 ι}

variable (N) in
structure Fair : Prop where
  all : ∀ i, i ∈ N.all
  few : N.all.length ≤ 128
  formed : ∀ i, N.has i → (N.system i).FormedOnce
  same : ∀ i j, N.has i → N.has j → N.frame i = N.frame j → N.job i = N.job j

variable (N) in
/-- All indexers, each once. -/
def making : DeterministicOracleAlgorithm (ι → Indexed Tag) := do pure (N.madeOf (← N.jobs.dedup.mapM Job.run))

theorem making_eq (h) : N.making.evaluate h = N.madeOf ((N.jobs.dedup.mapM Job.run).evaluate h) := by simp only [making, evaluate_bind, evaluate_pure]

variable (fair : N.Fair)
include fair

theorem Fair.made_eq (h) : N.madeOf ((N.jobs.dedup.mapM Job.run).evaluate h) = N.made h := funext fun i => by
  unfold made madeOf; split; swap; · rfl
  rw [spread_run (l := N.jobs) (List.mem_map_of_mem (List.mem_filter.2 ⟨fair.all i, ‹_›⟩)), System.indexer_eq]; rfl

theorem Fair.jobs : N.jobs.dedup.length ≤ 128 ∧ (N.jobs.dedup.map (·.frame)).Nodup ∧ ∀ J ∈ N.jobs.dedup, J.Good (41 * 2 ^ 35) := by
  refine dedup_good ((List.length_map _).trans_le ((List.length_filter_le ..).trans fair.few)) ?_ ?_ <;> simp only [Indexes.jobs, List.forall_mem_map, List.mem_filter]
  exacts [fun i a j b e => fair.same i j a.2 b.2 e, fun i a => (fair.formed i a.2).good _]

theorem Fair.hides {I : Interface} [Inhabited I.Package] {A B : Type} {T : (ι → Bytes) → Service I} (timid : ∀ x, Timid (T x)) {s b}
    (asks : ∀ x, (T x).start.QueryBound s ∧ ∀ σ, (∀ m l, ((T x).batch σ m l).QueryBound b) ∧ ∀ i y, ((T x).part σ i y).QueryBound 0) {limits : Limits I.Mode} (most : s + (limits.queries + limits.batches * b) ≤ 2 ^ 90)
    {sim : (ι → Bytes) → ServiceSimulator I A B} {leak ε} (zk : ∀ x, ZeroKnowledgeBy (sim x) (T x) leak { limits with queries := limits.queries + 2 ^ 48 } ε) :
    ZeroKnowledgeBy (N.simulator id sim) (Service.after N.making.asExperimentStep fun made => T (N.tags made)) leak limits (ε + 1 / 2 ^ 143) := fun run =>
  (hidesAfter (n := 128) (g := 41 * 2 ^ 35) (by norm_num) (T := fun x => T (N.tagsOf x)) (made := N.madeOf) (fun h => ⟨making_eq h, by rw [tags_madeOf]⟩) fair.jobs (fun _ => timid _) (fun _ => asks _)
    (sim := fun x => sim (N.tagsOf x)) (fun x run => (zk _ { run with bounded c p := (run.bounded c p).mono (by show _ + _ ≤ _ + 2 ^ 48; omega) le_rfl }).1) run).imp_left
    (·.trans (add_le_add le_rfl (Ahead.error_le (a := 0) (by norm_num) (by norm_num) most)))

omit fair

/-- A tag alone. -/
def mark (tag : Bytes) : Indexed Tag := ⟨⟨tag.takeD 64 0, List.takeD_length ..⟩, [], default, default⟩

theorem mark_made (h i) : (mark (N.tags (N.made h) i)).tag = (N.made h i).tag := by
  unfold tags made; split
  · have own (t : Tag) : (mark t.1).tag = t := Subtype.ext ((congrArg (List.takeD 64 · 0) (List.append_nil _).symm).trans (List.takeD_left' t.2))
    exact own _
  · exact Subtype.ext (List.takeD_nil ..)

variable {κ : Type} [Fintype κ] {r : ℕ} (seat : κ → Final.Chair) (search : Fin r → System p128 × Bytes)

def program : κ × Bool ⊕ Fin r → System p128 × Bytes := Sum.elim (fun y => (seat y.1).onceOf y.2) search

def ofSeats : Indexes p128 (κ × Bool ⊕ Fin r) := ⟨Finset.univ.toList, fun y => (program seat search y).1, fun y => (program seat search y).2⟩

theorem ofSeats_made (h i) : (fun g => (ofSeats seat search).made h (.inl (i, g))) = (seat i).making.evaluate h := funext fun g => ((seat i).makes h g).symm

end KL.Indexes
