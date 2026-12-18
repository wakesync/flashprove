-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AheadOnce.lean: the indexers of one-time programs as jobs of KL/Ahead. -/
import KL.Ahead
import KL.PathsOuterSystem
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler FlashProve.Compiler.Ahead VerifiableInference Paths Ride Counted
open scoped ENNReal Classical
variable {p : ℕ} [Big p]
def System.onceJob (S : System p) (frame : Bytes) : Ahead.Job Tree := let rows := S.onceSizes.2.2
  ⟨frame, Paths.treeOf (indexShape S.onceSizes.1 rows) (column rows (S.onceIndex [] indexWord)), (·.root), fun _ sample => writeLeaf [1, rows - 1] (S.onceIndex sample indexAns)⟩
def tagOf (x : Ahead.Mark) : Tag := ⟨(digestBytes x.1 ++ digestBytes x.2).takeD 64 0, List.takeD_length ..⟩
def System.indexed (S : System p) (r : Tree × Ahead.Mark) : Indexed Tag := ⟨tagOf r.2, (S.onceJob []).sealed r.1 r.2.2, column S.onceSizes.2.2 (S.onceIndex [] indexWord), r.1⟩
theorem System.indexer_eq (S : System p) (frame h) : (S.indexerOnce frame).evaluate h = S.indexed ((S.onceJob frame).run.evaluate h) := by
  simp only [indexerOnce, Ahead.Job.run, sampleOf, idOf, evaluate_bind, evaluate_pure]; rfl
theorem Programs.FormedOnce.good {S : System p} (F : S.FormedOnce) (frame) : (S.onceJob frame).Good (41 * 2 ^ 35) := by
  obtain ⟨-, le, -, pos⟩ := F.positive
  refine ⟨qb_mono _ (FewAlg.queryBound (build_few (one := indexShape S.onceSizes.1 S.onceSizes.2.2) ⟨Nat.clog_le_of_le_pow le, nofun⟩ rfl _)) (by show S.onceSizes.1 * 41 ≤ _; omega), fun h => ?_, fun h => TreeShape.length_root ..⟩
  have even (b : Bytes) (e : Even b.length) : Only h (¬HasUse [2, 3, 7] ·) (Compiler.hash b) := only_hash fun ⟨_, _, _, c⟩ => HashCore.Hide.Twin2.tagged_even e (HashCore.bitsOfBytes_injective c).symm
  have level (l : List Bytes) : (∀ d ∈ l, d.length = 32) → Only h (¬HasUse [2, 3, 7] ·) (levelAbove l) := by
    fun_induction levelAbove l <;> intro all <;> first | exact only_pure _ | skip
    rename_i ih; exact (even _ (by rw [List.length_append, all _ (by simp), all _ (by simp)]; decide)).bind ((ih fun d m => all d (by simp [m])).bind (only_pure _))
  have levels k : ∀ l : List Bytes, (∀ d ∈ l, d.length = 32) → Only h (¬HasUse [2, 3, 7] ·) (levelsAbove k l) := by
    induction k with
    | zero => exact fun _ _ => only_pure _
    | succ _ ih => exact fun l all => (level l all).bind ((ih _ ((levelAbove_facts h l).2.1 all)).bind (only_pure _))
  exact (only_mapM fun _ _ => even _ (by rw [column_length pos]; exact ⟨8 * _, by ring⟩)).bind ((levels _ _ (by simp [length_leafHash])).bind (only_pure _))
/-- One frame names one index. -/
def System.OneIndex (S S' : System p) : Prop := S.onceSizes = S'.onceSizes ∧ S.onceRows = S'.onceRows ∧ S.pt = S'.pt
theorem System.OneIndex.job {S S' : System p} (k : S.OneIndex S') (F : S.FormedOnce) (F' : S'.FormedOnce) (frame) : S.onceJob frame = S'.onceJob frame := by
  simp only [onceJob, (F.onceAt _).1, (F.onceAt _).2, (F'.onceAt _).1, (F'.onceAt _).2, onceWord, onceAnswers, domLeaf, k.1, k.2.1, k.2.2]
/-- One-time programs, some with an index. -/
structure Indexes (p : ℕ) [Big p] (ι : Type) where
  all : List ι
  system : ι → System p
  frame : ι → Bytes
namespace Indexes
variable {ι : Type} (N : Indexes p ι)
def has (i : ι) : Bool := (N.system i).once.near.isSome
def job (i : ι) : Ahead.Job Tree := (N.system i).onceJob (N.frame i)
def jobs : List (Ahead.Job Tree) := (N.all.filter N.has).map N.job
def nothing : Indexed Tag := ⟨⟨List.replicate 64 0, List.length_replicate⟩, [], default, default⟩
/-- What the indexers make. -/
def made (h : Hash) (i : ι) : Indexed Tag := if N.has i then ((N.system i).indexerOnce (N.frame i)).evaluate h else nothing
def tags (made : ι → Indexed Tag) (i : ι) : Bytes := if N.has i then (made i).tag.1 else []
/-- The same from the results of the jobs without repeats. -/
def madeOf (r : List (Tree × Ahead.Mark)) (i : ι) : Indexed Tag := if N.has i then (spread N.jobs r (N.job i)).elim nothing (N.system i).indexed else nothing
def tagsOf (x : List Ahead.Mark) (i : ι) : Bytes := if N.has i then (spread N.jobs x (N.job i)).elim nothing.tag.1 (tagOf · |>.1) else []
structure Good : Prop where
  all : ∀ i, i ∈ N.all
  formed : ∀ i, N.has i → (N.system i).FormedOnce
  one : ∀ i j, N.has i → N.has j → N.frame i = N.frame j → (N.system i).OneIndex (N.system j)
variable {N}
theorem tags_madeOf (r) : N.tags (N.madeOf r) = N.tagsOf (r.map (·.2)) := funext fun i => by
  simp only [tags, madeOf, tagsOf, spread_map]; split; swap; · rfl
  cases spread N.jobs r (N.job i) <;> rfl
variable (good : N.Good)
include good
theorem made_eq (h) : N.made h = N.madeOf ((N.jobs.dedup.mapM Ahead.Job.run).evaluate h) := funext fun i => by
  unfold made madeOf; split; swap; · rfl
  rw [spread_run (l := N.jobs) (List.mem_map_of_mem (List.mem_filter.2 ⟨good.all i, ‹_›⟩)), System.indexer_eq]; rfl
theorem jobs_good {n} (few : N.all.length ≤ n) : N.jobs.dedup.length ≤ n ∧ (N.jobs.dedup.map (·.frame)).Nodup ∧ ∀ J ∈ N.jobs.dedup, J.Good (41 * 2 ^ 35) := by
  refine dedup_good ((List.length_map _).trans_le ((List.length_filter_le ..).trans few)) ?_ ?_ <;> simp only [jobs, List.forall_mem_map, List.mem_filter]
  · intro i a j b e
    rw [job, job, show N.frame i = N.frame j from e]; exact (good.one i j a.2 b.2 e).job (good.formed i a.2) (good.formed j b.2) _
  · exact fun i a => (good.formed i a.2).good _
omit good
variable {I : Interface} [Inhabited I.Package] {X A B : Type}
variable (N) in
/-- **The simulator** draws IDs and samples, runs the simulator for these tags, and lays them. -/
def simulator (pack : (ι → Indexed Tag) → X) (sim : (ι → Bytes) → ServiceSimulator I A B) : ServiceSimulator (I.also X) A B :=
  Ahead.simulator (fun _ : Unit => N.jobs.dedup) (fun _ r => pack (N.madeOf r)) (fun _ => ()) 128 fun L => sim (N.tagsOf (marks L 0 N.jobs.dedup.length))
include good
/-- **Zero knowledge behind the indexers**, from that at all fixed tags. -/
theorem hides (few : N.all.length ≤ 128) {pack : (ι → Indexed Tag) → X} {first : DeterministicOracleAlgorithm X} (makes : ∀ h, first.evaluate h = pack (N.made h)) {T : (ι → Bytes) → Service I} {t : X → Service I} (runs : ∀ made, t (pack made) = T (N.tags made))
    (timid : ∀ x, Timid (T x)) {s b} (asks : ∀ x, (T x).start.QueryBound s ∧ ∀ σ, (∀ m l, ((T x).batch σ m l).QueryBound b) ∧ ∀ i y, ((T x).part σ i y).QueryBound 0) {limits : Limits I.Mode} (most : s + (limits.queries + limits.batches * b) ≤ 2 ^ 90)
    {sim : (ι → Bytes) → ServiceSimulator I A B} {leak ε} (zk : ∀ x, ZeroKnowledgeBy (sim x) (T x) leak { limits with queries := limits.queries + 2 ^ 48 } ε) :
    ZeroKnowledgeBy (N.simulator pack sim) (Service.after first.asExperimentStep t) leak limits (ε + 1 / 2 ^ 143) := fun run =>
  (hidesAfter (n := 128) (g := 41 * 2 ^ 35) (by norm_num) (T := fun x => T (N.tagsOf x)) (made := fun r => pack (N.madeOf r)) (fun h => ⟨by rw [makes, made_eq good], by rw [runs, tags_madeOf]⟩) (jobs_good good few) (fun _ => timid _) (fun _ => asks _)
    (sim := fun x => sim (N.tagsOf x)) (fun x run => (zk _ { run with bounded c p := (run.bounded c p).mono (by show _ + _ ≤ _ + 2 ^ 48; omega) le_rfl }).1) run).imp_left (·.trans (add_le_add le_rfl (Ahead.error_le (a := 0) (by norm_num) (by norm_num) most)))
end Indexes
end KL
