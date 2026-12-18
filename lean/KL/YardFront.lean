-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardFront.lean: a party of public programs before a service. It picks each turn's mode and writes its file anew, from what it has seen so far. After KL/Recast. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.Recast
import KL.SlotAskGame
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
open FlashProve FlashProve.Compiler Ride
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
structure Front (I : Interface) (M P F : Type) where
  State : Type
  fresh : Commitment → I.Published → P × State
  call : State → M → DA (I.Mode × State)
  file : State → I.Mode → I.BatchFile → DA (F × (I.Package → I.Package) × State)
  part : F → I.Part → I.Part
variable {I : Interface} {M P F A B : Type} (w : Front I M P F)
/-- **The service** behind the party. -/
def Service.fronted (s : Service I) : Service (I.as M P F) where
  State := w.State × List F × s.State
  start := s.start.bind fun x => let y := w.fresh x.1 x.2.1; .done (x.1, y.1, y.2, [], x.2.2)
  batch σ m requests := (w.call σ.1 m).asExperimentStep.bind fun c => (s.batch σ.2.2 c.1 requests).bind fun y => (w.file c.2 c.1 y.1).asExperimentStep.bind fun z => .done (z.1, z.2.1 ∘ y.2.1, z.2.2, σ.2.1 ++ [z.1], y.2.2)
  part σ i ask := (s.part σ.2.2 i ask).bind fun y => .done (σ.2.1[i]?.bind fun f => y.1.map (w.part f), σ.1, σ.2.1, y.2)
namespace Front
def bare (S : ServiceSimulator I A B) : ServiceSimulator (I.as M P F) A B where
  State := w.State × List F × S.State
  start n := (S.start n).map fun x => let y := w.fresh x.1 x.2.1; (x.1, y.1, y.2, [], x.2.2)
  query σ x := (S.query σ.2.2 x).map fun y => (y.1, σ.1, σ.2.1, y.2)
  batch σ m requests told := ((w.call σ.1 m).asExperimentStep.answeredBy S.query σ.2.2).bind fun c => (S.batch c.2 c.1.1 requests told).bind fun y =>
    ((w.file c.1.2 c.1.1 y.1).asExperimentStep.answeredBy S.query y.2.2).map fun z => (z.1.1, z.1.2.1 ∘ y.2.1, z.1.2.2, σ.2.1 ++ [z.1.1], z.2)
  part σ i ask told := (S.part σ.2.2 i ask told).map fun y => (σ.2.1[i]?.bind fun f => y.1.map (w.part f), σ.1, σ.2.1, y.2)
/-- **The simulator** runs the same programs on its own answers. -/
def simulator [Inhabited I.Package] (S : ServiceSimulator I A B) : ServiceSimulator (I.as M P F) A B := (w.bare S).extend (Star.same (I.as M P F)).remembering
def Asks (a b : ℕ) : Prop := ∀ σ, (∀ m, (w.call σ m).asExperimentStep.QueryBound a) ∧ ∀ m f, (w.file σ m f).asExperimentStep.QueryBound b

/-! ## Proofs -/
open Posting
variable {Out α : Type}
def along : RA α → (α → Posting.Tree I Out) → Posting.Tree I Out
  | .done a, k => k a
  | .query x next, k => .query x fun d => along (next d) k
  | .sample b next, k => .sample b fun d => along (next d) k
theorem along_real (s : Service I) (k : α → Posting.Tree I Out) (n σ) : ∀ a : RA α, (along a k).out s.world n σ = a.bind fun x => (k x).out s.world n σ
  | .done _ => rfl
  | .query x next => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => along_real s k n σ (next d))
  | .sample b next => congrArg (RandomizedOracleAlgorithm.sample b) (funext fun d => along_real s k n σ (next d))
theorem along_ideal (S : ServiceSimulator I A B) (leak c) (k : α → Posting.Tree I Out) (n l) : ∀ (a : RA α) σ, (along a k).out (S.world leak c) n (σ, l) = (a.answeredBy S.query σ).bind fun x => (k x.1).out (S.world leak c) n (x.2, l)
  | .done _, _ => Eq.symm (PMF.pure_bind ..)
  | .query x next, σ => (PMF.bind_map ..).trans (Eq.symm ((PMF.bind_bind ..).trans (congrArg _ (funext fun d => (along_ideal S leak c k n l (next d.1) d.2).symm))))
  | .sample b next, σ => Eq.symm ((PMF.bind_bind ..).trans (congrArg _ (funext fun d => (along_ideal S leak c k n l (next d) σ).symm)))
theorem along_ok {Q : Batch I.Mode → Prop} {R : α → Prop} {k : α → Posting.Tree I Out} {q p s} (u : ∀ x, R x → (k x).Batches Q ∧ (k x).erase.Bounded q p s) :
    ∀ (a : RA α) n, a.QueryBound n → a.Always R → (along a k).Batches Q ∧ (along a k).erase.Bounded (q + n) p s
  | .done _, _, _, r => (u _ r).imp_right (·.mono (Nat.le_add_right ..) le_rfl)
  | .query .., 0, b, _ => b.elim
  | .query _ next, n + 1, b, r => have z d := along_ok u (next d) n (b d) (r d); ⟨fun d => (z d).1, Nat.succ_pos _, fun d => (z d).2⟩
  | .sample _ next, n, b, r => by
    rw [RandomizedOracleAlgorithm.QueryBound] at b
    have z d := along_ok u (next d) n (b d) (r d); exact ⟨fun d => (z d).1, fun d => (z d).2⟩
theorem always {α : Type} : ∀ a : RA α, a.Always fun _ => True
  | .done _ => trivial
  | .query _ next | .sample _ next => fun d => always (next d)
variable (sched : ServiceView (I.as M P F) → Option (Batch M))
def tree : Adversary (I.as M P F) → ℕ → ServiceView (I.as M P F) → w.State → List F → Posting.Tree I (ServiceView (I.as M P F))
  | .stop, _, v, _, _ | .nextBatch _, 0, v, _, _ => .stop v
  | .query x next, n, v, σ, l => .query x fun d => tree (next d) n { v with queryLog := v.queryLog ++ [(x, d)] } σ l
  | .sample b next, n, v, σ, l => .sample b fun d => tree (next d) n { v with randomSamples := v.randomSamples ++ [d.val] } σ l
  | .nextBatch next, n + 1, v, σ, l => (sched v).elim (.stop v) fun b => along (w.call σ b.mode).asExperimentStep fun c => .nextBatch v ⟨c.1, b.members⟩ fun y => along (w.file c.2 c.1 y.2.1).asExperimentStep fun z =>
    let shown : Shown (I.as M P F) := (b.mode, z.1, y.2.2.map (Prod.map id z.2.1)); tree (next shown) n { v with batches := v.batches ++ [shown] } z.2.2 (l ++ [z.1])
  | .askPart i a next, n, v, σ, l => .askPart i a fun p => let p := l[i]?.bind fun f => p.map (w.part f); tree (next p) n { v with parts := v.parts ++ [(i, a, p)] } σ l
variable {w sched}
theorem tree_ok {c c'} (few : w.Asks c c') {Q : Batch I.Mode → Prop} (fits : ∀ v, ∀ b ∈ sched v, ∀ σ, (w.call σ b.mode).asExperimentStep.Always fun x => Q ⟨x.1, b.members⟩) :
    ∀ D n v σ l q p s, Adversary.Bounded D q p s → (w.tree sched D n v σ l).Batches Q ∧ (w.tree sched D n v σ l).erase.Bounded (q + n * (c + c')) p s
  | .stop, _, _, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _, _, _ => ⟨trivial, trivial⟩
  | .query _ next, n, _, _, _, q, _, _, b => have k d v := tree_ok few fits (next d) n v _ _ _ _ _ (b.2 d)
    ⟨fun d => (k d _).1, b.1.trans_le le_self_add, fun d => (k d _).2.mono (by have := b.1; omega) le_rfl⟩
  | .sample _ next, n, _, _, _, _, _, _, b => have k d v := tree_ok few fits (next d) n v _ _ _ _ _ (b d); ⟨fun d => (k d _).1, fun d => (k d _).2⟩
  | .askPart _ _ next, n, _, _, _, _, _, _, b => have k d v := tree_ok few fits (next d) n v _ _ _ _ _ (b.2.2 d); ⟨fun _ => (k _ _).1, b.1, b.2.1, fun _ => (k _ _).2⟩
  | .nextBatch next, n + 1, v, σ, l, q, p, s, b => by
    rw [tree]
    cases e : sched v; · exact ⟨trivial, trivial⟩
    refine (along_ok (q := q + n * (c + c') + c') (fun x r => ?_) _ c ((few σ).1 _) (fits _ _ e σ)).imp_right (·.mono (by rw [add_one_mul]; omega) le_rfl)
    have k (y : Shown I) (g : F × (I.Package → I.Package) × w.State → Shown (I.as M P F)) := along_ok (k := fun z => w.tree sched (next (g z)) n { v with batches := v.batches ++ [g z] } z.2.2 (l ++ [z.1]))
      (fun z _ => tree_ok few fits (next (g z)) n _ _ _ _ _ _ (b _)) _ c' ((few x.2).2 x.1 y.2.1) (always _)
    exact ⟨⟨r, fun y => (k y _).1⟩, fun y => (k y _).2⟩
theorem tree_real (s : Service I) : ∀ D n v σ l τ, (w.tree sched D n v σ l).out s.world n τ = (s.fronted w).world.steps sched D n v (σ, l, τ)
  | .stop, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _ => rfl
  | .query x next, _, _, _, _, _ => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => tree_real s (next d) ..)
  | .sample b next, _, _, _, _, _ => congrArg (RandomizedOracleAlgorithm.sample b) (funext fun d => tree_real s (next d) ..)
  | .askPart _ _ next, _, _, _, _, _ => Eq.symm ((Ride.assoc ..).trans (congrArg (RandomizedOracleAlgorithm.bind _) (funext fun d => (tree_real s (next _) ..).symm)))
  | .nextBatch next, n + 1, v, σ, l, τ => by
    rw [tree, World.steps]
    obtain _ | b := sched v; · rfl
    refine (along_real ..).trans ?_
    simp only [Option.elim, Tree.out, Service.world, Service.fronted, bind, pure, Ride.assoc]
    refine congrArg (RandomizedOracleAlgorithm.bind _) (funext fun c => congrArg (RandomizedOracleAlgorithm.bind _) (funext fun y => ?_))
    refine (along_real ..).trans (congrArg _ (funext fun z => (tree_real s _ n _ _ _ _).trans ?_))
    simp only [List.map_map]; rfl
theorem tree_ideal {S : ServiceSimulator I A B} {leak told c} (blind : ∀ v, ∀ b ∈ sched v, ∀ σ, (w.call σ b.mode).asExperimentStep.Always fun x => leak ⟨x.1, b.members⟩ = told b) :
    ∀ D n v σ l τ (kept : List B), l.length = kept.length → (w.tree sched D n v σ l).out (S.world leak c) n (τ, kept) = ((w.bare S).world told c).steps sched D n v ((σ, l, τ), kept)
  | .stop, _, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _, _ => rfl
  | .query x next, _, _, _, _, _, _, e => (PMF.bind_map ..).trans (Eq.symm ((PMF.bind_map ..).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun d => (tree_ideal blind (next _) _ _ _ _ _ _ e).symm)))))
  | .sample _ next, _, _, _, _, _, _, e => congrArg (PMF.bind _) (funext fun d => tree_ideal blind (next _) _ _ _ _ _ _ e)
  | .askPart i a next, _, v, _, l, _, kept, e => by
    rw [tree, Tree.out, World.steps]
    simp only [ServiceSimulator.world]
    cases u : kept[i]?
    · have : l[i]? = none := by rw [List.getElem?_eq_none_iff] at u ⊢; omega
      simp only [bind, pure, PMF.pure_bind, this, Option.bind_none]; exact tree_ideal blind (next _) _ _ _ _ _ _ e
    · simp only [bind, bare, PMF.bind_map]; exact congrArg _ (funext fun d => tree_ideal blind (next _) _ _ _ _ _ _ e)
  | .nextBatch next, n + 1, v, σ, l, τ, kept, e => by
    rw [tree, World.steps]
    cases u : sched v; · rfl
    rename_i b
    have sure : ∀ (a : RA (I.Mode × w.State)) τ, (a.Always fun x => leak ⟨x.1, b.members⟩ = told b) → ∀ x ∈ (a.answeredBy S.query τ).support, leak ⟨x.1.1, b.members⟩ = told b := fun a => by
      induction a with
      | done => intro _ r x m; cases (PMF.mem_support_pure_iff ..).1 m; exact r
      | query _ _ ih | sample _ _ ih => intro _ r x m; obtain ⟨d, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih _ _ (r _) x m
    simp only [Option.elim, along_ideal]
    simp only [ServiceSimulator.world, bare, bind, pure, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, Function.comp_def]
    refine Eq.trans ?_ (PMF.bind_comm ..)
    refine ProofService.bind_congr_support _ fun x m => ?_
    simp only [Tree.out, bind, pure, PMF.bind_bind, PMF.pure_bind, sure _ _ (blind _ _ u σ) x m]
    refine congrArg _ (funext fun now => congrArg _ (funext fun y => (along_ideal ..).trans (congrArg _ (funext fun z => (tree_ideal blind _ n _ _ _ _ _ (by simp [e])).trans ?_))))
    simp only [List.map_map]; rfl
/-- **Zero knowledge stays**, if the modes that it picks are admitted and tell the same. -/
theorem hides [Inhabited I.Package] {S : ServiceSimulator I A B} {s : Service I} {leak told c c' ε} {limits : Limits I.Mode} {admits : M → List ClientRequest → Prop} (few : w.Asks c c')
    (keeps : ∀ σ m, (w.call σ m).asExperimentStep.Always fun x => (∀ l, admits m l → limits.admits x.1 l) ∧ ∀ members, leak ⟨x.1, members⟩ = told ⟨m, members⟩)
    (zk : ZeroKnowledgeBy S s leak { limits with queries := limits.queries + limits.batches * (c + c') } ε) : ZeroKnowledgeBy (w.simulator S) (s.fronted w) told { limits with admits } ε := Star.remembered fun run => by
  have mono {α} {R R' : α → Prop} (k : ∀ x, R x → R' x) : ∀ a : RA α, a.Always R → a.Always R' := fun a => by
    induction a with
    | done => exact k _
    | query _ _ ih | sample _ _ ih => exact fun r d => ih d (r d)
  have fewer : run.batchCount ≤ limits.batches := run.few
  have k := OwnSlot.viaTree (atNoValues.2 zk) (fun x u => let y := w.fresh x u; w.tree run.scheduler (run.adversary x y.1) run.batchCount { commitment := x, published := y.1 } y.2 []) fewer fun x u =>
    (tree_ok few (fun v b m σ => mono (fun _ r => r.1 _ (run.fits v b m)) _ (keeps σ b.mode)) _ _ _ _ _ _ _ _ (run.bounded ..)).imp_right (·.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ fewer) _) le_rfl)
  simp only [tree_real] at k
  refine Eq.mp (congrArg₂ (fun x y => statisticalDistance (ProbWithValues (fun _ => none) x) (eventProbability y) ≤ ε) (Ride.assoc ..).symm ?_) k
  refine (PMF.bind_map ..).trans (.trans ?_ ((PMF.bind_map ..).trans (PMF.bind_map ..)).symm)
  exact congrArg _ (funext fun y => tree_ideal (fun v b m σ => mono (fun _ r => r.2 _) _ (keeps σ b.mode)) _ _ _ _ _ _ [] rfl)
end Front
end VerifiableInference
