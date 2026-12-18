-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunKitsAsk.lean: OwnSlot.askedKits‡ behind a first step. After KL/KeyedOnceKitsMix and KL/AskKits. -/
import KL.KeyedGRunKits
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.OwnSlot
open VerifiableInference Prob Later Star Function Posting Sealed
section
variable {I : Interface} {X A B A' B' Ask Y : Type}
/-- What hides against these runs hides against fewer. -/
theorem fewerRuns {S : ServiceSimulator I A B} {s leak ε} {limits limits' : Limits I.Mode} (zk : ZeroKnowledgeBy S s leak limits ε) (admits : ∀ m l, limits'.admits m l → limits.admits m l)
    (batches : limits'.batches ≤ limits.batches) (queries : limits'.queries ≤ limits.queries) (parts : limits'.parts ≤ limits.parts) : ZeroKnowledgeBy S s leak limits' ε := fun run =>
  zk ⟨run.scheduler, run.adversary, run.batchCount, fun v b m => admits _ _ (run.fits v b m), fun c p => (run.bounded c p).mono queries parts, run.few.trans batches⟩
/-- **OwnSlot.asked**, for simulators that go on from the first step's table. -/
theorem askedBehind {first : RandomizedOracleAlgorithm X} {T : ServiceSimulator I A B} {S : X → VerifiableInference.Table → ServiceSimulator I A B} {T' : ServiceSimulator (I.asking Ask) A' B'} {S' : X → VerifiableInference.Table → ServiceSimulator (I.asking Ask) A' B'}
    {p : PMF Y} {d Hit most δ} (rare : ∀ y, eventProbability p (Hit y) ≤ δ) (single : ∀ a, eventProbability p {a} ≤ δ) {s : Service I} {leak leak' parts ε} {limits : Limits I.Mode} (ask cut) (still : s.Still) (b : Mix.Ideal first T S) (b' : Mix.Ideal first T' S')
    (zk : ZeroKnowledgeBy T s leak { limits with parts := parts + limits.batches } ε) (ajar : ∀ x L n, Ajar (eagerWorld ask cut ((S x L).world leak n)) ((S' x L).world leak' n) p d Hit n most) (steady : ∀ x L, (S' x L).AnswersConsistently leak' { limits with parts }) :
    ZeroKnowledgeBy T' (s.asking ask cut) leak' { limits with parts } (ε + (limits.queries + limits.batches * most : ℕ) * ((limits.batches * most : ℕ) * δ)) := fun run => by
  have few : run.batchCount ≤ limits.batches := run.few
  intro ideal; rw [show ideal = _ from b' ..]
  let root c u := eager ask cut run.scheduler (run.adversary c u) run.batchCount { commitment := c, published := u }
  have ok c u : (root c u).Batches (fun b => limits.admits b.mode (b.members.map (·.1))) ∧ (root c u).erase.Bounded limits.queries (parts + limits.batches) 0 :=
    (eager_ok ask cut run.fits _ _ { commitment := c, published := u } _ _ (run.bounded c u)).imp_right (·.mono le_rfl (Nat.add_le_add_left few _))
  let below : Run I { limits with parts := parts + limits.batches } := ⟨scheduler root, fun c p => (root c p).erase, run.batchCount, fun v b m => Tree.replay_batch _ (ok _ _).1 _ _ _ _ b m, fun c p => (ok c p).2, few⟩
  have eager' (U : ServiceSimulator I A B) : (below.ideal U leak).map (back root) = (eagerWorld ask cut (U.world leak run.batchCount)).experiment run.scheduler run.adversary run.batchCount := by
    refine (Extending.experiment_back (U.world leak run.batchCount) root run.batchCount).trans ?_
    simp only [root, eager_ideal]; exact Eq.symm ((PMF.bind_map ..).trans rfl)
  refine ⟨(Extending.triangle _ (eventProbability ((below.ideal T leak).map (back root))) _).trans (add_le_add ?_ ?_), never _ fun z _ => steady _ _ run⟩
  · have k := viaTree (values := fun _ => none) zk root few ok
    rw [eager']
    simp only [root, eager_real ask cut still, eager_ideal] at k
    exact Eq.mp (congrArg (fun x => statisticalDistance _ (eventProbability x) ≤ ε) (PMF.bind_map ..).symm) k
  · rw [b, PMF.map_bind]
    exact mixed _ fun z _ => by rw [eager']; exact ((ajar z.1 z.2 _).near rare single _ run.bounded).trans (by gcongr)
end
variable {Report : Type} {most : ℕ}
/-- **OwnSlot.askedKits‡**, behind a first step. -/
theorem askedKitsBehind {J : Interface} {X : Type} {Tail : X → Type} [∀ x, Fintype (Tail x)] [∀ x, Nonempty (Tail x)] {first : RandomizedOracleAlgorithm X} (S : ∀ x, Kits.Sites Report (Tail x)) (small : ∀ x e m, (((S x).life e).Q m).slots ≤ most) (pos : 0 < most)
    {all : X → VerifiableInference.Table → ServiceSimulator J (Option (List Bool × List ℕ)) (Option (List Report))} {some : X → VerifiableInference.Table → ServiceSimulator (J.asking (Option ℕ)) (Option (List Bool × List ℕ)) (Option (List Report))} {ask : J.Ask} {cut : Option ℕ → J.Part → J.Part}
    (same : ∀ x, (⟨J, all x, some x, ask, cut⟩ : Σ J : Interface, (_ → ServiceSimulator J _ _) × (_ → ServiceSimulator (J.asking (Option ℕ)) _ _) × J.Ask × (Option ℕ → J.Part → J.Part)) = ⟨nodes (S x).node, (S x).simulatorFrom, (S x).slotsFrom, (), slotPart⟩)
    {s leak parts ε} {limits : Limits J.Mode} (still : Service.Still s) (paired : Paired leak) (zk : ZeroKnowledgeBy (.behind first all) s leak { limits with parts := parts + limits.batches } ε) :
    ZeroKnowledgeBy (ServiceSimulator.behind first some).perAsk (s.asking ask cut) (slotLeak leak) { limits with parts } (ε + (limits.queries + limits.batches * most : ℕ) * ((limits.batches * most : ℕ) * (1 / 256 ^ 32))) := by
  have each x L : Nonempty (∀ n, Ajar (eagerWorld ask cut ((all x L).world leak n)) ((some x L).perAsk.world (slotLeak leak) n) (lawOf (drawBytes 32)) [] Hit n most) ∧ (some x L).perAsk.AnswersConsistently (slotLeak leak) { limits with parts } := by
    have e := same x; clear same zk still
    generalize all x = a, some x = b at e ⊢
    cases e
    exact ⟨⟨fun n => (sitesLazy (S x) (small x) pos).world (sitesStart (S x) (small x) pos L) leak paired n⟩, remembering_consistent ((S x).slotsProgram.perAsk.simulatorFrom L) _ _ _⟩
  exact askedBehind hit_rare (fun a => Twin.drawBytes_le fun s u s' v _ _ => u.trans v.symm) ask cut still (Mix.ideal_behind _) (Mix.ideal_behind fun x L => (some x L).perAsk) zk (fun x L => (each x L).1.some) fun x L => (each x L).2
end FlashProve.Compiler.OwnSlot
