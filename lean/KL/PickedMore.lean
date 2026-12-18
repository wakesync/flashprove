-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedMore.lean: further steps between services after given answers: kits, slots opened at their ask, drawn tables, and draws hashed from keys. After KL/KeyedOnceKitsMix, KeyedGRunKitsAsk, Drawn and the library's derived draws. -/
import KL.PickedAt
import KL.KeyedGRunKitsKeysBelow
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference.Given
open FlashProve FlashProve.Compiler Prob HashCore HashCore.ZK HashCore.Hide.Twin2 CommitAndProve.Preprocessing.Picked
variable {I : Interface} {A B α : Type} {l : QueryLog} {leak : Batch I.Mode → PMF (A × B)} {limits : Limits I.Mode} {ε : ℝ≥0∞}
theorem ofWide {most sim s} (k : After.Wide most sim s leak limits ε) (le : l.length ≤ most) : Hidden l (sim (l.lookup ·)) s leak limits (ε + 2 * stuckAt l) := fun run => by
  let _ : Star.At.Given := ⟨l⟩
  have := k.2 le run; rw [Star.At.chance_eq, ← stuck_law] at this
  exact ⟨this, k.1 _ run⟩
theorem drawn {n} {sim : ServiceSimulator I A B} {services : Fin (n + 1) → Service I} (each : ∀ i, Hidden l sim (services i) leak limits ε) : Hidden l sim (KL.drawnService services) leak limits ε := fun run => by
  refine ⟨?_, (each 0 run).2⟩
  have e : ProbWithValues (l.lookup ·) (Sealed.real (KL.drawnService services) run) = ProbWithValues (l.lookup ·) (.sample n fun i => Sealed.real (services i) run) := funext fun E => by simp only [ProbWithValues, Sealed.real, KL.drawn_real]; rfl
  erw [e, Twin2.AtStart.values_lrun, lrun, ← PMF.bind_const (unif (Fin (n + 1))) (World.experiment ..)]
  exact Sealed.mixed _ fun i _ => by have := (each i run).1; rwa [Twin2.AtStart.values_lrun] at this
open Derived in
theorem near_derived {C : Type} (D : Derivation C) {y : ℝ≥0∞} (t : Tg C α) (u : t.Last D (fun n c => (∀ xs : List BitString, xs.length = c + n.countP (·.isForLabel) → pr (law D (n.filterMap (·.step))) {z | ¬ Clean z.2 xs} ≤ ε) ∧ (n.map (·.bias)).sum ≤ y) [] l.length) :
    statisticalDistance (ProbWithValues (l.lookup ·) ((t.comp D []).real D [])) (ProbWithValues (l.lookup ·) t.forget) ≤ ε + y := by
  have ideal (E) : pr (lrun (t.comp D []).ideal (l.lookup ·)) E ≤ pr (lrun ((t.comp D []).real D []) (l.lookup ·)) E + ε := by
    have h := met_le D _ (l.map (·.1)) [] (l.lookup ·) (comp_ends D t [] l.length _ (u.mono fun _ _ h => h.1) (by simp))
    rw [law, PMF.pure_bind] at h
    rw [← flag_fst D _ [] [] (l.map (·.1)), pr_map]
    refine (pr_le_add _ fun z m => ?_).trans (add_le_add (untilMet D E _ [] [] _ _ _ ⟨fun _ _ => rfl, fun x m => List.lookup_eq_none_iff.2 fun e u => by simpa using fun c : x = e.1 => m (c ▸ List.mem_map_of_mem u)⟩) h)
    by_cases c : z.2
    exacts [.inl ⟨m, c⟩, .inr c]
  rw [Twin2.AtStart.values_lrun, Twin2.AtStart.values_lrun]
  refine distance_le fun E => le_trans ?_ ((add_le_add (ideal E) le_rfl).trans_eq (add_assoc ..))
  rw [← Twin2.AtStart.values_lrun, ← Twin2.AtStart.values_lrun]
  refine (MeasureTheory.lintegral_mono fun h => (add_zero _).symm.trans_le (comp_bias D _ E t [] l.length (u.mono fun _ _ h => h.2))).trans_eq ?_
  rw [MeasureTheory.lintegral_add_right _ measurable_const, MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
  rfl
open Derived in
/-- **Draws from keys**: the given answers count as queries. -/
theorem Hidden.derived {S : Service I} (D : Derivation I.Call) {start batch part : ℕ} (few : S.AsksAtMost start batch part) {price} (costs : D.Costs { limits with queries := limits.queries + l.length } start batch part price)
    {sim : ServiceSimulator I A B} (k : Hidden l sim S leak limits ε) : Hidden l sim (S.derived D) leak limits (ε + price) := fun R => by
  have near {q Apart y δ} (keeps : D.Keeps { limits with queries := limits.queries + l.length } Apart q y) (cost : ∀ ns (xs : List BitString), ParentsFirst ns → Apart ns → xs.length ≤ Limits.allQueries { limits with queries := limits.queries + l.length } start batch part q → pr (law D ns) {z | ¬ Clean z.2 xs} ≤ δ) :
      statisticalDistance (ProbWithValues (l.lookup ·) (Sealed.real (S.derived D) R)) (ProbWithValues (l.lookup ·) (Sealed.real S R)) ≤ δ + y := by
    rw [Sealed.real, Sealed.real, ← whole_real, ← whole_forget S]
    obtain ⟨K, c, r, each⟩ := few
    have := Nat.mul_le_mul_right batch R.few
    have w : (whole S R).Few (limits.queries + R.batchCount * batch + limits.parts * part + start) R.batchCount limits.parts :=
      few_after (fun x i m le => steps_few S _ each _ _ _ _ _ _ _ i (R.bounded ..) m le) _ _ _ c r le_rfl
    refine near_derived D _ ((last_of_few D _ [] l.length _ _ _ w .start le_rfl ((Nat.zero_add _).trans_le R.few) (Nat.zero_add _).le).mono fun n c h => ?_)
    obtain ⟨k1, k2, k3, k4⟩ := keeps n h.1 h.2.2.1 h.2.2.2
    have := h.2.1
    exact ⟨fun xs e => cost _ xs k1 k2 (by simp only [Limits.allQueries]; omega), k4⟩
  refine ⟨(Extending.triangle _ _ _).trans ((add_le_add ?_ (k R).1).trans_eq (add_comm ..)), (k R).2⟩
  obtain ⟨_, _, ⟨keeps, le⟩ | ⟨_, _, keeps, le⟩⟩ := costs
  exacts [(near keeps fun _ _ => apart_le D).trans le, (near keeps fun _ _ => shared_le D).trans le]
end VerifiableInference.Given
namespace FlashProve.Compiler.OwnSlot
open VerifiableInference Prob Later Star Function Posting Sealed
open Given (Hidden)
section
variable {I : Interface} {X A B A' B' Ask Y : Type} {l : QueryLog}
theorem fewerAt {S : ServiceSimulator I A B} {s leak ε} {limits limits' : Limits I.Mode} (zk : Hidden l S s leak limits ε) (admits : ∀ m l, limits'.admits m l → limits.admits m l)
    (batches : limits'.batches ≤ limits.batches) (queries : limits'.queries ≤ limits.queries) (parts : limits'.parts ≤ limits.parts) : Hidden l S s leak limits' ε := fun run =>
  zk ⟨run.scheduler, run.adversary, run.batchCount, fun v b m => admits _ _ (run.fits v b m), fun c p => (run.bounded c p).mono queries parts, run.few.trans batches⟩
theorem askedAt {first : RandomizedOracleAlgorithm X} {T : ServiceSimulator I A B} {S : X → VerifiableInference.Table → ServiceSimulator I A B} {T' : ServiceSimulator (I.asking Ask) A' B'} {S' : X → VerifiableInference.Table → ServiceSimulator (I.asking Ask) A' B'}
    {p : PMF Y} {d Hit most δ} (rare : ∀ y, eventProbability p (Hit y) ≤ δ) (single : ∀ a, eventProbability p {a} ≤ δ) {s : Service I} {leak leak' parts ε} {limits : Limits I.Mode} (ask cut) (still : s.Still) (b : Mix.Ideal first T S) (b' : Mix.Ideal first T' S')
    (zk : Hidden l T s leak { limits with parts := parts + limits.batches } ε) (ajar : ∀ x L n, Ajar (eagerWorld ask cut ((S x L).world leak n)) ((S' x L).world leak' n) p d Hit n most) (steady : ∀ x L, (S' x L).AnswersConsistently leak' { limits with parts }) :
    Hidden l T' (s.asking ask cut) leak' { limits with parts } (ε + (limits.queries + limits.batches * most : ℕ) * ((limits.batches * most : ℕ) * δ)) := fun run => by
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
  · have k := viaTree zk root few ok
    rw [eager']
    simp only [root, eager_real ask cut still, eager_ideal] at k
    exact Eq.mp (congrArg (fun x => statisticalDistance _ (eventProbability x) ≤ ε) (PMF.bind_map ..).symm) k
  · rw [b, PMF.map_bind]
    exact mixed _ fun z _ => by rw [eager']; exact ((ajar z.1 z.2 _).near rare single _ run.bounded).trans (by gcongr)
end
variable {Report : Type} {most : ℕ}
theorem askedKitsAt {l : QueryLog} {j : VerifiableInference.Table → VerifiableInference.Table} {J : Interface} {X : Type} {Tail : X → Type} [∀ x, Fintype (Tail x)] [∀ x, Nonempty (Tail x)] {first : RandomizedOracleAlgorithm X} (S : ∀ x, Kits.Sites Report (Tail x)) (small : ∀ x e m, (((S x).life e).Q m).slots ≤ most) (pos : 0 < most)
    {all : X → VerifiableInference.Table → ServiceSimulator J (Option (List Bool × List ℕ)) (Option (List Report))} {some : X → VerifiableInference.Table → ServiceSimulator (J.asking (Option ℕ)) (Option (List Bool × List ℕ)) (Option (List Report))} {ask : J.Ask} {cut : Option ℕ → J.Part → J.Part}
    (same : ∀ x, (⟨J, all x, some x, ask, cut⟩ : Σ J : Interface, (_ → ServiceSimulator J _ _) × (_ → ServiceSimulator (J.asking (Option ℕ)) _ _) × J.Ask × (Option ℕ → J.Part → J.Part)) = ⟨nodes (S x).node, (S x).simulatorFrom, (S x).slotsFrom, (), slotPart⟩)
    {s leak parts ε} {limits : Limits J.Mode} (still : Service.Still s) (paired : Paired leak) (zk : Hidden l (.behind first fun x L => all x (j L)) s leak { limits with parts := parts + limits.batches } ε) :
    Hidden l (ServiceSimulator.behind first fun x L => some x (j L)).perAsk (s.asking ask cut) (slotLeak leak) { limits with parts } (ε + (limits.queries + limits.batches * most : ℕ) * ((limits.batches * most : ℕ) * (1 / 256 ^ 32))) := by
  have each x L : Nonempty (∀ n, Ajar (eagerWorld ask cut ((all x L).world leak n)) ((some x L).perAsk.world (slotLeak leak) n) (lawOf (drawBytes 32)) [] Hit n most) ∧ (some x L).perAsk.AnswersConsistently (slotLeak leak) { limits with parts } := by
    have e := same x; clear same zk still
    generalize all x = a, some x = b at e ⊢
    cases e
    exact ⟨⟨fun n => (sitesLazy (S x) (small x) pos).world (sitesStart (S x) (small x) pos L) leak paired n⟩, remembering_consistent ((S x).slotsProgram.perAsk.simulatorFrom L) _ _ _⟩
  exact askedAt hit_rare (fun a => Twin.drawBytes_le fun s u s' v _ _ => u.trans v.symm) ask cut still (Mix.ideal_behind _) (Mix.ideal_behind fun x L => (some x (j L)).perAsk) zk (fun x L => (each x (j L)).1.some) fun x L => (each x (j L)).2
theorem kitsAt {l : QueryLog} {j : VerifiableInference.Table → VerifiableInference.Table} {J : Interface} {X : Type} {Tail : X → Type} [∀ x, Fintype (Tail x)] [∀ x, Nonempty (Tail x)] {first : RandomizedOracleAlgorithm X} (S : ∀ x, Kits.Sites Report (Tail x)) (k : ℕ) (small : ∀ x e m, (((S x).life e).Q m).slots ≤ most)
    {all some : X → VerifiableInference.Table → ServiceSimulator J (Option (List Bool × List ℕ)) (Option (List Report))} {trim : J.Part → J.Part}
    (same : ∀ x, (⟨J, all x, some x, trim⟩ : Σ J : Interface, (_ → ServiceSimulator J _ _) × (_ → ServiceSimulator J _ _) × (J.Part → J.Part)) = ⟨nodes (S x).node, (S x).simulatorFrom, (S x).firstSlotsFrom k, firstSlots k⟩)
    {s leak limits ε} (zk : Hidden l (.behind first fun x L => all x (j L)) s leak limits ε) :
    Hidden l (.behind first fun x L => some x (j L)) (s.trimming trim) (trimmedLeak (Option.map (·.take k)) leak) limits (ε + limits.queries * ((limits.batches * most : ℕ) * (1 / 256 ^ 32))) := by
  have one {x} (S : Kits.Sites Report (Tail x)) (small : ∀ e m, ((S.life e).Q m).slots ≤ most) L leak (limits : Limits _) : Nonempty (∀ n ≤ limits.batches, Shut (cutWorld (firstSlots k) ((S.simulatorFrom L).world leak n))
      ((S.firstSlotsFrom k L).world (trimmedLeak (Option.map (·.take k)) leak) n) (lawOf (drawBytes 32)) Hit n (limits.batches * most)) ∧ (S.firstSlotsFrom k L).AnswersConsistently (trimmedLeak (Option.map (·.take k)) leak) limits := by
    let g := Trim.before S.turns (Trim.all (I := Ride.Linked Unit Report) (fun e => life (S.life e) k (S.life e).any (small e)) S.toKits.program.start)
    refine ⟨⟨fun n le => g.worldFrom ?_ L leak n _ (Nat.mul_le_mul_right _ le)⟩, remembering_consistent _ _ _ _⟩
    refine Ends.bind (P := fun s => ∀ e, (s.2.2.1 e).2.2.2.2 = []) ((Ends.any _).bind fun μ _ => (Ends.each (Q := fun e y => y.2.2.2.2.2.2 = []) fun e => (Ends.any _).bind fun _ _ => .done rfl).bind fun _ u => .done u) fun s u => ?_
    refine (Ends.any _).bind fun y _ => .done ⟨⟨rfl, rfl, fun e => ⟨rfl, fun _ _ => rfl, ?_⟩⟩, ?_⟩
    · exact congrArg (_, _, ·) (by rw [u e]; rfl)
    · show ∑ e, Node.shut (s.2.2.1 e).2.2 = 0
      exact Finset.sum_eq_zero fun e _ => congrArg (List.countP _) (u e)
  have each x L : Nonempty (∀ n ≤ limits.batches, Shut (cutWorld trim ((all x L).world leak n)) ((some x L).world (trimmedLeak (Option.map (·.take k)) leak) n) (lawOf (drawBytes 32)) Hit n (limits.batches * most)) ∧
      (some x L).AnswersConsistently (trimmedLeak (Option.map (·.take k)) leak) limits := by
    have e := same x; clear same zk
    generalize all x = a, some x = b at e ⊢
    cases e; exact one _ (small x) ..
  exact Given.trimmed hit_rare _ (Mix.ideal_behind _) (Mix.ideal_behind _) zk (fun x L => (each x (j L)).1.some) fun x L => (each x (j L)).2
end FlashProve.Compiler.OwnSlot
