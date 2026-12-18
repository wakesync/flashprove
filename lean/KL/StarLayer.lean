-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StarLayer.lean: worlds that lay answers over the hash function; several side by side; one of them changes. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.StarKit
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star
open VerifiableInference Prob Posting Extending Function
open Ride hiding run_map
open HashCore.ZK (lrun prob_eq_lrun)
local notation "ROA" => RandomizedOracleAlgorithm
open RandomizedOracleAlgorithm (each)
variable {α β A B : Type} {I : Interface} {n : ℕ} {M : Fin n → Type}
local notation "Batch" => VerifiableInference.Batch
/-- Steps that ask the hash function, and answers that the adversary gets in its place. -/
structure Layer (I : Interface) where
  State : Type
  laid : State → VerifiableInference.Table
  batch : State → Batch I.Mode → ROA (Shown I × State)
  part : State → ℕ → I.Ask → ROA (Option I.Part × State)
def ask {σ : Type} (found : Option Digest) (y : BitString) (s : σ) : ROA (Digest × σ) := found.elim (.query y fun d => .done (d, s)) fun d => .done (d, s)
theorem run_ask {σ : Type} (h : Hash) (found y) (s : σ) : (ask found y s).run h = PMF.pure (found.getD (h y), s) := by cases found <;> rfl
def Layer.world (c : Layer I) (start : ROA (Commitment × I.Published × c.State)) : World RandomizedOracleAlgorithm I := ⟨c.State, start, fun b => .sample b .done, fun s y => ask (c.laid s y) y s, c.batch, c.part⟩
def plainly (s : Service I) : Layer I := ⟨s.State, fun _ _ => none, s.world.batch, s.part⟩
/-- A simulator as programs. -/
structure Program (I : Interface) (A B : Type) where
  State : Type
  laid : State → VerifiableInference.Table
  start : ROA (Commitment × I.Published × State)
  batch : State → I.Mode → List ClientRequest → A → ROA (I.BatchFile × (ℕ → I.Package) × State)
  part : State → ℕ → I.Ask → B → ROA (Option I.Part × State)
namespace Program
variable (P : Program I A B) (told : Batch I.Mode → A × B)
/-- The programs on a table of drawn answers. -/
def simulator : ServiceSimulator I A B where
  State := P.State × VerifiableInference.Table
  start _ := (P.start.answeredBy Table.answer fun _ => none).map fun z => (z.1.1, z.1.2.1, z.1.2.2, z.2)
  query s y := ((ask (P.laid s.1 y) y s.1).answeredBy Table.answer s.2).map fun z => (z.1.1, z.1.2, z.2)
  batch s m requests a := ((P.batch s.1 m requests a).answeredBy Table.answer s.2).map fun z => (z.1.1, z.1.2.1, z.1.2.2, z.2)
  part s i x b := ((P.part s.1 i x b).answeredBy Table.answer s.2).map fun z => (z.1.1, z.1.2, z.2)
def layer : Layer I where
  State := P.State × List B
  laid s := P.laid s.1
  batch s b := (P.batch s.1 b.mode b.corrupted (told b).1).bind fun y => .done ((b.mode, y.1, b.corrupted.zipIdx.map fun member => (member.1, y.2.1 member.2)), y.2.2, s.2 ++ [(told b).2])
  part s i x := s.2[i]?.elim (.done (none, s)) fun later => (P.part s.1 i x later).bind fun y => .done (y.1, y.2, s.2)
def begin : ROA (Commitment × I.Published × (P.layer told).State) := P.start.bind fun y => .done (y.1, y.2.1, y.2.2, [])
abbrev world := (P.layer told).world (P.begin told)
theorem lazy_steps (count scheduler) : ∀ (D : Adversary I) k view s T l, lrun ((P.world told).steps scheduler D k view (s, l)) T = (P.simulator.world (fun b => PMF.pure (told b)) count).steps scheduler D k view ((s, T), l)
  | .stop, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _ => rfl
  | .sample _ next, k, _, _, _, _ => congrArg (PMF.bind _) (funext fun i => lazy_steps count scheduler (next i) k ..)
  | .query y next, k, _, s, T, l => by
    have e : (P.world told).query (s, l) y = (ask (P.laid s y) y s).bind fun z => .done (z.1, z.2, l) := by
      show ask (P.laid s y) y (s, l) = _
      cases P.laid s y <;> rfl
    refine (Twin2.AtStart.lrun_made ..).trans (Eq.trans ?_ ((PMF.bind_map ..).trans (PMF.bind_map ..)).symm)
    erw [e, answeredBy_map', PMF.bind_map]
    exact congrArg _ (funext fun z => lazy_steps count scheduler (next _) k ..)
  | .nextBatch next, k + 1, view, s, T, l => by
    simp only [World.steps]
    cases scheduler view with
    | none => rfl
    | some b =>
      refine (Twin2.AtStart.lrun_made ..).trans (Eq.symm ((PMF.bind_bind ..).trans ((PMF.pure_bind ..).trans ((PMF.bind_bind ..).trans ((PMF.bind_map ..).trans ?_)))))
      erw [answeredBy_map', PMF.bind_map]
      exact congrArg _ (funext fun z => (PMF.pure_bind ..).trans (lazy_steps count scheduler (next _) k ..).symm)
  | .askPart i x next, k, _, s, T, l => by
    simp only [World.steps, Layer.world, layer, ServiceSimulator.world]
    cases l[i]? with
    | none => exact Eq.symm ((PMF.pure_bind ..).trans (lazy_steps count scheduler (next _) k ..).symm)
    | some b =>
      refine (Twin2.AtStart.lrun_made ..).trans (Eq.trans ?_ ((PMF.bind_map ..).trans (PMF.bind_map ..)).symm)
      erw [answeredBy_map', PMF.bind_map]
      exact congrArg _ (funext fun z => lazy_steps count scheduler (next _) k ..)
/-- **Drawn answers are the hash function.** -/
theorem lazy {limits : Limits I.Mode} (run : Run I limits) : VerifiableInference.Prob ((P.world told).experiment run.scheduler run.adversary run.batchCount) = eventProbability (run.ideal P.simulator fun b => PMF.pure (told b)) := funext fun E => by
  rw [prob_eq_lrun, pr_eq_expect, event_eq]
  refine congrArg₂ _ ?_ (funext fun _ => by simp [Set.indicator])
  refine (Twin2.AtStart.lrun_made ..).trans (Eq.trans ?_ ((PMF.bind_map ..).trans (PMF.bind_map ..)).symm)
  erw [answeredBy_map', PMF.bind_map]
  exact congrArg _ (funext fun z => lazy_steps ..)
end Program
def firstOf (v : Fin n → VerifiableInference.Table) : VerifiableInference.Table := fun y => (List.finRange n).findSome? (v · y)
def Program.all (P : ∀ i, Program (I.moded (M i)) A B) : Program (I.all M) A B where
  State := (∀ i, (P i).State) × List (Fin n)
  laid σ := firstOf fun i => (P i).laid (σ.1 i)
  start := (each fun i => (P i).start).bind fun a => .done (default, fun i => ((a i).1, (a i).2.1), fun i => (a i).2.2, [])
  batch σ mode requests a := ((P mode.1).batch (σ.1 _) mode.2 requests a).bind fun y => .done (y.1, y.2.1, update σ.1 _ y.2.2, σ.2 ++ [mode.1])
  part σ turn ask b := σ.2[turn]?.elim (.done (none, σ)) fun i => ((P i).part (σ.1 i) ((σ.2.take turn).count i) ask b).bind fun y => .done (y.1, update σ.1 i y.2, σ.2)
variable (c : ∀ i, Layer (I.moded (M i)))
/-- Side by side. Each runs under given answers. -/
def beside (top : (∀ i, (c i).State) → VerifiableInference.Table) (v : (∀ i, (c i).State) → Fin n → VerifiableInference.Table) : Layer (I.all M) where
  State := (∀ i, (c i).State) × List (Fin n)
  laid σ := top σ.1
  batch σ b := (((c b.mode.1).batch (σ.1 _) ⟨b.mode.2, b.members⟩).withValues (v σ.1 b.mode.1)).bind fun y => .done ((b.mode, y.1.2), update σ.1 _ y.2, σ.2 ++ [b.mode.1])
  part σ turn ask := σ.2[turn]?.elim (.done (none, σ)) fun i => (((c i).part (σ.1 i) ((σ.2.take turn).count i) ask).withValues (v σ.1 i)).bind fun y => .done (y.1, update σ.1 i y.2, σ.2)
abbrev Starts := ∀ i, ROA (Commitment × I.Published × (c i).State)
def begun (a : ∀ i, Commitment × I.Published × (c i).State) : Commitment × (I.all M).Published × (∀ i, (c i).State) × List (Fin n) := (default, fun i => ((a i).1, (a i).2.1), fun i => (a i).2.2, [])
abbrev joint (f : Starts c) := (beside c (fun σ => firstOf fun i => (c i).laid (σ i)) fun _ _ _ => none).world ((each f).bind fun a => .done (begun c a))
variable (j : Fin n)
def others (σ : ∀ i, (c i).State) := firstOf fun i => if i = j then fun _ => none else (c i).laid (σ i)
/-- All others ask through number j. -/
abbrev around (f : Starts c) := (beside c (fun σ y => (others c j σ y).or ((c j).laid (σ j) y)) fun σ i => if i = j then fun _ => none else (c j).laid (σ j)).world ((each f).bind fun a => .done (begun c a))
variable (sched : ServiceView (I.all M) → Option (Batch (Σ i, M i)))
def build : Adversary (I.all M) → ℕ → ServiceView (I.all M) → (∀ i, (c i).State) → List (Fin n) → Posting.Tree (I.moded (M j)) (ServiceView (I.all M))
  | .stop, _, v, _, _ | .nextBatch _, 0, v, _, _ => .stop v
  | .query x next, k, v, σ, who => lift (ask (others c j σ x) x ()) fun d => build (next d.1) k { v with queryLog := v.queryLog ++ [(x, d.1)] } σ who
  | .sample b next, k, v, σ, who => .sample b fun d => build (next d) k { v with randomSamples := v.randomSamples ++ [d.val] } σ who
  | .nextBatch next, k + 1, v, σ, who => (sched v).elim (.stop v) fun b =>
    let rest file σ := build (next (b.mode, file)) k { v with batches := v.batches ++ [(b.mode, file)] } σ (who ++ [b.mode.1])
    if e : b.mode.1 = j then .nextBatch v ⟨e ▸ b.mode.2, b.members⟩ fun shown => rest shown.2 σ else lift ((c _).batch (σ _) ⟨b.mode.2, b.members⟩) fun y => rest y.1.2 (update σ _ y.2)
  | .askPart t a next, k, v, σ, who =>
    let rest p σ := build (next p) k { v with parts := v.parts ++ [(t, a, p)] } σ who
    who[t]?.elim (rest none σ) fun i => if i = j then .askPart ((who.take t).count i) a fun p => rest p σ else lift ((c i).part (σ i) ((who.take t).count i) a) fun y => rest y.1 (update σ i y.2)
variable {c j sched}
theorem count_lt {who : List (Fin n)} {t i} (e : who[t]? = some i) : (who.take t).count i < who.count i := by
  obtain ⟨lt, m⟩ := List.getElem?_eq_some_iff.1 e
  conv_rhs => rw [← List.take_append_drop t who, List.drop_eq_getElem_cons lt, m]
  simp
theorem build_ok {turn} {ok : ∀ i, M i → List ClientRequest → Prop} (asks : ∀ i σ, (∀ b, ((c i).batch σ b).QueryBound turn) ∧ ∀ t a, ((c i).part σ t a).QueryBound 0)
    (fits : ∀ v, ∀ b ∈ sched v, ok b.mode.1 b.mode.2 (b.members.map (·.1))) : ∀ (D : Adversary (I.all M)) k v σ who q p s, D.Bounded q p s →
    (build c j sched D k v σ who).Batches (fun b => ok j b.mode (b.members.map (·.1))) ∧ (build c j sched D k v σ who).erase.Bounded (q + k * turn) p (who.count j)
  | .stop, _, _, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _, _, _ => by simp only [build]; exact ⟨trivial, trivial⟩
  | .sample _ next, k, _, _, _, _, _, _, b => have ih d v σ who := build_ok asks fits (next d) k v σ who _ _ _ (b d); ⟨fun d => (ih ..).1, fun d => (ih ..).2⟩
  | .query x next, k, _, σ, _, q, _, _, b => have ih d v σ who := build_ok asks fits (next d) k v σ who _ _ _ (b.2 d)
    ⟨lift_batches (fun _ => (ih ..).1) _, (lift_bounded (fun _ => (ih ..).2) _ 1 (by cases others c j σ x; exacts [fun _ => trivial, trivial])).mono (by have := b.1; omega) le_rfl⟩
  | .nextBatch next, k + 1, v, σ, who, q, _, _, b => by
    have ih d v σ who := build_ok asks fits (next d) k v σ who _ _ _ (b d)
    rw [build]
    cases e : sched v with
    | none => exact ⟨trivial, trivial⟩
    | some x =>
      obtain ⟨⟨i, m⟩, members⟩ := x
      by_cases u : i = j
      · subst u
        simp only [Option.elim, dif_pos]
        exact ⟨⟨fits v _ e, fun _ => (ih ..).1⟩, fun _ => Eq.mp (by rw [List.count_append, List.count_singleton_self]) ((ih _ _ _ (who ++ [i])).2.mono (by rw [Nat.succ_mul]; omega) le_rfl)⟩
      simp only [Option.elim, dif_neg u]
      refine ⟨lift_batches (fun _ => (ih ..).1) _, (lift_bounded (q := q + k * turn) (fun _ => ?_) _ _ ((asks ..).1 _)).mono (by rw [Nat.succ_mul]; omega) le_rfl⟩
      exact (show (who ++ [i]).count j = who.count j by simp [u]) ▸ (ih ..).2
  | .askPart t a next, k, v, σ, who, q, p, _, b => by
    have ih d v σ who := build_ok asks fits (next d) k v σ who _ _ _ (b.2.2 d)
    rw [build]
    cases e : who[t]? with
    | none => exact (ih ..).imp_right (·.mono le_rfl (Nat.sub_le ..))
    | some i =>
      by_cases u : i = j
      · subst u; simp only [Option.elim, if_true]; exact ⟨fun _ => (ih ..).1, b.1, count_lt e, fun _ => (ih ..).2⟩
      simp only [Option.elim, if_neg u]
      exact ⟨lift_batches (fun _ => (ih ..).1) _, (lift_bounded (fun _ => (ih ..).2) _ _ ((asks ..).2 ..)).mono le_rfl (Nat.sub_le ..)⟩
theorem lift_out {Out : Type} (d : Layer I) (start) (k : α → Posting.Tree I Out) (m s) : ∀ x : ROA α, (lift x k).out (d.world start) m s = (x.withValues (d.laid s)).bind fun a => (k a).out (d.world start) m s
  | .done _ => rfl
  | .sample b next => congrArg (RandomizedOracleAlgorithm.sample b) (funext fun i => lift_out d start k m s (next i))
  | .query y next => by
    have ih z := lift_out d start k m s (next z)
    show (ask (d.laid s y) y s).bind _ = _
    rw [RandomizedOracleAlgorithm.withValues]
    cases d.laid s y
    exacts [congrArg (RandomizedOracleAlgorithm.query y) (funext ih), ih _]
theorem values_none : ∀ x : ROA α, x.withValues (fun _ => none) = x
  | .done _ => rfl
  | .query y k => congrArg (RandomizedOracleAlgorithm.query y) (funext fun d => values_none (k d))
  | .sample b k => congrArg (RandomizedOracleAlgorithm.sample b) (funext fun d => values_none (k d))
/-- A layer sits in another. -/
structure Sits (d d' : Layer I) (φ : d.State → d'.State) : Prop where
  laid : ∀ s, d'.laid (φ s) = d.laid s
  batch : ∀ s b, d'.batch (φ s) b = (d.batch s b).bind fun y => .done (y.1, φ y.2)
  part : ∀ s t a, d'.part (φ s) t a = (d.part s t a).bind fun y => .done (y.1, φ y.2)
theorem others_update (σ z) : others c j (update σ j z) = others c j σ := congrArg firstOf (funext fun i => by split; exacts [rfl, by rw [update_of_ne ‹_›]])
variable {d : Layer (I.moded (M j))} {φ} (sits : Sits d (c j) φ) (start : ROA (Commitment × I.Published × d.State)) (f : Starts c)
include sits
theorem build_out : ∀ (D : Adversary (I.all M)) k m v σ who s, k ≤ m → (build c j sched D k v σ who).out (d.world start) m s = (around c j f).steps sched D k v (update σ j (φ s), who)
  | .stop, _, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _, _ => by simp only [build]; rfl
  | .sample b next, k, m, _, _, _, _, le => congrArg (RandomizedOracleAlgorithm.sample b) (funext fun i => build_out (next i) k m _ _ _ _ le)
  | .query x next, k, m, v, σ, who, s, le => by
    have ih z v := build_out (next z) k m v σ who s le
    rw [build, lift_out]
    simp only [ih]
    show _ = (ask ((others c j (update σ j (φ s)) x).or ((c j).laid (update σ j (φ s) j) x)) x _).bind _
    rw [others_update, update_self, sits.laid]
    cases others c j σ x; swap; · rfl
    simp only [ask, Option.elim, RandomizedOracleAlgorithm.withValues, Option.none_or]
    cases d.laid s x <;> rfl
  | .nextBatch next, k + 1, 0, _, _, _, _, le => absurd le (by omega)
  | .nextBatch next, k + 1, m + 1, v, σ, who, s, le => by
    have ih z m v σ who s := build_out (next z) k m v σ who s
    rw [build, World.steps]
    cases sched v with
    | none => rfl
    | some x =>
      obtain ⟨⟨i, mode⟩, members⟩ := x
      refine Eq.trans ?_ (Ride.assoc ..).symm
      by_cases u : i = j
      · subst u
        simp only [Option.elim, dif_pos, if_true, update_self, values_none, update_idem]
        erw [sits.batch, Ride.assoc]
        exact congrArg _ (funext fun y => ih _ m _ _ _ _ (by omega))
      simp only [Option.elim, dif_neg u, if_neg u, lift_out, update_self, update_of_ne u, sits.laid, ← update_comm u]
      exact congrArg _ (funext fun y => ih _ (m + 1) _ _ _ _ (by omega))
  | .askPart t a next, k, m, v, σ, who, s, le => by
    have ih z v σ s := build_out (next z) k m v σ who s le
    rw [build, World.steps]
    show _ = RandomizedOracleAlgorithm.bind (who[t]?.elim _ _) _
    cases who[t]? with
    | none => exact ih ..
    | some i =>
      refine Eq.trans ?_ (Ride.assoc ..).symm
      by_cases u : i = j
      · subst u
        simp only [Option.elim, if_true, update_self, values_none, update_idem]
        erw [sits.part, Ride.assoc]
        exact congrArg _ (funext fun y => ih ..)
      simp only [Option.elim, if_neg u, lift_out, update_self, update_of_ne u, sits.laid, ← update_comm u]
      exact congrArg _ (funext fun y => ih ..)
omit sits in
def rootOf (g : Starts c) (D : Commitment → (I.all M).Published → Adversary (I.all M)) (k : ℕ) (id : Commitment) (p : I.Published) := lift (each g) fun a =>
  let shown := update (begun c a).2.1 j (id, p); build c j sched (D default shown) k { commitment := default, published := shown } (begun c a).2.2.1 []
theorem root_out {g : Starts c} (same : ∀ i ≠ j, g i = f i) (own : f j = start.bind fun y => .done (y.1, y.2.1, φ y.2.2)) (none : ∀ h, ∀ y ∈ (start.run h).support, d.laid y.2.2 = fun _ => none) (D k) :
    VerifiableInference.Prob (start.bind fun s => (rootOf (sched := sched) g D k s.1 s.2.1).out (d.world start) k s.2.2) = VerifiableInference.Prob ((around c j f).experiment sched D k) := funext fun E =>
  MeasureTheory.lintegral_congr fun h => congrArg (eventProbability · E) (by
    refine Eq.trans ?_ (congrArg _ (Ride.assoc ..)).symm
    rw [Ride.run_bind, Ride.run_bind, each_first j same, own, Ride.run_map, PMF.bind_bind, PMF.bind_map]
    refine Links.bind_congr_support fun y m => ?_
    simp only [rootOf, lift_out, none h y m, values_none, build_out sits start f _ _ _ _ _ _ _ le_rfl, Ride.run_bind, comp_def, PMF.bind_map]
    refine congrArg _ (funext fun a => ?_)
    have e : begun c (update a j (y.1, y.2.1, φ y.2.2)) = (default, update (begun c a).2.1 j (y.1, y.2.1), update (begun c a).2.2.1 j (φ y.2.2), []) := by
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)) <;> by_cases u : i = j <;> (try subst u) <;> simp [begun, *]
    rw [e]; symm; exact PMF.pure_bind ..)
end FlashProve.Compiler.Star
