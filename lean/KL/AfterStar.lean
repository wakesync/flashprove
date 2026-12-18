-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AfterStar.lean: the steps between worlds of KL/Star*, under a table of given answers. The text is that of these files. -/
import KL.AfterBase
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star.At
variable [Star.At.Given]
open VerifiableInference Ride Prob HashCore HashCore.ZK Posting Extending
open RandomizedOracleAlgorithm (each)
variable {α β γ δ Ω : Type} {I : Interface}
theorem prob_le {a : ROA α} {b : ROA β} {E F c} (le : ∀ h, eventProbability (a.run h) E ≤ eventProbability (b.run h) F + c) : Star.At.Chance a E ≤ Star.At.Chance b F + c := by
  exact (prob_add b F le).trans_eq (by rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one])
variable {W W' : World RandomizedOracleAlgorithm I} {limits : Limits I.Mode}
theorem Below.near {c} (k : Below W W' limits c) : W.NearAt W' limits c := fun run => distance_le (k run)
theorem Below.trans {W'' c c'} (k : Below W W' limits c) (k' : Below W' W'' limits c') : Below W W'' limits (c' + c) := fun run E => (k run E).trans ((add_le_add_left (k' run E) _).trans_eq (add_assoc ..))
theorem Below.of_along {c} (k : ∀ h, ∃ R, Along (W.at h) (W'.at h) (fun b => limits.admits b.mode (b.members.map (·.1))) R ∧ ∀ n ≤ limits.batches,
    Lift (W.start.run h) (W'.start.run h) (fun c a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ R n limits.queries c a.2.2 b.2.2) c) : Below W W' limits c := fun run E => prob_le fun h => by
  obtain ⟨R, a, b⟩ := k h
  rw [World.experiment_at, World.experiment_at]; exact a.experiment run (b _ run.few) E
/-- **A tree of moves is a run.** -/
theorem tree_near {Out : Type} {ε} (near : W.NearAt W' limits ε) (root : Commitment → I.Published → Posting.Tree I Out) {n} (few : n ≤ limits.batches)
    (ok : ∀ c p, (root c p).Batches (fun b => limits.admits b.mode (b.members.map (·.1))) ∧ (root c p).erase.Bounded limits.queries limits.parts 0) (E) :
    Star.At.Chance (W.start.bind fun s => (root s.1 s.2.1).out W n s.2.2) E ≤ Star.At.Chance (W'.start.bind fun s => (root s.1 s.2.1).out W' n s.2.2) E + ε := by
  have := near ⟨scheduler root, fun c p => (root c p).erase, n, fun v b m => Tree.replay_batch _ (ok _ _).1 _ _ _ _ b m, fun c p => (ok c p).2, few⟩
  have e (V : World RandomizedOracleAlgorithm I) : (V.start.bind fun s => (root s.1 s.2.1).out V n s.2.2) = _ := (experiment_back V root n).symm
  rw [e, e]
  simp only [statisticalDistance, Chance, Extending.run_map, eventProbability, PMF.toOuterMeasure_map_apply] at this ⊢
  exact tsub_le_iff_left.1 ((le_max_left _ _).trans ((le_iSup_of_le (back root ⁻¹' E) le_rfl).trans this))
end FlashProve.Compiler.Star.At
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star.At
variable [Star.At.Given]
open VerifiableInference Ride Counted Prob HashCore HashCore.ZK
open RandomizedOracleAlgorithm (each)
open HashCore.Hide.Twin2.Addr (labLaw)
attribute [-simp] evaluate_hash
variable {K Z α β γ : Type} {h : Hash}
theorem Under.mono {q q' ε} {a b : Z → ROA α} (u : Under q ε a b) (le : q' ≤ q) : Under q' ε a b := fun pre z k p p' v => u pre z k p p' (v.trans le)
theorem Under.use {q ε} {a b : Z → ROA α} (u : Under q ε a b) {W V : Type} {pre : ROA W} (z : W → Z) {k : W → α → ROA V} {p p'} (le : p + p' ≤ q) (v : pre.QueryBound p) (w : ∀ y x, (k y x).QueryBound p') (E) :
    Star.At.Chance (pre.bind fun y => (a (z y)).bind (k y)) E ≤ Star.At.Chance (pre.bind fun y => (b (z y)).bind (k y)) E + ε := u pre z k p p' le v w E
theorem Under.then {Y q c ε} {a b : Z → ROA α} (u : Under (q + c) ε a b) (φ : Y → Z) {k : Y → α → ROA β} (few : ∀ y x, (k y x).QueryBound c) : Under q ε (fun y => (a (φ y)).bind (k y)) fun y => (b (φ y)).bind (k y) :=
  fun pre z k' p p' v w w' E => by simp only [Ride.assoc]; exact u pre (φ ∘ z) _ p (c + p') (by omega) w (fun _ _ => ManyProofsKit.qb_bind (few ..) fun _ => w' ..) E
theorem Under.each {c ε} : ∀ {n q} {α : Fin n → Type} {a b : ∀ i, Z → ROA (α i)}, (∀ i, Under (q + n * c) ε (a i) (b i)) → (∀ i z, (a i z).QueryBound c ∧ (b i z).QueryBound c) →
    Under q (n * ε) (fun z => each (a · z)) fun z => each (b · z)
  | 0, _, _, _, _, _, _ => fun _ _ _ _ _ _ _ _ _ => le_self_add
  | n + 1, q, _, a, b, u, few => fun pre z k p p' v w w' E => by
    have one := u 0 pre z (fun y x => (RandomizedOracleAlgorithm.each fun i => a i.succ (z y)).bind fun rest => k y (Fin.cons x rest)) p (n * c + p') (by rw [Nat.succ_mul]; omega) w
      (fun _ _ => ManyProofsKit.qb_bind (qb_each fun i => (few _ _).1) fun _ => w' ..) E
    have two := Star.At.Under.each (q := q + c) (fun i => Star.At.Under.mono (u i.succ) (by rw [Nat.succ_mul]; omega)) (fun i => few i.succ) (pre.bind fun y => (b 0 (z y)).bind fun x => .done (y, x)) (z ·.1)
      (fun y rest => k y.1 (Fin.cons y.2 rest)) (p + c) p' (by omega) (ManyProofsKit.qb_bind w fun _ => qb_done (few ..).2 _) (fun _ _ => w' ..) E
    simp only [RandomizedOracleAlgorithm.each, Ride.assoc, Nat.cast_succ, add_mul, one_mul, ← add_assoc] at one two ⊢
    exact one.trans (add_le_add two le_rfl)
end FlashProve.Compiler.Star.At
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star.At
variable [Star.At.Given]
open VerifiableInference Prob Posting Extending Function
open Ride hiding run_map
open HashCore.ZK (lrun prob_eq_lrun)
local notation "ROA" => RandomizedOracleAlgorithm
open RandomizedOracleAlgorithm (each)
variable {α β A B : Type} {I : Interface} {n : ℕ} {M : Fin n → Type}
local notation "Batch" => VerifiableInference.Batch
namespace Program
open _root_.FlashProve.Compiler.Star.Program
variable (P : Program I A B) (told : Batch I.Mode → A × B)
/-- **Drawn answers are the hash function.** -/
theorem lazy {limits : Limits I.Mode} (run : Run I limits) : Star.At.Chance ((P.world told).experiment run.scheduler run.adversary run.batchCount) = eventProbability (run.ideal (P.simulatorFrom table) fun b => PMF.pure (told b)) := funext fun E => by
  rw [prob_eq_lrun, pr_eq_expect, event_eq]
  refine congrArg₂ _ ?_ (funext fun _ => by simp [Set.indicator])
  refine (Twin2.AtStart.lrun_made ..).trans (Eq.trans ?_ ((PMF.bind_map ..).trans (PMF.bind_map ..)).symm)
  erw [answeredBy_map', PMF.bind_map]
  exact congrArg _ (funext fun z => (lazy_steps P told run.batchCount ..).trans (steps_from ..).symm)
end Program
variable (c : ∀ i, Layer (I.moded (M i)))
variable (j : Fin n)
variable (sched : ServiceView (I.all M) → Option (Batch (Σ i, M i)))
variable {c j sched}
variable {d : Layer (I.moded (M j))} {φ} (sits : Sits d (c j) φ) (start : ROA (Commitment × I.Published × d.State)) (f : Starts c)
include sits
theorem root_out {g : Starts c} (same : ∀ i ≠ j, g i = f i) (own : f j = start.bind fun y => .done (y.1, y.2.1, φ y.2.2)) (none : ∀ h, ∀ y ∈ (start.run h).support, d.laid y.2.2 = fun _ => none) (D k) :
    Star.At.Chance (start.bind fun s => (rootOf (sched := sched) g D k s.1 s.2.1).out (d.world start) k s.2.2) = Star.At.Chance ((around c j f).experiment sched D k) := funext fun E =>
  MeasureTheory.lintegral_congr fun h => congrArg (eventProbability · E) (by
    refine Eq.trans ?_ (congrArg _ (Ride.assoc ..)).symm
    rw [Ride.run_bind, Ride.run_bind, each_first j same, own, Ride.run_map, PMF.bind_bind, PMF.bind_map]
    refine Links.bind_congr_support fun y m => ?_
    simp only [rootOf, lift_out, none h y m, values_none, build_out sits start f _ _ _ _ _ _ _ le_rfl, Ride.run_bind, comp_def, PMF.bind_map]
    refine congrArg _ (funext fun a => ?_)
    have e : begun c (update a j (y.1, y.2.1, φ y.2.2)) = (default, update (begun c a).2.1 j (y.1, y.2.1), update (begun c a).2.2.1 j (φ y.2.2), []) := by
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)) <;> by_cases u : i = j <;> (try subst u) <;> simp [begun, *]
    rw [e]; symm; exact PMF.pure_bind ..)
end FlashProve.Compiler.Star.At
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star.At
variable [Star.At.Given]
open VerifiableInference Prob Posting Extending Function
open Ride hiding run_map
open RandomizedOracleAlgorithm (each)
local notation "Batch" => VerifiableInference.Batch
variable {α β A B : Type} {I : Interface} {n : ℕ} {M : Fin n → Type}
variable (s : ∀ i, Service (I.moded (M i))) (P : ∀ i, Program (I.moded (M i)) A B) (told : ∀ i, Batch (M i) → A × B)
variable {s P} {turn rate b q p : ℕ} {N : Fin n → ℕ} (meet : ∀ i, Meet (s i) (P i) turn rate (N i) b) {admits : ∀ i, M i → List ClientRequest → Prop}
theorem into (j : Fin n) : Below (joint _ (starts s P told j)) (around _ j (starts s P told j)) (Limits.all admits b q p) 0 := .of_along fun h => by
  refine ⟨fun _ _ _ σ σ' => σ = σ' ∧ (σ.1 j).isLeft, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun k _ => ?_⟩
  · rintro _ _ _ σ _ y ⟨rfl, l⟩
    simp only [World.at, Layer.world, run_ask]
    exact .pure ⟨congrArg (Option.getD · _) (first_last _ j y (.inl (congrFun (left_none told l) y))).symm, rfl, l⟩
  · rintro _ _ _ σ _ x - ⟨rfl, l⟩
    simp only [World.at, Layer.world, beside, left_none told l, ite_self, values_none, Ride.run_map]
    exact .maps fun y m => ⟨rfl, rfl, keep (γ := fun i => (two s P told i).State) (Q := fun _ z => z.isLeft) l fun l => (left_stays l h).1 _ y m⟩
  · rintro _ _ _ σ _ t a ⟨rfl, l⟩
    simp only [World.at, Layer.world, beside, left_none told l, ite_self, values_none]
    cases σ.2[t]?; · exact .pure ⟨rfl, rfl, l⟩
    simp only [Option.elim, Ride.run_map]
    exact .maps fun y m => ⟨rfl, rfl, keep (γ := fun i => (two s P told i).State) (Q := fun _ z => z.isLeft) l fun l => (left_stays l h).2 _ _ y m⟩
  simp only [Layer.world, Ride.run_map]
  exact .maps fun a m => ⟨rfl, rfl, rfl, left_starts told le_rfl _ (mem_each m j)⟩
include meet
theorem outOf (j : Fin n) : Below (around _ j (starts s P told (j + 1))) (joint _ (starts s P told (j + 1))) (Limits.all admits b q p) (b * ((rate * N j : ℕ) * (1 / 2 ^ 256))) := .of_along fun h => by
  generalize e : ((rate * N j : ℕ) * (1 / 2 ^ 256) : ℝ≥0∞) = δ
  let Q k i (z : (two s P told i).State) : Prop := z.elim (fun _ => False) fun z => (meet i).Room k z.1
  refine ⟨fun k _ c σ σ' => σ = σ' ∧ (∀ i, j < i → (σ.1 i).isLeft) ∧ Q k j (σ.1 j) ∧ c = k * δ, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun k le => .mono ?_ (mul_le_mul_left (Nat.cast_le.2 le) _)⟩
  · rintro _ _ _ σ _ y ⟨rfl, l⟩
    simp only [World.at, Layer.world, run_ask]
    exact .pure ⟨congrArg (Option.getD · _) (first_last _ j y (.inr fun i lt => congrFun (left_none told (l.1 i lt)) y)), rfl, l⟩
  · rintro k _ _ σ _ ⟨⟨i, m⟩, members⟩ - ⟨rfl, l, r, rfl⟩
    simp only [World.at, Layer.world, beside, values_none, Ride.run_map, Nat.cast_succ, add_mul, one_mul]
    refine .near (fun F one => ?_) (.maps fun y mem => ⟨rfl, rfl, fun i' lt => keep (γ := fun i => (two s P told i).State) (Q := fun _ z => z.isLeft) (l i' lt) fun l => (left_stays l h).1 _ y mem, ?_, rfl⟩)
    · split; · rw [values_none]; exact le_self_add
      have cover : Covered ((two s P told j).laid (σ.1 j)) (N j) := by revert r; cases σ.1 j; exacts [False.elim, fun r => ((meet j).room _ _ r).1]
      rw [Ride.run_withValues]
      cases σ.1 i <;> simp only [either, Sum.elim_inl, Sum.elim_inr, plainly, Program.layer, Service.world, bind, pure, Ride.run_map, expect_map]
      exacts [e ▸ (meet i).shy _ _ _ _ _ _ cover _ fun _ => one _, by erw [(meet i).blind _ _ _ _ _ _ _ cover]; exact le_self_add]
    by_cases u : j = i
    · subst u
      dsimp only; rw [update_self]
      revert r mem; cases σ.1 j; · exact fun r => r.elim
      intro r mem
      obtain ⟨_, mem₀, rfl⟩ := mem_map_run mem; obtain ⟨z, mem', rfl⟩ := mem_map_run mem₀
      exact ((meet j).less _ _ r).2 _ _ _ _ z mem'
    dsimp only; rw [update_of_ne u]
    revert r; cases σ.1 j; exacts [id, fun r => ((meet j).less _ _ r).1]
  · rintro k _ _ σ _ t a ⟨rfl, l, r, rfl⟩
    simp only [World.at, Layer.world, beside, Twin2.withValues_of_quiet _ _ ((two_asks told meet _ _).2 ..)]
    cases σ.2[t]?; · exact .pure ⟨rfl, rfl, l, r, rfl⟩
    rename_i i
    simp only [Option.elim, Ride.run_map]
    refine .maps fun y mem => ⟨rfl, rfl, fun i' lt => keep (γ := fun i => (two s P told i).State) (Q := fun _ z => z.isLeft) (l i' lt) fun l => (left_stays l h).2 _ _ y mem, keep (Q := Q k) r ?_, rfl⟩
    revert mem; cases σ.1 i; · exact fun _ r => r.elim
    rename_i z
    intro mem r
    obtain ⟨_, mem', rfl⟩ := mem_map_run mem
    simp only [Program.layer] at mem'
    revert mem'; cases z.2[(σ.2.take t).count i]? <;> intro mem'
    · cases (PMF.mem_support_pure_iff ..).1 mem'; exact r
    obtain ⟨w, u, rfl⟩ := mem_map_run mem'
    exact ((meet i).room _ _ r).2 _ _ _ _ w u
  simp only [Layer.world, Ride.run_map]
  refine .maps fun a m => ⟨rfl, rfl, rfl, fun i lt => left_starts told lt _ (mem_each m i), ?_, rfl⟩
  have := mem_each m j
  rw [starts, if_pos (Nat.lt_succ_self _)] at this
  obtain ⟨_, u, v⟩ := mem_map_run this; obtain ⟨z, u', rfl⟩ := mem_map_run u
  show Q k j (a j).2.2
  rw [v]; exact ((meet j).start h z u').2 k le
omit meet
theorem atFirst : Below (Service.all s).world (joint _ (starts s P told 0)) (Limits.all admits b q p) 0 := .of_along fun h => by
  have up (σ : ∀ i, (s i).State) (i z) : update (fun i => (Sum.inl (σ i) : (two s P told i).State)) i (.inl z) = fun i' => .inl (update σ i z i') := funext fun i' => (apply_update (fun i => Sum.inl) σ i z i').symm
  refine ⟨fun _ _ _ σ σ' => σ' = (fun i => .inl (σ.1 i), σ.2), ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun k _ => ?_⟩
  · rintro _ _ _ σ _ y rfl
    simp only [World.at, Layer.world, run_ask]
    exact .pure ⟨(congrArg (Option.getD · (h y)) (show List.findSome? (fun _ => none) (List.finRange n) = none by simp)).symm, rfl⟩
  · rintro _ _ _ σ _ x - rfl
    simp only [World.at, Layer.world, beside, values_none, either, plainly, Sum.elim_inl, Service.world, Service.all, bind, pure, Ride.run_map, PMF.map_comp]
    exact .maps fun y m => ⟨rfl, Prod.ext (up ..) rfl⟩
  · rintro _ _ _ σ _ t a rfl
    simp only [World.at, Layer.world, beside, values_none, either, plainly, Sum.elim_inl, Service.world, Service.all]
    cases σ.2[t]?; · exact .pure ⟨rfl, rfl⟩
    simp only [Option.elim, Ride.run_map, PMF.map_comp]
    exact .maps fun y m => ⟨rfl, Prod.ext (up ..) rfl⟩
  simp only [Layer.world, Service.world, Service.all, Ride.run_map]
  rw [each_map (g := starts s P told 0) (f := fun i => (s i).start) (h := h) _ fun i => Ride.run_map .., PMF.map_comp]
  exact .maps fun a m => ⟨rfl, rfl, rfl⟩
theorem atLast : Below (joint _ (starts s P told n)) ((Program.all P).world (leakOfAll told)) (Limits.all admits b q p) 0 := .of_along fun h => by
  have up (σ : ∀ i, (P i).State) (l : Fin n → List B) (i z w) : update (fun i => (Sum.inr (σ i, l i) : (two s P told i).State)) i (.inr (z, w)) = fun i' => .inr (update σ i z i', update l i w i') :=
    funext fun i' => by by_cases e : i' = i <;> (try subst e) <;> simp [*]
  refine ⟨fun _ _ _ σ σ' => ∃ l : Fin n → List B, σ = (fun i => .inr (σ'.1.1 i, l i), σ'.1.2) ∧ σ'.2.length = σ'.1.2.length ∧ (∀ i, (l i).length = σ'.1.2.count i) ∧
    ∀ t i, σ'.1.2[t]? = some i → (l i)[(σ'.1.2.take t).count i]? = σ'.2[t]?, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun k _ => ?_⟩
  · rintro _ _ _ _ σ y ⟨l, rfl, r⟩
    simp only [World.at, Layer.world, run_ask]
    exact .pure ⟨rfl, l, rfl, r⟩
  · rintro _ _ _ _ ⟨⟨σ, who⟩, later⟩ ⟨⟨i, m⟩, members⟩ - ⟨l, rfl, u, v, w⟩
    simp only [World.at, Layer.world, beside, values_none, either, Program.layer, Program.all, Sum.elim_inr, Ride.run_map, PMF.map_comp] at u v w ⊢
    refine .maps fun y _ => ⟨rfl, _, Prod.ext (up ..) rfl, by simp [u], fun i' => ?_, fun t i' e => ?_⟩
    · by_cases e : i' = i; exacts [by subst e; simp [v], by simp [e, Ne.symm e, v]]
    simp only [comp_apply] at e ⊢
    by_cases lt : t < who.length
    · rw [List.getElem?_append_left lt] at e
      rw [List.take_append_of_le_length lt.le, List.getElem?_append_left (u ▸ lt), ← w t i' e]
      by_cases c : i' = i
      · subst c; rw [update_self, List.getElem?_append_left (v _ ▸ count_lt e)]
      · rw [update_of_ne c]
    obtain rfl : t = who.length := by have := (List.getElem?_eq_some_iff.1 e).1; simp at this; omega
    obtain rfl : i = i' := by simpa using e
    rw [update_self, List.take_left' rfl, ← v, ← u]; simp; rfl
  · rintro _ _ _ _ ⟨⟨σ, who⟩, later⟩ t a ⟨l, rfl, u, v, w⟩
    simp only [World.at, Layer.world, beside, values_none, either, Program.layer, Program.all, Sum.elim_inr] at u v w ⊢
    cases e : who[t]? with
    | none => rw [List.getElem?_eq_none_iff.2 (u ▸ List.getElem?_eq_none_iff.1 e)]; exact .pure ⟨rfl, l, rfl, u, v, w⟩
    | some i =>
      simp only [Option.elim_some, w t i e]
      cases later[t]? with
      | none => exact .pure ⟨rfl, l, Prod.ext (update_eq_self ..) rfl, u, v, w⟩
      | some x =>
        simp only [Option.elim_some, Ride.run_map, PMF.map_comp]
        exact .maps fun y _ => ⟨rfl, l, Prod.ext ((up ..).trans (by rw [update_eq_self]; rfl)) rfl, u, v, w⟩
  simp only [Layer.world, Program.begin, Program.all, Ride.run_map]
  rw [each_map (g := starts s P told n) (f := fun i => (P i).start) (h := h) (fun i y => (y.1, y.2.1, .inr (y.2.2, []))) fun i => by
    rw [starts, if_pos i.2]; exact (Ride.run_map ..).trans ((congrArg _ (Ride.run_map ..)).trans (PMF.map_comp ..)), PMF.map_comp]
  erw [PMF.map_comp]
  exact .maps fun a m => ⟨rfl, rfl, fun _ => [], rfl, rfl, fun _ => rfl, nofun⟩
end FlashProve.Compiler.Star.At
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star.At
variable [Star.At.Given]
open VerifiableInference Ride Counted
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
open FlashProve.Posting Extending in
/-- Only the start of the extension asks. -/
theorem extendedOnce {I J : Interface} {A B} {service : Service I} {X : ServiceSimulator I A B} {leak error} (e : Extension I J) {bound : ℕ} (few : e.AsksAtMost bound) (batch : ∀ σ y, (e.batch σ y).QueryBound 0)
    (part : ∀ σ i a p, (e.part σ i a p).QueryBound 0) (limits : Limits I.Mode) (hides : service.world.SimulatedAt X leak { limits with queries := limits.queries + bound } error) :
    (service.world.extend e).SimulatedAt (X.extend e) (fun batch => leak ⟨e.mode batch.mode, batch.members⟩) (limits.on e.mode) error := by
  intro run
  have bounded (A : Adversary J) : ∀ n v own q p s, A.Bounded q p s → (Extending.build e run.scheduler A n v own).erase.Bounded q p s := by
    induction A with
    | stop => exact fun _ _ _ _ _ _ _ => trivial
    | query x next ih => intro n v own q p s h; rw [Extending.build]; exact (lift_bounded (fun r : Digest × e.State => ih r.1 n _ r.2 _ _ _ (h.2 _)) _ 1 (few.query own x)).mono (q' := q) (by have := h.1; omega) le_rfl
    | sample b next ih => exact fun n v own q p s h d => ih d n _ own _ _ _ (h d)
    | nextBatch next ih =>
      rintro (_ | n) v own q p s h; · trivial
      rw [Extending.build]
      cases run.scheduler v; exacts [trivial, fun shown => lift_bounded (fun r => ih _ n _ r.2.2 _ _ _ (h _)) _ 0 (batch own shown)]
    | askPart i a next ih =>
      intro n v own q p s h
      have rest y := lift_bounded (fun r => ih r.1 n { v with parts := v.parts ++ [(i, a, r.1)] } r.2 _ _ _ (h.2.2 _)) _ 0 (part own i a y)
      rw [Extending.build]
      cases e.asks own i a; exacts [(rest none).mono le_rfl (Nat.sub_le _ _), ⟨h.1, h.2.1, rest⟩]
  have near := hides { below few part run with bounded c p := lift_bounded (fun r : J.Published × e.State => bounded _ run.batchCount { commitment := c, published := r.1 } r.2 _ _ _ (run.bounded c r.1)) _ bound (few.start c p) }
  rw [Run.ideal, ideal X leak run.batchCount run.adversary run.bounded, real]
  simp only [Run.ideal, statisticalDistance, Star.At.Chance, Extending.run_map, eventProbability, PMF.toOuterMeasure_map_apply] at near ⊢
  exact iSup_le fun event => (le_iSup_of_le (back (root e run.scheduler run.adversary run.batchCount) ⁻¹' event) le_rfl).trans near
theorem remembered {I : Interface} [Inhabited I.Package] {A B} {s : Service I} {X : ServiceSimulator I A B} {leak limits error} (k : s.world.SimulatedAt X leak limits error) : s.world.SimulatedAt (X.extend (same I).remembering) leak limits error := by
  have few : (same I).AsksAtMost 0 := ⟨fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ => trivial⟩
  have ext := extendedOnce (same I).remembering (remembering_asks few) (fun _ _ => trivial) (fun _ _ _ _ => trivial) limits k
  refine near_simulated (W' := s.world.extend (same I).remembering) (Star.At.Below.near (.of_along fun h => ⟨fun _ _ _ a b => ∃ log, b = ((log, ()), a) ∧ ∀ q ∈ log, q.2 = h q.1, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun _ _ => ?_⟩)) fun run => ext run
  · rintro _ _ _ a _ y ⟨log, rfl, logged⟩
    simp only [World.at, World.extend, Extension.remembering]
    cases u : List.lookup y log
    exacts [Lift.pure ⟨rfl, _, rfl, List.forall_mem_cons.2 ⟨rfl, logged⟩⟩, Lift.pure ⟨(logged _ (Twin2.mem_of_lookup _ _ _ u)).symm, _, rfl, logged⟩]
  · rintro _ _ _ a _ ⟨m, members⟩ - ⟨log, rfl, logged⟩
    refine .of (Ride.run_bind ..) ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) (Lift.both fun y _ => Lift.pure ⟨Prod.ext rfl (Prod.ext rfl ?_), _, rfl, logged⟩)
    dsimp only; rw [corrupted_eq ⟨m, members⟩ y.2.1]
    refine List.ext_getElem (by simp) fun j u v => ?_
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem?_eq_getElem u]
    rfl
  · rintro _ _ _ a _ j y ⟨log, rfl, logged⟩
    exact .of (PMF.bind_pure _).symm (Ride.run_bind ..) (Lift.both fun y _ => Lift.pure ⟨rfl, _, rfl, logged⟩)
  exact .of (PMF.bind_pure _).symm (Ride.run_bind ..) (Lift.both fun y _ => Lift.pure ⟨rfl, rfl, _, rfl, nofun⟩)
section
open Posting Extending
variable {I : Interface} {M P : Type}
theorem same_start (c : Layer I) {a b : RA (Commitment × I.Published × c.State)} (e : ∀ h, a.run h = b.run h) (limits) : Below (c.world a) (c.world b) limits 0 := .of_along fun h =>
  have same {α : Type} {μ : PMF α} {R δ} (t : ∀ x, R δ x x) : Lift μ μ R δ := PMF.bind_pure μ ▸ Lift.both fun x _ => .pure (t x)
  ⟨fun _ _ _ => Eq, ⟨fun _ => rfl, by rintro _ _ _ _ _ _ rfl; exact same fun _ => ⟨rfl, rfl⟩, by rintro _ _ _ _ _ _ _ rfl; exact same fun _ => ⟨rfl, rfl⟩, by rintro _ _ _ _ _ _ _ rfl; exact same fun _ => ⟨rfl, rfl⟩⟩,
    fun _ _ => by simp only [Layer.world, e]; exact same fun _ => ⟨rfl, rfl, rfl⟩⟩
namespace Wrap
open _root_.FlashProve.Compiler.Star.Wrap
variable (w : Wrap I M P) (c : Layer I)
variable (sched : ServiceView w.face → Option (Batch M))
variable {w c sched} {seen : w.State → ℕ → ℕ} (more : ∀ σ m s, seen (w.next σ m) (s + 1) = seen σ s + (w.pass σ m).isLeft.toNat) (low : ∀ σ s, ∀ j < s, ∀ i ∈ w.place σ j, i < seen σ s)
include more low
/-- **Near worlds stay near.** -/
theorem near {c' : Layer I} {a a' b q p cost ε} {admits : I.Mode → List ClientRequest → Prop} {admits'} (near : (c.world a).NearAt (c'.world a') ⟨admits, b + w.first.isSome.toNat, q + cost, p⟩ ε) (few : ∀ x y z, (w.start x y z).QueryBound cost)
    (zero : ∀ σ, seen (w.fresh σ) 0 = w.first.isSome.toNat) (fits : (∀ m ∈ w.first, admits m []) ∧ ∀ σ m m' r, w.pass σ m = .inl m' → admits' m r → admits m' r) :
    Below ((w.on c).world (w.begin c a)) ((w.on c').world (w.begin c' a')) ⟨admits', b, q, p⟩ ε := fun run E => by
  let rest x y z := lift (w.start x y z) fun r => w.tree run.scheduler (run.adversary x r.1) run.batchCount { commitment := x, published := r.1 } (w.fresh r.2)
  let root x y := w.first.elim (rest x y none) fun m => .nextBatch (rest x y none).first ⟨m, []⟩ fun z => rest x y (some z.2.1)
  have out (c : Layer I) a : (a.bind fun s => (root s.1 s.2.1).out (c.world a) (run.batchCount + w.first.isSome.toNat) s.2.2) = ((w.on c).world (w.begin c a)).experiment run.scheduler run.adversary run.batchCount := by
    refine (congrArg _ (funext fun s => ?_)).trans (Ride.assoc ..).symm
    have k z σ : (rest s.1 s.2.1 z).out (c.world a) run.batchCount σ = _ := (lift_out ..).trans (congrArg _ (funext fun r => w.tree_out c _ a (w.begin c a) _ _ _ _ _ _ le_rfl))
    simp only [root]; generalize w.begin c a = d at k ⊢
    cases w.first
    exacts [Eq.symm ((Ride.assoc ..).trans (k ..).symm), Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun _ => (Ride.assoc ..).trans (k ..).symm)))]
  rw [← out, ← out]
  refine tree_near near root (Nat.add_le_add_right run.few _) (fun x y => ?_) E
  have k z : (rest x y z).Batches (fun b => admits b.mode (b.members.map (·.1))) ∧ (rest x y z).erase.Bounded (q + cost) p w.first.isSome.toNat :=
    have u r v σ := zero σ ▸ tree_ok more low (ok := fun b : Batch I.Mode => admits b.mode (b.members.map Prod.fst)) (fun v b m σ _ e => fits.2 _ _ _ _ e (run.fits v b m)) _ run.batchCount v _ _ _ _ (run.bounded x r)
    ⟨lift_batches (fun _ => (u ..).1) _, lift_bounded (fun _ => (u ..).2) _ _ (few ..)⟩
  have := fits.1
  simp only [root]; revert k this; cases w.first
  exacts [fun k _ => k _, fun k u => ⟨⟨u _ rfl, fun _ => (k _).1⟩, fun _ => (k _).2⟩]
end Wrap
end
end FlashProve.Compiler.Star.At
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star.At
variable [Star.At.Given]
open VerifiableInference Prob Posting Extending Function
open Ride hiding run_map
open RandomizedOracleAlgorithm (each)
open HashCore (bitsOfBytes bitsOfBytes_injective)
open Counted
local notation "Seal" => HasUse [6, 23, 24, 26]
variable {Report : Type}
namespace Node
open _root_.FlashProve.Compiler.Star.Node
variable (A : Node Report)
variable {A}
variable {bounds sizes opens asks} (good : A.Good bounds sizes opens asks)
include good
theorem near {x} (valid : A.honest.Valid x) {abort} (rare : mean A.first.randomString good.hides.abort ≤ abort) (b q p) : (A.service x).world.NearAt (A.program.world (A.tells x)) ⟨A.takes, b, q, p⟩
    (hidingErrorWithLinks { bounds with abort } sizes 1 A.budget b (q + size) + (4 * sizes.slots * b * (q + size) : ℕ) * (1 / 2 ^ 256)) := fun run => distance_le fun E => by
  obtain ⟨one, G, has, -⟩ := good.plain A.honest.first
  have zk := filled (sim := fun T => (A.honest.linkingSimulator A.later T).within A.budget) _ (fun _ => Twin2.linkedIdeal_fill A.honest A.later A.budget _ _ _ _ _) (fun string drawn =>
    Twin2.atTableL A.honest A.later (limits := ⟨A.admits, b, q, p⟩) good.hides good.form good.hidesLinks good.formLinks good.room (.inr (Option.isSome_of_eq_some has)) valid drawn Given.list) run
  rw [one.2.2.2] at zk
  replace zk := zk.trans (show _ ≤ hidingErrorWithLinks { bounds with abort } sizes 1 A.budget b (q + size) by
    have mul (c : ℝ≥0∞) f : mean A.first.randomString (fun s => c * f s) = c * mean A.first.randomString f := by simp only [mean, expect, mul_left_comm _ c, ENNReal.tsum_mul_left]
    simp only [hidingErrorWithLinks, add_assoc]; rw [mul, mean, expect_add, expect_const, ← mean, mul]; gcongr)
  refine (tsub_le_iff_left.1 ((le_max_left _ _).trans ((le_iSup _ E).trans zk))).trans ?_
  rw [Star.At.Program.lazy, add_comm (hidingErrorWithLinks ..), ← add_assoc]
  refine add_le_add_left ?_ _
  rw [show leakWithLinks _ = _ from leak_eq A x]
  generalize e : ((q + size : ℕ) * (((2 * sizes.slots : ℕ) : ℝ≥0∞) * (1 / 2 ^ 256)) : ℝ≥0∞) = δ
  have pay {Z : List BitString} {k n n' m : ℕ} (few : Z.length + k ≤ q + size) (le : n' + m ≤ n) : n' * δ + Z.length * ((m * (2 * sizes.slots) : ℕ) * (1 / 2 ^ 256)) ≤ n * δ := by
    refine le_trans ?_ (mul_le_mul_left (Nat.cast_le.2 le) _)
    rw [Nat.cast_add, add_mul, Nat.cast_mul m, mul_assoc, mul_left_comm, ← e]
    gcongr; omega
  have swap {α β : Type} {a a' : PMF α} {b b' : PMF β} {R c} (u : a = a') (v : b = b') (k : Lift a' b' R c) : Lift a b R c := u ▸ v ▸ k
  refine Along.experiment (W := ((A.honest.linkingSimulator A.later table).within A.budget).world (fun b => PMF.pure (A.tells x b)) run.batchCount) (W' := (A.program.simulatorFrom table).world (fun b => PMF.pure (A.tells x b)) run.batchCount) (R := fun k n c σ σ' => σ = ((σ'.1.1.2.1, onTop σ'.1.1.1 σ'.1.2, σ'.1.1.2.2), σ'.2) ∧ (∀ y, σ'.1.1.1 y ≠ none → Seal y) ∧
    ∃ Z : List BitString, Z.length + n ≤ q + size ∧ (∀ y, Seal y → σ'.1.2 y ≠ none → y ∈ Z) ∧ ((shut σ'.1.1.2 + 2 * k : ℕ) : ℝ≥0∞) * δ ≤ c) run ⟨fun _ => rfl, ?_, ?_, ?_⟩ ?_ E
  · rintro k n c _ ⟨⟨⟨L, σ⟩, T⟩, l⟩ y ⟨rfl, only, Z, few, known, le⟩
    refine swap (a' := (PMF.uniformOfFintype Digest).map fun w => ((onTop L T y).getD w, (σ.1, (onTop L T).program (y, w), σ.2), l)) ((PMF.map_comp ..).trans ((PMF.map_comp ..).trans (PMF.map_comp ..)))
      (b' := ((ask (L y) y (L, σ)).answeredBy VerifiableInference.Table.answer T).map fun z => (z.1.1, (z.1.2, z.2), l)) (by exact PMF.map_comp ..) ?_
    cases u : L y with
    | some d =>
      refine swap rfl ((PMF.pure_map ..).trans (PMF.map_const (PMF.uniformOfFintype Digest) _).symm) ?_
      have v : onTop L T y = some d := by simp [onTop, u]
      refine .maps fun w _ => ⟨congrArg (Option.getD · _) v, congrArg (fun T => ((_, T, _), _)) (funext fun z => ?_), only, Z, by omega, known, le⟩
      show (onTop L T z).or _ = onTop L T z
      split; exacts [by simp_all, Option.or_none]
    | none =>
      refine swap rfl ((PMF.map_bind ..).trans (PMF.bind_map ..)) (.both fun w _ => swap rfl (PMF.pure_map ..) ?_)
      refine .pure ⟨congrArg (Option.getD · _) (show onTop L T y = T y by simp [onTop, u]), congrArg (fun T => ((_, T, _), _)) (over_program u w), only, y :: Z, by simp; omega, fun z s v => ?_, le⟩
      by_cases c : z = y; · exact c ▸ .head _
      exact .tail _ (known z s fun n => v ((congrArg (Option.or · _) n).trans (if_neg c)))
  · rintro k n c _ ⟨⟨⟨L, σ⟩, T⟩, l⟩ y - ⟨rfl, only, Z, few, known, le⟩
    refine swap ((world_batch ..).trans ((congrArg (PMF.map _) (turn_eq A σ _ _ _ _)).trans (PMF.map_comp ..))) ((world_batch ..).trans ((congrArg (PMF.map _) (turn_laid L σ T _ _ _)).trans (PMF.map_comp ..))) ?_
    let f (z : A.face.BatchFile × (ℕ → A.face.Package) × A.Own) : Shown A.face := (y.mode, z.1, y.corrupted.zipIdx.map fun member => (member.1, z.2.1 member.2))
    refine .mono (Lays.lift (turn_lays good σ y.mode y.corrupted (A.tells x y).1).1 only known (c := (shut σ + 1 + 2 * k : ℕ) * δ) (F := fun z T => (f z, (z.2.2.1, T, z.2.2.2), l ++ [(A.tells x y).2])) (G := fun z L T => (f z, ((L, z.2.2), T), l ++ [(A.tells x y).2]))
      fun x L' T' u v w => ⟨rfl, rfl, v, Z, few, w, by gcongr⟩) (le_trans ?_ le)
    exact Nat.one_mul (2 * sizes.slots) ▸ pay few (by dsimp only; omega)
  · rintro k n c _ ⟨⟨⟨L, σ⟩, T⟩, l⟩ t ⟨⟩ ⟨rfl, only, Z, few, known, le⟩
    simp only [ServiceSimulator.world]
    cases l[t]? with
    | none => exact .pure ⟨rfl, rfl, only, Z, few, known, le⟩
    | some told =>
      obtain ⟨m, lays⟩ := (bitCheck_lays good σ t told).1
      obtain ⟨z, mem⟩ := ((A.bitCheck σ t told).run default).support_nonempty
      have := (lays.few _ z mem).1
      refine swap ((congrArg (PMF.map _) (bitCheck_eq A σ ..)).trans (PMF.map_comp ..)) ((congrArg (PMF.map _) (bitCheck_laid L σ T t told)).trans (PMF.map_comp ..)) ?_
      exact .mono (Lays.lift lays only known (c := (shut σ - m + 2 * k : ℕ) * δ) (F := fun x T => (x.1, (x.2.1, T, x.2.2), l)) (G := fun x L T => (x.1, ((L, x.2), T), l))
        fun x L' T' u v w => ⟨rfl, rfl, v, Z, few, w, by gcongr; exact Nat.le_sub_of_add_le u⟩) (le_trans (pay few (by dsimp only; omega)) le)
  refine swap (a' := (A.core.start.answeredBy VerifiableInference.Table.answer table).map fun z => (z.1.1, z.1.2.1, ([], z.2, z.1.2.2, []), [])) ((PMF.map_comp ..).trans (PMF.map_comp ..))
    ((PMF.map_comp ..).trans ((congrArg (PMF.map _) (answeredBy_map' ..)).trans (PMF.map_comp ..))) ?_
  refine .maps fun z m => ⟨rfl, rfl, rfl, fun _ c => absurd rfl c, _, by rw [List.length_map, Nat.add_comm], fun y s c => held.1 ((over_answered (L := fun _ => none) (fun _ c => absurd rfl c) _ _ (asks_map _ (asks_unasked _))).2 z m y s ▸ c), ?_⟩
  have : run.batchCount ≤ b := run.few
  rw [← e, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  exact_mod_cast (show (0 + 2 * run.batchCount) * (q + size) * (2 * sizes.slots) ≤ _ by nlinarith [Nat.mul_le_mul_right ((q + size) * sizes.slots) this])
end Node
end FlashProve.Compiler.Star.At
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star.At
variable [Star.At.Given]
open VerifiableInference Ride Counted
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
open FlashProve.Posting Extending in
/-- One batch without requests, between two programs. -/
theorem under_of_near {I : Interface} {α : Type} {s s' : Service I} {q ε} (f : Commitment → I.BatchFile → α) (near : s.world.NearAt s'.world ⟨fun _ l => l = [], 1, q, 0⟩ ε) :
    let one (s : Service I) (m : I.Mode) := s.start.bind fun a => (s.batch a.2.2 m []).bind fun y => .done (f a.1 y.1); Under q ε (one s) (one s') := by
  intro one W V pre z k p p' le a b E
  let root (c : Commitment) (_ : I.Published) : Posting.Tree I (Option V) := lift pre fun w => .nextBatch none ⟨z w, []⟩ fun y => lift (k w (f c y.2.1)) fun v => .stop (some v)
  have := near ⟨scheduler root, fun c p => (root c p).erase, 1, fun v x m => Tree.replay_batch (P := fun x => x.members.map (·.1) = []) _ (by
      refine lift_batches (fun _ => ?_) _
      refine ⟨rfl, fun _ => lift_batches (fun _ => ?_) _⟩
      trivial) _ _ _ _ x m,
    fun c _ => by
      refine (lift_bounded (q := 0 + p') (fun w => ?_) _ _ a).mono (by show _ ≤ q; omega) le_rfl
      exact fun y => lift_bounded (fun _ => by exact trivial) _ _ (b ..), le_rfl⟩
  have e (s : Service I) : Star.At.Chance (pre.bind fun w => (one s (z w)).bind (k w)) E = Star.At.Chance (s.world.experiment (scheduler root) (fun c p => (root c p).erase) 1) (back root ⁻¹' (some '' E)) :=
    MeasureTheory.lintegral_congr fun h => by
      have u := congrArg (RandomizedOracleAlgorithm.run h) (experiment_back s.world root 1)
      rw [Extending.run_map] at u
      rw [eventProbability, eventProbability, ← PMF.toOuterMeasure_map_apply, u, ← Set.preimage_image_eq E (Option.some_injective _), ← PMF.toOuterMeasure_map_apply, Set.preimage_image_eq E (Option.some_injective _)]
      congr 2
      simp only [root, lift_real, Tree.out]
      simp only [one, Service.world, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
      exact PMF.bind_comm ..
  rw [e, e, add_comm]
  exact tsub_le_iff_right.1 (max_le_iff.1 (iSup_le_iff.1 this _)).1
theorem Under.through {Z α β : Type} {q c ε} {a b : Z → RA α} {a' b' : Z → RA β} (k : Under (q + c) ε a b) (f : α → RA β) (few : ∀ x, (f x).QueryBound c)
    (u : ∀ z h, (a' z).run h = ((a z).bind f).run h) (v : ∀ z h, (b' z).run h = ((b z).bind f).run h) : Under q ε a' b' := fun pre z g p p' le x y E => by
  have e {a : Z → RA α} {a' : Z → RA β} (u : ∀ z h, (a' z).run h = ((a z).bind f).run h) : Star.At.Chance (pre.bind fun w => (a' (z w)).bind (g w)) E = Star.At.Chance (pre.bind fun w => (a (z w)).bind fun x => (f x).bind (g w)) E :=
    MeasureTheory.lintegral_congr fun h => by simp only [Ride.run_bind, u, PMF.bind_bind]
  rw [e u, e v]
  exact k pre z _ p (c + p') (by omega) x (fun _ _ => ManyProofsKit.qb_bind (few _) (y _)) E
namespace Solo
open _root_.FlashProve.Compiler.Star.Solo
variable {K : Stock} (F : Solo K)
variable {F} {room abort once places guess sizes} (good : K.Good room abort once) (fine : F.Fine places guess sizes)
include good fine
theorem under (few : places.card ≤ room) (le : once.moves ≤ sizes.moves ∧ once.states ≤ sizes.states ∧ once.oracles ≤ sizes.oracles ∧ 1 ≤ sizes.slots ∧ once.start ≤ sizes.start ∧ 1 ≤ sizes.batch) (x x' q) :
    Under q (2 * hidingError ⟨room, 1, 0, abort, guess⟩ sizes 1 1 (q + size)) (F.one x) (F.one x') := by
  have copies := good.plain.2.2.2
  have none {s} (c : Coins 0 s) : s = [] := List.length_eq_zero_iff.1 c.1
  have empty {b} (run : F.bare.Runs b fun _ l => l = []) : b.batch.members = [] := run.1.elim (fun h => List.map_eq_nil_iff.1 h.2) And.right
  have seen (b : Before F.types F.X) (τ) := fine.hides b.batch.mode b.secrets ((((fixed K (F.root b.secrets) b.randomness).held b.string (b.coins 0)).offline (b.coins 0).tosses).data 1) τ _
    (((((fixed K (F.root b.secrets) b.randomness).held b.string (b.coins 0)).offline (b.coins 0).tosses).at fun _ => places).table 1) fun p m lt => (if_pos m).trans (if_pos ⟨copies.ge, lt⟩)
  let hides : F.bare.Hides (fun _ _ => PMF.pure (([], []), [])) (fun _ l => l = []) ⟨room, 1, 0, abort, guess⟩ :=
    { offline _ c := (good.offline (c 0)).map fun o => [{ o with table n := if n = 1 then o.table 1 else fun _ => [] }]
      places _ _ _ _ := places
      online m _ _ _ data tables := (fine.online m (data.getD 0 default) (tables.getD 0 default)).map (zeros, [0, 0], ·, ())
      abort _ := abort
      commitments x s c at' starts small := by
        obtain rfl := none starts.2
        have zero : at' 0 0 = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (small 0 0))
        let g (o : Offline K.Name) : List (Offline K.Name) := [{ o with table n := if n = 1 then o.table 1 else fun _ => [] }]
        have := dominated_on (kept' := F.bare.KeptOffline F.first x [] c) (v' := fun d => [(((K.committer (F.root x) d).held [] (c 0)).offline (c 0).tosses).at (at' 0)]) g
          (good.hides (F.root x) (c 0) (at' 0 1) ((small 0 1).trans_eq (Nat.mul_one _))) fun d _ k => ⟨k (_, 0) (.head _), congrArg (fun t => [Offline.mk _ _ _ _ t]) (funext₂ fun n p => by
            rcases n with _ | _ | n
            · simp [zero]
            · rfl
            · simp [Held.offline, Committed.Prover.held, copies])⟩
        refine cast (congrArg _ ?_) this
        rw [PMF.map_comp, PMF.map_comp]
        exact congrArg (PMF.map · _) (funext fun o => congrArg (fun t => [Offline.mk _ _ _ _ t]) (funext₂ fun n p => by by_cases e : n = 1 <;> simp [e, Offline.at, Rider.only]))
      batch := fun ⟨x, s, ⟨m, members⟩, coins, r⟩ τ run => by
        obtain rfl : members = [] := empty run
        have one : (PMF.uniformOfFintype (Fin (K.part.copies - 1 + 1))).map (·.val + 1) = PMF.pure 1 :=
          (congrArg (PMF.map · _) (funext fun j => by have := j.2; show _ = 1; omega)).trans (PMF.map_const _ 1)
        have := dominated_on (kept' := fun t => (F.bare.play ⟨x, s, ⟨m, []⟩, coins, r⟩ t τ).result.2) (v' := (F.bare.view ⟨x, s, ⟨m, []⟩, coins, r⟩ · τ))
          (fun m => ((1, (zeros, [0, 0], m, ()), ([], []), []) : ℕ × Shared (protocol K) × BatchLeak Unit)) ((seen ⟨x, s, ⟨m, []⟩, coins, r⟩ τ).1 ▸ dominated_self _ _) fun _ _ _ => ⟨trivial, rfl⟩
        refine cast (congrArg _ ?_) this
        erw [one]
        simp only [bind, pure, PMF.pure_bind, PMF.bind_map, Function.comp_def]
        rfl
      few _ _ _ _ := few
      masks := fun ⟨x, s, ⟨m, members⟩, coins, r⟩ τ run => by
        obtain rfl : members = [] := empty run
        exact fun _ _ _ _ => ⟨nofun, nofun⟩
      rare := (mean_const' ..).le
      abortOffline x s c starts := by obtain rfl := none starts.2; exact le_of_eq_of_le (tsum_congr fun _ => congrArg _ (add_zero _)) (good.drops _ (c 0))
      abortOnline b _ := (le_of_eq (ENNReal.tsum_eq_zero.2 fun t => mul_eq_zero_of_right _ ((fine.form _ _ t).choose_spec.2 _).2.2.1)).trans zero_le
      leavesOffline x s c starts := by
        obtain rfl := none starts.2
        exact KL.unguessable_none fun d ⟨i, p⟩ => by cases i; exacts [good.salted _ d (c 0) p, rfl]
      leavesOnline := fun ⟨x, s, ⟨m, members⟩, coins, r⟩ τ run => by
        obtain rfl : members = [] := empty run
        exact Iop.Proof.unguessable_of (fun m => ((1, (zeros, [0, 0], m, ()), ([], []), []) : ℕ × Shared (protocol K) × BatchLeak Unit)) (seen ⟨x, s, ⟨m, []⟩, coins, r⟩ τ).2 (fun _ _ => trivial) (fun _ => rfl) (fun _ => rfl) fun _ _ _ => id }
  have back {α β : Type} {R : α → β → Prop} {x y} (h : SameQueries R x y) : ∀ {n}, Few x n Any → Few y n Any := by
    induction h with
    | done => exact fun _ => trivial
    | query _ ih => exact fun k => ⟨k.1, fun d => ih d (k.2 d)⟩
  have form : F.honest.Form (fun _ l => l = []) sizes := form_ofUnsalted
    { draws := ⟨good.draw, fun _ => fine.tape⟩
      oneRelease _ _ _ := rfl
      slots _ := ⟨Nat.one_pos, le.2.2.2.1⟩
      offline x s c starts d _ := by
        obtain rfl := none starts.2
        obtain ⟨a, b, e, f, -⟩ := good.small (F.root x) d (c 0)
        refine ⟨FewAlg.queryBound (Q := Any) (step (m := DA) (a := once.start) (P := Any) (show Few (K.part.release [] (K.committer (F.root x) d) >>= fun a => pure (a, ({} : Release K.Name))) once.start Any from step (back (.release _ default []) (good.asks _ d _).1) (fun _ _ => done trivial) le_rfl) (fun _ _ => done trivial) le.2.2.2.2.1),
          List.forall_mem_singleton.2 ⟨⟨a.1, a.2.1, fun τ => ⟨(a.2.2 τ).1.trans le.1, (a.2.2 τ).2.1.trans le.2.1, (a.2.2 τ).2.2.trans le.2.2.1⟩⟩, b, e, Nat.one_pos.trans_eq copies.symm, rfl, fun n u v => ?_⟩⟩
        obtain rfl : n = 1 := le_antisymm (v.trans copies.le) u
        exact f
      online b _ t _ := by
        obtain ⟨_, -, k⟩ := fine.form b.batch.mode b.secrets t
        refine ⟨⟨rfl, (k _).2.1, fun τ => (k _).2.2.2.2 τ _⟩, fun _ _ => FewAlg.queryBound (Q := Any) (step (m := DA) (a := sizes.batch) (P := Any) (step (few_chain ..) (fun _ _ => step ((k _).2.2.2.1 ..) (fun _ _ => done trivial) le_rfl) le.2.2.2.2.2) (fun _ _ => ?_) le_rfl)⟩
        rw [if_neg fun c => Bool.false_ne_true c.1]; exact done trivial }
    ⟨⟨good.table.1, good.table.2.1⟩, fun x _ c d => List.forall_mem_singleton.2 ⟨good.table.2.2.1, fun _ => good.table.2.2.2, copies.trans_lt good.table.1, (good.small (F.root x) d (c 0)).2.2.2.2⟩,
      fun m x _ t _ => ⟨Nat.le_of_succ_le good.table.1, (fine.form m x t).imp fun _ k => ⟨k.1, fun _ a _ => (k.2 a).1⟩⟩⟩
  obtain ⟨salted, even⟩ := even_unsalted K.trees K.leaves hides
  have zk x run := (filled (sim := (F.honest.simulator ·)) _ (fun _ => Twin2.ideal_fill F.honest _ _ _ _ _) (fun string drawn => Twin2.atDrawn F.honest ⟨fun _ l => l = [], 1, q, 0⟩ salted form (.inl rfl) x trivial string drawn.coins drawn Given.list) run).trans_eq
    (show _ = hidingError ⟨room, 1, 0, abort, guess⟩ sizes K.part.copies 1 (q + size) by rw [even]; exact Prob.expect_const _ (hidingError ⟨room, 1, 0, abort, guess⟩ sizes K.part.copies 1 (q + size)))
  intro W V
  refine under_of_near (q := q) (ε := 2 * hidingError ⟨room, 1, 0, abort, guess⟩ sizes 1 1 (q + size)) (s := F.honest.service x) (s' := F.honest.service x') (fun c y => ((c, y.1.weights, y.1.names), y.1.batch.drop 66)) fun run => (Extending.triangle _ _ _).trans
    ((add_le_add (zk x run) (le_of_eq_of_le (iSup_congr fun _ => max_comm ..) (zk x' run))).trans_eq ?_)
  rw [two_mul]; erw [copies]
end Solo
end FlashProve.Compiler.Star.At
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star.At
variable [Star.At.Given]
open VerifiableInference Ride Posting Extending
variable {I : Interface} {M P Report : Type} {w : Wrap I M P} {left : w.State → ℕ}
namespace Node
open _root_.FlashProve.Compiler.Star.Node
variable (A : Node Report)
variable {A} (none' : A.budget.links = 0)
include none'
theorem capped {x q p ε} (near : (A.service x).world.NearAt (A.program.world (A.tells x)) ⟨A.takes, A.budget.batches, q, p⟩ ε) (b) : (A.service x).world.NearAt (A.program.world (A.tells x)) ⟨A.takes, b, q, p⟩ ε := by
  have at' {t j i} (e : batchAt t j = some i) : i < t.count .batch ∧ j < t.length := by
    obtain ⟨m, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨lt, m⟩ := List.getElem?_eq_some_iff.1 m
    refine ⟨?_, lt⟩; conv_rhs => rw [← List.take_append_drop j t, List.drop_eq_getElem_cons lt, m]
    simp
  have full {n i} (lt : i < n) : batchAt (List.replicate n .batch) i = some i := by simp [batchAt, lt, lt.le]
  have inner n m := allows none' (t := List.replicate n .batch) (by simp) m
  simp only [List.count_replicate_self] at inner
  let c := plainly (A.service x); let c' := A.program.layer (A.tells x)
  have one : Below (c.world (A.service x).start) ((A.cap.on c).world (A.cap.begin c (A.service x).start)) ⟨A.takes, b, q, p⟩ 0 := .of_along fun h => by
    refine ⟨fun _ _ _ σ σ' => σ' = (σ.1, List.replicate (σ.1.count .batch) .batch, σ.2) ∧ .link ∉ σ.1, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun _ _ => ?_⟩
    · rintro _ _ _ σ _ y ⟨rfl, k⟩; exact .pure ⟨rfl, rfl, k⟩
    · rintro _ _ _ ⟨t, σ⟩ _ ⟨m, members⟩ - ⟨rfl, k⟩
      simp only [c, World.at, Layer.world, Wrap.on, cap, plainly, Service.world, Star.Node.service, LinkingService.within, allows none' k]
      split <;> rename_i u; swap
      · exact .pure ⟨Prod.ext rfl (Prod.ext rfl (by rw [corrupted_eq ⟨m, members⟩ fun _ => (), List.map_map, List.map_map]; rfl)), by simp, by simpa using k⟩
      obtain _ | m := m; · cases u.1
      simp only [Sum.elim_inl, inner, u, and_self, if_true, bind, pure, Ride.run_map, PMF.map_comp]
      exact .maps fun y _ => ⟨rfl, by simp [List.replicate_succ'], by simpa using k⟩
    · rintro _ _ _ σ _ j y ⟨rfl, k⟩
      simp only [c, World.at, Layer.world, Wrap.on, cap, plainly, part_eq, look]
      cases e : batchAt σ.1 j; · exact .pure ⟨rfl, rfl, k⟩
      exact .pure ⟨by simp [full (at' e).1], rfl, k⟩
    refine .of (PMF.map_id _).symm (Ride.run_map ..) (.maps fun y m => ?_)
    obtain ⟨_, -, rfl⟩ := mem_map_run m; exact ⟨rfl, rfl, rfl, nofun⟩
  have two : Below ((A.cap.on c').world (A.cap.begin c' (A.program.begin _))) (A.program.world (A.tells x)) ⟨A.takes, b, q, p⟩ 0 := .of_along fun h => by
    refine ⟨fun _ _ _ σ' σ => ∃ l, σ' = (σ.1.2.1, (σ.1.1, List.replicate (σ.1.2.1.count .batch) .batch, σ.1.2.2), l) ∧ .link ∉ σ.1.2.1 ∧ σ.2.length = σ.1.2.1.length ∧ l.length = σ.1.2.1.count .batch ∧ ∀ j i, batchAt σ.1.2.1 j = some i → l[i]? = σ.2[j]?,
      ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun _ _ => ?_⟩
    · rintro _ _ _ _ σ y ⟨l, rfl, k⟩
      simp only [World.at, Layer.world, run_ask]; exact .pure ⟨rfl, l, rfl, k⟩
    · rintro _ _ _ _ ⟨⟨L, t, σ⟩, told⟩ ⟨m, members⟩ - ⟨l, rfl, k, u, v, z⟩
      have old s j i (e : batchAt (t ++ [s]) j = some i) : batchAt t j = some i ∨ j = t.length ∧ i = t.count .batch ∧ s = Served.batch := by
        by_cases lt : j < t.length; · exact .inl (by simpa [batchAt, List.getElem?_append_left lt, List.take_append_of_le_length lt.le] using e)
        obtain rfl : j = t.length := by have := (at' e).2; simp at this; omega
        exact .inr (by simpa [batchAt, and_comm, eq_comm] using e)
      simp only [c', World.at, Layer.world, Wrap.on, cap, Program.layer, Star.Node.program, Star.Node.turn, allows none' k] at u v z ⊢
      split <;> rename_i y; swap
      · exact .pure ⟨Prod.ext rfl (Prod.ext rfl ((congrArg (List.map _) (List.zipIdx_map_fst 0 _).symm).trans List.map_map)), l, by simp [programAll], by simpa using k, by simp [u], by simp [v], fun j i e => (old _ j i e).elim (fun e => (z j i e).trans (List.getElem?_append_left (u ▸ (at' e).2)).symm) fun c => nomatch c.2.2⟩
      obtain _ | m := m; · cases y.1
      simp only [Sum.elim_inl, inner, y, and_self, if_true, tells, Prod.map, Ride.run_map, PMF.map_comp]
      refine .maps fun y _ => ⟨rfl, _, by simp [List.replicate_succ']; rfl, by simpa using k, by simp [u], by simp [v], fun j i e => ?_⟩
      obtain e | ⟨rfl, rfl, -⟩ := old _ j i e
      exacts [(List.getElem?_append_left (v ▸ (at' e).1)).trans ((z j i e).trans (List.getElem?_append_left (u ▸ (at' e).2)).symm), by simp [← u, ← v]]
    · rintro _ _ _ _ ⟨⟨L, t, σ⟩, told⟩ j y ⟨l, rfl, k⟩
      simp only [c', World.at, Layer.world, Wrap.on, cap, Program.layer, Star.Node.program, Star.Node.bitCheck]
      cases e : batchAt t j; · cases told[j]? <;> exact .pure ⟨rfl, l, rfl, k⟩
      rename_i i
      simp only [Option.elim_some, k.2.2.2 _ _ e, full (at' e).1]
      obtain _ | _ | r := told[j]?
      iterate 2 exact .pure ⟨rfl, l, rfl, k⟩
      simp only [Option.elim_some]
      rcases σ.2[i]? with _ | ⟨draft, _ | files⟩
      on_goal 2 => simp only [Ride.run_map, PMF.map_comp]; exact .maps fun _ _ => ⟨rfl, l, rfl, k⟩
      all_goals exact Lift.pure ⟨rfl, l, rfl, k⟩
    refine .of (Ride.run_map ..) (PMF.map_id _).symm (.maps fun y m => ?_)
    obtain ⟨_, u, rfl⟩ := mem_map_run m; obtain ⟨_, -, rfl⟩ := mem_map_run u; exact ⟨rfl, rfl, [], rfl, nofun, rfl, rfl, nofun⟩
  refine Star.At.Below.near fun run E => (one run E).trans ((add_zero _).trans_le (le_trans ?_ (add_le_add ((two run E).trans_eq (add_zero _)) le_rfl)))
  let root x y := A.cap.tree run.scheduler (run.adversary x y) run.batchCount { commitment := x, published := y } []
  have out (c : Layer A.face) a : (a.bind fun s => (root s.1 s.2.1).out (c.world a) A.budget.batches s.2.2) = ((A.cap.on c).world (A.cap.begin c a)).experiment run.scheduler run.adversary run.batchCount :=
    (congrArg _ (funext fun s => Wrap.tree_left (w := A.cap) (left := fun t : List Served => A.budget.batches - t.count .batch) (fun t m => by simp only [cap]; split <;> simp; omega) c _ a (A.cap.begin c a) _ _ _ _ _ _ (Nat.sub_le ..))).trans (Eq.symm (Ride.assoc ..))
  rw [← out, ← out]
  exact tree_near (W := c.world _) near root le_rfl (fun x y => Wrap.tree_ok (w := A.cap) (seen := fun (t : List Served) _ => t.count .batch) (fun t m _ => by simp only [cap]; split <;> simp) (fun _ _ _ _ _ e => (at' e).1)
    (fun v b m σ _ e => by simp only [cap] at e; split at e <;> cases e; exact run.fits v b m) _ _ _ _ _ _ _ (run.bounded x y)) E
end Node
end FlashProve.Compiler.Star.At
end
