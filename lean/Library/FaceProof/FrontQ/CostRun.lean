-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/FrontQ/CostRun.lean: what any run of the rounds costs in a good log, a refused one too, once some moment is bad: at most its errors.
(FaceProof/RoundRun has the accepted runs, whatever the moments.) With it many checks cost as many times the errors of one, beside the single
terms of the prover's queries.
-/
import FaceProof.RestQuiet

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {α β : Type} {h : Hash} {H : Log}

/-! ## 1. What a run asks, accepted or refused -/

def Check.asked (h : Hash) (c : Check α) : List Bytes := asks h (OptionT.run c)
def Reading.asked (h : Hash) (r : _root_.FlashProve.Compiler.Reading α) (file : Bytes) : List Bytes := Check.asked h (StateT.run r file)

theorem Check.asked_bind (x : Check α) (f : α → Check β) :
    Check.asked h (x >>= f) = Check.asked h x ++ (Check.at h x).elim [] fun a => Check.asked h (f a) := by
  refine (asks_bind h (OptionT.run x) _).trans (congrArg (asks h (OptionT.run x) ++ ·) ?_)
  unfold Check.at
  cases DeterministicOracleAlgorithm.evaluate h (OptionT.run x) <;> rfl

theorem Reading.asked_bind (x : _root_.FlashProve.Compiler.Reading α) (f : α → _root_.FlashProve.Compiler.Reading β) (file : Bytes) :
    Reading.asked h (x >>= f) file = Reading.asked h x file ++ (Reading.at h x file).elim [] fun r => Reading.asked h (f r.1) r.2 :=
  Check.asked_bind (StateT.run x file) fun r => StateT.run (f r.1) r.2

/-- The cost of a run is at most B, if the log holds what it asks. -/
def Check.Costs (h : Hash) (H : Log) (W : Bytes → ℝ≥0∞) (c : Check α) (B : ℝ≥0∞) : Prop :=
  Logged h H (Check.asked h c) → ((Check.asked h c).map W).sum ≤ B
def Reading.Costs (h : Hash) (H : Log) (W : Bytes → ℝ≥0∞) (r : _root_.FlashProve.Compiler.Reading α) (file : Bytes) (B : ℝ≥0∞) : Prop :=
  Logged h H (Reading.asked h r file) → ((Reading.asked h r file).map W).sum ≤ B

variable {W : Bytes → ℝ≥0∞} {B B' : ℝ≥0∞} {file : Bytes}

theorem Reading.costs_bind {x : _root_.FlashProve.Compiler.Reading α} {f : α → _root_.FlashProve.Compiler.Reading β}
    (hx : Logged h H (Reading.asked h x file) → ((Reading.asked h x file).map W).sum ≤ B)
    (hf : ∀ a mid, Logged h H (Reading.asked h x file) → Reading.Does h x file a mid (Reading.asked h x file) → Reading.Costs h H W (f a) mid B') :
    Reading.Costs h H W (x >>= f) file (B + B') := by
  intro lg
  rw [Reading.asked_bind] at lg ⊢
  rw [logged_append] at lg
  rw [List.map_append, List.sum_append]
  refine add_le_add (hx lg.1) ?_
  cases e : Reading.at h x file with
  | none => simp
  | some r =>
    rw [e] at lg
    exact hf r.1 r.2 lg.1 ⟨e, rfl⟩ lg.2

theorem Check.costs_bind {x : Check α} {f : α → Check β} (hx : Check.Costs h H W x B)
    (hf : ∀ a, Logged h H (Check.asked h x) → Check.Does h x a (Check.asked h x) → Check.Costs h H W (f a) B') :
    Check.Costs h H W (x >>= f) (B + B') := by
  intro lg
  rw [Check.asked_bind] at lg ⊢
  rw [logged_append] at lg
  rw [List.map_append, List.sum_append]
  refine add_le_add (hx lg.1) ?_
  cases e : Check.at h x with
  | none => simp
  | some a =>
    rw [e] at lg
    exact hf a lg.1 ⟨e, rfl⟩ lg.2

theorem Reading.costs_read {n : ℕ} {f : Bytes → _root_.FlashProve.Compiler.Reading β}
    (hf : ∀ m mid, m.length = n → file = m ++ mid → Reading.Costs h H W (f m) mid B) : Reading.Costs h H W (read n >>= f) file B := by
  have z : Reading.asked h (read n) file = [] := by
    show asks h (OptionT.run (if n ≤ file.length then pure (file.take n, file.drop n) else failure : Check _)) = []
    split <;> rfl
  have := Reading.costs_bind (W := W) (B := 0) (B' := B) (x := read n) (f := f) (file := file) (h := h) (H := H) (fun _ => by rw [z]; simp)
    fun m mid _ d => by
      obtain ⟨l, e, -⟩ := Reading.does_read.1 d
      exact hf m mid l e
  rwa [zero_add] at this

theorem Reading.costs_lift {x : DeterministicOracleAlgorithm α} {f : α → _root_.FlashProve.Compiler.Reading β}
    (hx : Logged h H (asks h x) → ((asks h x).map W).sum ≤ B)
    (hf : Logged h H (asks h x) → Reading.Costs h H W (f (x.evaluate h)) file B') : Reading.Costs h H W (liftM x >>= f) file (B + B') := by
  have d : Reading.Does h (liftM x : _root_.FlashProve.Compiler.Reading α) file (x.evaluate h) file (asks h x) := Reading.does_liftM.2 ⟨rfl, rfl, rfl⟩
  have e : Reading.asked h (liftM x : _root_.FlashProve.Compiler.Reading α) file = asks h x := d.2
  refine Reading.costs_bind (by rwa [e]) fun a mid lg d' => ?_
  obtain ⟨rfl, rfl, -⟩ := Reading.does_liftM.1 d'
  exact hf (e ▸ lg)

theorem Reading.costs_guard {p : Prop} [Decidable p] {f : Unit → _root_.FlashProve.Compiler.Reading β} (hf : p → Reading.Costs h H W (f ()) file B) :
    Reading.Costs h H W (guard p >>= f) file B := by
  have z : Reading.asked h (guard p) file = [] := by
    unfold guard; split <;> rfl
  have := Reading.costs_bind (W := W) (B := 0) (B' := B) (x := guard p) (f := f) (file := file) (h := h) (H := H) (fun _ => by rw [z]; simp)
    fun m mid _ d => by
      obtain ⟨y, rfl, -⟩ := Reading.does_guard.1 d
      exact hf y
  rwa [zero_add] at this

theorem Reading.costs_pure {a : α} : Reading.Costs h H W (pure a) file B := fun _ => by
  show (([] : List Bytes).map W).sum ≤ B
  simp

theorem Reading.costs_failure : Reading.Costs h H W (failure : _root_.FlashProve.Compiler.Reading α) file B := fun _ => by
  show (([] : List Bytes).map W).sum ≤ B
  simp

theorem Check.costs_whole {r : _root_.FlashProve.Compiler.Reading α} (hr : Reading.Costs h H W r file B) : Check.Costs h H W (Reading.whole file r) B := by
  unfold Reading.whole
  have := Check.costs_bind (W := W) (B := B) (B' := 0) (x := StateT.run r file)
    (f := fun v => do guard (v.2 = []); pure v.1) (h := h) (H := H) hr fun v _ _ => fun _ => by
      have : Check.asked h (do guard (v.2 = []); pure v.1 : Check α) = [] := by
        unfold guard; split <;> rfl
      rw [this]; simp
  rwa [add_zero] at this

theorem Reading.Costs.mono {r : _root_.FlashProve.Compiler.Reading α} (hr : Reading.Costs h H W r file B) (le : B ≤ B') :
    Reading.Costs h H W r file B' := fun lg => (hr lg).trans le
theorem Check.Costs.mono {r : Check α} (hr : Check.Costs h H W r B) (le : B ≤ B') : Check.Costs h H W r B' := fun lg => (hr lg).trans le

/-! ## 2. Openings cost nothing -/

theorem Reading.costs_hush {r : _root_.FlashProve.Compiler.Reading α} {Q : α → Prop} (hr : HushR r Q) (quiet : ∀ qs, Silent qs → (qs.map W).sum = 0) :
    Reading.Costs h H W r file 0 := fun _ => (quiet _ (hr file h).1).le

theorem Reading.costs_mapM {ι : Type} {f : ι → _root_.FlashProve.Compiler.Reading β} (hf : ∀ i file, Reading.Costs h H W (f i) file 0) :
    ∀ (l : List ι) (file : Bytes), Reading.Costs h H W (l.mapM f) file 0
  | [], file => by rw [List.mapM_nil]; exact Reading.costs_pure
  | i :: l, file => by
    rw [List.mapM_cons]
    refine (Reading.costs_bind (B := 0) (B' := 0) (hf i file) fun a mid _ _ => ?_).mono (by simp)
    exact (Reading.costs_bind (B := 0) (B' := 0) (Reading.costs_mapM hf l mid) fun b mid' _ _ => Reading.costs_pure).mono (by simp)

theorem leafHash_length (rule : LeafRule) (place : ℕ) (salt content : Bytes) : ((rule.hash place salt content).evaluate h).length = 32 := by
  unfold LeafRule.hash
  cases rule <;> simp only [evaluate_bind, evaluate_hash, Dig.length_bytes]

theorem opening_costs {X : Bytes → List Dig} (good : Good X H) (quiet : ∀ qs, Silent qs → (qs.map W).sum = 0) {shape : TreeShape}
    (ok : shape.Regular) (root : Bytes) (places : List ℕ) (file : Bytes) : Reading.Costs h H W (shape.opening root places) file 0 := by
  unfold TreeShape.opening
  refine (Reading.costs_bind (B := 0) (B' := 0) ?_ fun leaves mid _ run => ?_).mono (by simp)
  · refine Reading.costs_mapM (fun place file => ?_) places file
    refine Reading.costs_read fun salt _ _ _ => Reading.costs_read fun content _ l _ => ?_
    exact (Reading.costs_lift (f := fun d => pure (content, place, d)) (B := 0) (B' := 0) (fun lg => (quiet _ (leaf_back (place := place) (salt := salt) good ok l lg).1).le)
      fun _ => Reading.costs_pure).mono (by simp)
  · refine (Reading.costs_bind (B := 0) (B' := 0) (Reading.costs_hush (HushR.leaves' fun d m => ?_) quiet) fun _ _ _ _ => Reading.costs_pure).mono (by simp)
    obtain ⟨b, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨a1, -⟩ := does_mapM (P := fun _ (b : Bytes × ℕ × Bytes) _ => b.2.2.length = 32) (fun a _ b _ q e => by
      simp only [Reading.does_bind, Reading.does_pure, Reading.does_read, Reading.does_liftM, Reading.does_lift] at e
      obtain ⟨salt, _, _, _, ⟨-, -, rfl⟩, ⟨c, _, _, _, ⟨l, -, rfl⟩, ⟨_, _, _, _, ⟨rfl, -, rfl⟩, ⟨rfl, -, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := e
      exact leafHash_length ..) run
    obtain ⟨_, _, _, -, len⟩ := forall₂_right a1 b m'
    exact len

/-! ## 3. The rounds -/

variable {Name : Type} [DecidableEq Name] {Z : Family Name} {claim : α → Prop}

theorem spentAt_le_sum (g : _root_.HashCore.Game.Fn) (s : Dig) (o : List (Name × Oracle)) (r : Rounds Name α) :
    ∀ (e : List ℝ≥0∞) (c : ℕ), spentAt g s o r e c ≤ e.sum := by
  induction r with
  | accept b => intro e c; simp [spentAt]
  | reject => intro e c; simp [spentAt]
  | message n k ih =>
    intro e c
    unfold spentAt
    split
    exacts [ih [] e c, zero_le]
  | oracle nm shape k ih => intro e c; simp [spentAt]
  | coins n k ih =>
    intro e c
    unfold spentAt
    rw [← head_tail_sum e, add_comm]
    exact add_le_add (ih _ _ _) le_rfl
  | draw cells k ih =>
    intro e c
    unfold spentAt
    rw [← head_tail_sum e]
    exact le_add_self
  | query names places marked k ih =>
    intro e c
    unfold spentAt
    split
    · split
      exacts [zero_le, ih _ _ _]
    · exact zero_le
  | work b k ih => intro e c; simp [spentAt]

theorem Reading.asked_does {x : _root_.FlashProve.Compiler.Reading α} {f : α → _root_.FlashProve.Compiler.Reading β} {a : α} {mid : Bytes} {q : List Bytes}
    (d : Reading.Does h x file a mid q) : Reading.asked h (x >>= f) file = q ++ Reading.asked h (f a) mid := by
  rw [Reading.asked_bind, show Reading.at h x file = some (a, mid) from d.1, show Reading.asked h x file = q from d.2]
  rfl

theorem Reading.asked_read {n : ℕ} {f : Bytes → _root_.FlashProve.Compiler.Reading β} :
    Reading.asked h (read n >>= f) file = if n ≤ file.length then Reading.asked h (f (file.take n)) (file.drop n) else [] := by
  split
  · next le =>
    exact (Reading.asked_does (Reading.does_read.2 ⟨by simp [le], (List.take_append_drop n file).symm, rfl⟩)).trans (List.nil_append _)
  · next no =>
    have a : Reading.at h (read n) file = none := by
      rw [Reading.at_read, if_neg no]
    have z : Reading.asked h (read n) file = [] := by
      show asks h (OptionT.run (if n ≤ file.length then pure (file.take n, file.drop n) else failure : Check _)) = []
      rw [if_neg no]; rfl
    rw [Reading.asked_bind, a, z]; rfl

theorem Reading.asked_lift {x : DeterministicOracleAlgorithm α} {f : α → _root_.FlashProve.Compiler.Reading β} :
    Reading.asked h (liftM x >>= f) file = asks h x ++ Reading.asked h (f (x.evaluate h)) file :=
  Reading.asked_does (Reading.does_liftM.2 ⟨rfl, rfl, rfl⟩)

theorem Reading.asked_mapM_lift {ι γ : Type} {g : ι → DeterministicOracleAlgorithm γ} {l : List ι} {f : List γ → _root_.FlashProve.Compiler.Reading β} :
    Reading.asked h ((l.mapM fun i => (liftM (g i) : _root_.FlashProve.Compiler.Reading γ)) >>= f) file =
      asks h (l.mapM g) ++ Reading.asked h (f ((l.mapM g).evaluate h)) file :=
  Reading.asked_does (does_mapM_lift.2 ⟨rfl, rfl, rfl⟩)

theorem Reading.asked_guard {p : Prop} [Decidable p] {f : Unit → _root_.FlashProve.Compiler.Reading β} :
    Reading.asked h (guard p >>= f) file = if p then Reading.asked h (f ()) file else [] := by
  split
  · next y => exact (Reading.asked_does (Reading.does_guard.2 ⟨y, rfl, rfl⟩)).trans (List.nil_append _)
  · next no =>
    have a : Reading.at h (guard p) file = none := by rw [Reading.at_guard, if_neg no]
    have z : Reading.asked h (guard p) file = [] := by
      unfold guard; rw [if_neg no]; rfl
    rw [Reading.asked_bind, a, z]; rfl

end FlashProve.Compiler
