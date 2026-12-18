-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundFair.lean: the bad event at a new state has, in the mean, at most its price; prices are cut off at a budget.
A pair of test and step of a work is charged at the first of the two, and is fair in the mean over the newest answer.
-/
import FaceProof.RoundTurn

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {Name : Type} [DecidableEq Name]

theorem Family.price_le (Z : Family Name) (g : _root_.HashCore.Game.Fn) (τ : Log) : Z.price g τ ≤ Z.bound := by
  unfold Family.price
  cases e : Family.job g Z τ with
  | none => exact bot_le
  | some j =>
    rcases Family.job_cases e with ⟨-, -, -, m, r, h⟩ | ⟨-, -, ⟨m, h, r⟩ | ⟨m, r, h⟩⟩
    · simp only [Option.elim, SpotJob.tail, m, h]
      exact le_trans (add_le_add le_rfl bot_le) (rest_le (g := g) (s := out τ) (o := j.p.oracles) r.2.1 r.2.2)
    · simp only [Option.elim, SpotJob.tail, m, h]
      exact spentAt_le _ _ _ _ r bot_le
    · simp only [Option.elim, SpotJob.tail, m, h]
      refine le_trans (add_le_add ?_ le_rfl) (rest_le r.2.1 r.2.2)
      split
      exacts [bot_le, le_rfl]

variable (Z : Family Name) (B : ℝ≥0∞)

/-- The price of the moment τ when u of the budget is used. -/
def Family.charge (g : _root_.HashCore.Game.Fn) (τ : Log) (u : ℝ≥0∞) : ℝ≥0∞ := (Z.job g τ).elim 0 fun j => if u + j.head ≤ B then
  j.head + spentCut B g (out τ) j.p.oracles (j.tail g (out τ)).1 (j.tail g (out τ)).2.1 (j.tail g (out τ)).2.2 (u + j.head) else 0

def Family.used (g : _root_.HashCore.Game.Fn) : Log → ℝ≥0∞
  | [] => 0
  | e :: L => Z.charge B g (e :: L) (used g L) + used g L

/-- Bad within the budget. -/
def Family.Cut (g : _root_.HashCore.Game.Fn) (τ : Log) (u : ℝ≥0∞) : Prop := ∃ j, Z.job g τ = some j ∧ u + j.head ≤ B ∧ (Z.First g τ j ∨
  lostCut B g (out τ) j.p.claim j.p.oracles (j.tail g (out τ)).1 (j.tail g (out τ)).2.1 (j.tail g (out τ)).2.2 (u + j.head))

variable {Z B} {g g' : _root_.HashCore.Game.Fn} {τ : Log}

theorem Family.used_le : ∀ L, Z.used B g L ≤ B
  | [] => bot_le
  | e :: L => by
    rw [Family.used, Family.charge]
    cases Z.job g (e :: L) with
    | none => simpa using used_le L
    | some j =>
      simp only [Option.elim]
      split
      · next q => rw [add_comm, ← add_assoc]; exact spentCut_budget _ _ _ _ q
      · simpa using used_le L

theorem Family.charge_le (u) : Z.charge B g τ u ≤ Z.price g τ := by
  unfold Family.charge Family.price
  cases Z.job g τ with
  | none => exact le_rfl
  | some j =>
    simp only [Option.elim]
    split
    exacts [add_le_add le_rfl (spentCut_le _ _ _ _), bot_le]

theorem Family.used_le_price : ∀ L, Z.used B g L ≤ sumL (Z.price g) L
  | [] => le_rfl
  | _ :: L => add_le_add (Family.charge_le _) (used_le_price L)

theorem sumL_mono (φ : Log → ℝ≥0∞) {L L' : Log} (s : L <:+ L') : sumL φ L ≤ sumL φ L' :=
  suffix_ext (P := fun K => sumL φ L ≤ sumL φ K) (fun _ _ a => a.trans le_add_self) s le_rfl

/-- g and g' agree on the public string and on the cells of the states in P. -/
def AgreeAt (P : Dig → Prop) (g g' : _root_.HashCore.Game.Fn) : Prop := (∀ y, use y = 11 → g y = g' y) ∧ ∀ s, P s → ∀ c, g (cellIn s c) = g' (cellIn s c)

/-- Off a set of cells of d, tests and steps. -/
theorem agree_off {U : Set Bytes} {d : Dig} (hU : ∀ y ∈ U, y ∈ freshCells d 0 ∨ use y = 44 ∨ use y = 2) (a : ∀ y ∉ U, g y = g' y) :
    AgreeAt (· ≠ d) g g' :=
  ⟨fun y u => a y fun m => by
    rcases hU y m with ⟨c, -, q⟩ | q | q
    · rw [q, use_cellIn] at u; cases c <;> simp at u
    · omega
    · omega, fun s n c => a _ fun m => by
    rcases hU _ m with ⟨c', -, q⟩ | q | q
    · exact n (by rw [← name_cellIn s c, q, name_cellIn])
    · rw [use_cellIn] at q; cases c <;> simp at q
    · rw [use_cellIn] at q; cases c <;> simp at q⟩

variable {P : Dig → Prop}

theorem rel_eq {A : Type _} {x y : Option A} (h : Option.Rel Eq x y) : x = y := by
  cases h with
  | none => rfl
  | some r => rw [r]

theorem Family.trace_congr (a : AgreeAt P g g') (n : ∀ e ∈ τ, P (name e.1)) :
    (∀ s, Z.place g τ s = Z.place g' τ s) ∧ Z.born g τ = Z.born g' τ := by
  have st : Z.start g = Z.start g' := Z.string g g' a.1
  have := trace_rel (init := Z.start g) (init' := Z.start g') (next := Spot.next g) (next' := Spot.next g') (R := Eq) τ
    (fun _ => congrFun st _) (fun e t p q m r => by
      subst r
      have c := a.2 _ (n e (m.subset List.mem_cons_self))
      simp only [Spot.next]
      rw [show site (e :: t) = e.1 from rfl, advance_congr c]) τ (List.suffix_refl _)
  exact ⟨fun s => rel_eq (this.1 s), rel_eq this.2⟩

theorem name_absorbOf (y) : name (absorbOf y) = name y := name_workAbsorb _ _

theorem Family.job_congr (a : AgreeAt P g g') {e L} (n : ∀ x ∈ e :: L, P (name x.1)) : Z.job g (e :: L) = Z.job g' (e :: L) := by
  have nL : ∀ x ∈ L, P (name x.1) := fun x m => n x (List.mem_cons_of_mem _ m)
  have du : Z.due g L (name e.1) = Z.due g' L (name e.1) := by
    simp only [Family.due, (Family.trace_congr a nL).1, awaits_congr (a.2 _ (n e List.mem_cons_self))]
  have b1 := (Z.trace_congr a n).2
  have b2 := (Z.trace_congr (τ := (absorbOf e.1, 0) :: L) a
    (List.forall_mem_cons.2 ⟨by rw [name_absorbOf]; exact n e List.mem_cons_self, nL⟩)).2
  simp only [Family.job, site, List.headD_cons, List.tail_cons, du, b1, b2]

theorem SpotJob.tail_congr {s} (a : ∀ c, g (cellIn s c) = g' (cellIn s c)) (j : SpotJob Name) : j.tail g s = j.tail g' s := by
  unfold SpotJob.tail; split
  exacts [rfl, afterFirst_congr a _ _, rfl]

theorem Family.used_congr (a : AgreeAt P g g') : ∀ L : Log, (∀ e ∈ L, P (name e.1) ∧ P e.2) → Z.used B g L = Z.used B g' L
  | [], _ => rfl
  | e :: L, m => by
    have c := a.2 _ (m e List.mem_cons_self).2
    rw [Family.used, Family.used, used_congr a L fun e q => m e (List.mem_cons_of_mem _ q)]
    simp only [Family.charge, Family.job_congr a fun x q => (m x q).1, SpotJob.tail_congr (s := out (e :: L)) c,
      spentCut_congr (s := out (e :: L)) c]

theorem fresh_unasked {d : Dig} {τ : Log} (n : ∀ e ∈ τ, name e.1 ≠ d) : freshCells d 0 ⊆ {y | ¬ Asked τ y} := by
  rintro _ ⟨c, -, rfl⟩ ⟨d, q⟩
  exact n _ q (name_cellIn _ _)

theorem ind_or {p q r : Prop} (h : p → q ∨ r) : (if p then (1 : ℝ≥0∞) else 0) ≤ (if q then 1 else 0) + if r then 1 else 0 := by
  split
  · next a =>
    rcases h a with a | a
    · rw [if_pos a]; exact le_self_add
    · rw [if_pos a]; exact le_add_self
  · exact bot_le

/-- A step of the transcript. -/
theorem Family.fair_step {x d L} (u : use x ≠ 44) : Fair {y | ¬ Asked ((x, d) :: L) y}
    (fun g => if Z.Cut B g ((x, d) :: L) (Z.used B g L) then 1 else 0) fun g => Z.charge B g ((x, d) :: L) (Z.used B g L) := by
  by_cases good : Good Z.X ((x, d) :: L)
  swap
  · exact Fair.zero fun g => if_neg fun ⟨j, e, _⟩ => (Family.job_cases e).elim (fun q => u q.1) fun q => good q.2.1
  obtain ⟨n, m⟩ := fresh_of_good good
  let U : Set Bytes := {y | y ∈ freshCells d 0 ∨ (y = testOf x ∧ ¬ Asked ((x, d) :: L) y)}
  refine Fair.mono (U := U) (Fair.fix fun g₀ => ?_) fun y (q : y ∈ U) => Or.elim q (fun q => fresh_unasked n q) (·.2)
  have ag : ∀ g, (∀ y ∉ U, g y = g₀ y) → Z.job g ((x, d) :: L) = Z.job g₀ ((x, d) :: L) ∧ Z.used B g L = Z.used B g₀ L := fun g a =>
    have := agree_off (d := d) (fun y (q : y ∈ U) => Or.imp_right (fun q : y = testOf x ∧ _ => .inl (by rw [q.1]; exact use_work _ _)) q) a
    ⟨Z.job_congr this n, Z.used_congr this L fun e q => ⟨n e (List.mem_cons_of_mem _ q), m e q⟩⟩
  cases e : Z.job g₀ ((x, d) :: L) with
  | none => exact ⟨fun _ => 0, fun _ => 0, Fair.zero fun _ => rfl, fun g a =>
      ⟨(if_neg fun ⟨j, e', _⟩ => by rw [(ag g a).1, e] at e'; cases e').le, bot_le⟩⟩
  | some j =>
    by_cases z : Z.used B g₀ L + j.head ≤ B
    swap
    · exact ⟨fun _ => 0, fun _ => 0, Fair.zero fun _ => rfl, fun g a => ⟨(if_neg fun ⟨j', e', q, _⟩ => by
        rw [(ag g a).1, e] at e'; cases e'; exact z ((ag g a).2 ▸ q)).le, bot_le⟩⟩
    have one : Fair U (fun g => if Z.First g ((x, d) :: L) j then 1 else 0) fun _ => j.head := by
      rcases Family.job_cases e with q | ⟨u2, -, ⟨md, -⟩ | ⟨md, r, hd⟩⟩
      · exact absurd q.1 u
      · exact Fair.zero fun g => if_neg (by simp [Family.First, md])
      by_cases q : Asked L (testOf x)
      · exact Fair.zero fun g => if_neg fun f => by simp only [Family.First, md] at f; exact f.1 q
      have q' : ¬ Asked ((x, d) :: L) (testOf x) := fun ⟨v, w⟩ => (List.mem_cons.1 w).elim
        (fun w => u (by rw [← (Prod.mk.inj w).1]; exact use_work _ _)) fun w => q ⟨v, w⟩
      rw [hd, show site ((x, d) :: L) = x from rfl, List.tail_cons, if_neg q]
      have := ch_test (U := U) r.1 (.inr ⟨rfl, q'⟩) (short_work _ _)
        ((first_ch (s := d) (claim := j.p.claim) (o := j.p.oracles) j.bits r.2.2).mono fun y w => ⟨.inl w, fun v => by
          obtain ⟨c, -, w⟩ := w
          have := congrArg use (v.symm.trans w)
          rw [use_cellIn, testOf, use_work] at this; cases c <;> simp at this⟩)
      exact (fair_of_ch.2 this).le (fun g => ind_mono fun f => by simp only [Family.First, md] at f; exact f.2) fun _ => le_rfl
    have two : Fair U (fun g => if lostCut B g d j.p.claim j.p.oracles (j.tail g d).1 (j.tail g d).2.1 (j.tail g d).2.2
        (Z.used B g₀ L + j.head) then 1 else 0)
        fun g => spentCut B g d j.p.oracles (j.tail g d).1 (j.tail g d).2.1 (j.tail g d).2.2 (Z.used B g₀ L + j.head) := by
      refine Fair.mono ?_ fun y (w : y ∈ freshCells d 0) => .inl w
      rcases Family.job_cases e with q | ⟨-, -, ⟨md, -, r⟩ | ⟨md, r, -⟩⟩
      · exact absurd q.1 u
      · simp only [SpotJob.tail, md]; exact turn_fair _ _ _ _ _ r
      · simp only [SpotJob.tail, md]; exact rest_fair _ r.2.2
    refine ⟨_, _, one.add two, fun g a => ⟨ind_or fun ⟨j', e', _, w⟩ => ?_, ?_⟩⟩
    · rw [(ag g a).1, e] at e'; cases e'
      rwa [(ag g a).2] at w
    · rw [Family.charge, (ag g a).1, e, (ag g a).2, Option.elim, if_pos z]; exact le_rfl

/-- The risk of a test once its answer is known. -/
def Family.risk (Z : Family Name) (B : ℝ≥0∞) (x : Bytes) (L : Log) (d : Dig) (g : _root_.HashCore.Game.Fn) : ℝ≥0∞ := (Z.job g ((x, 0) :: L)).elim 0 fun j =>
  if passes j.bits d = true then 2 ^ j.bits * (if Z.used B g L + j.head ≤ B then j.head else 0) else 0

theorem Family.job_test {x d L} (u : use x = 44) : Z.job g ((x, d) :: L) = Z.job g ((x, 0) :: L) := by
  simp only [Family.job, site, List.headD_cons, List.tail_cons, u, if_true]

/-- A test, its answer being known. -/
theorem Family.fair_test {x d L} (u : use x = 44) : Fair {y | ¬ Asked ((x, d) :: L) y}
    (fun g => if Z.Cut B g ((x, d) :: L) (Z.used B g L) then 1 else 0) (Z.risk B x L d) := by
  refine Fair.mono (U := {y | ¬ Asked ((x, d) :: L) y ∧ y ≠ absorbOf x}) (Fair.fix fun g₀ => ?_) fun _ q => q.1
  generalize hd : g₀ (absorbOf x) = d'
  obtain ⟨E, hE⟩ : ∃ E : _root_.HashCore.Game.Fn → Prop, E = fun g => g (absorbOf x) = d' ∧ Z.Cut B g ((x, d) :: L) (Z.used B g L) := ⟨_, rfl⟩
  refine ⟨fun g => if E g then 1 else 0, _, ?_,
    fun g a => ⟨ind_mono fun q => by rw [hE]; exact ⟨(a _ fun w => w.2 rfl).trans hd, q⟩, le_rfl⟩⟩
  have md : ∀ {g j}, Z.job g ((x, d) :: L) = some j → j.mode = .test ∧ j.p.Ready Z.bound j.bits ∧ j.head = j.p.errors.headD 0 :=
    fun e => (Family.job_cases e).elim (·.2.2.2) fun q => by have := q.1; rw [show site _ = x from rfl] at this; omega
  have cut : ∀ {g}, E g → ∃ j, Z.job g ((x, d) :: L) = some j ∧
      Z.used B g L + j.head ≤ B ∧ passes j.bits d = true ∧ Good Z.X ((absorbOf x, d') :: (x, d) :: L) ∧
      firstLost g d' j.p.claim j.p.oracles j.bits j.p.rounds j.p.errors := fun q => by
    rw [hE] at q
    obtain ⟨v, j, e, z, w⟩ := q
    simp only [Family.First, SpotJob.tail, (md e).1, lostCut, or_false, site, out, List.headD_cons, v] at w
    exact ⟨j, e, z, w⟩
  by_cases good : Good Z.X ((absorbOf x, d') :: (x, d) :: L)
  swap
  · exact Fair.zero fun g => if_neg fun q => let ⟨_, _, _, _, w, _⟩ := cut q; good w
  obtain ⟨n, m⟩ := fresh_of_good good
  have n' : ∀ e ∈ (x, d) :: L, name e.1 ≠ d' := fun e q => n e (List.mem_cons_of_mem _ q)
  refine Fair.mono (U := freshCells d' 0) (Fair.fix fun g₁ => ?_) fun y q =>
    ⟨fresh_unasked n' q, fun v => fresh_unasked n q (by rw [v]; exact ⟨_, List.mem_cons_self⟩)⟩
  have ag : ∀ g, (∀ y ∉ freshCells d' 0, g y = g₁ y) →
      Z.job g ((x, d) :: L) = Z.job g₁ ((x, d) :: L) ∧ Z.used B g L = Z.used B g₁ L := fun g a =>
    have := agree_off (d := d') (fun y q => .inl q) a
    ⟨Z.job_congr this n', Z.used_congr this L fun e q =>
      ⟨n' e (List.mem_cons_of_mem _ q), m e (List.mem_cons_of_mem _ q)⟩⟩
  cases e : Z.job g₁ ((x, d) :: L) with
  | none => exact ⟨fun _ => 0, fun _ => 0, Fair.zero fun _ => rfl, fun g a =>
      ⟨(if_neg fun q => by obtain ⟨j, e', -⟩ := cut q; rw [(ag g a).1, e] at e'; cases e').le, bot_le⟩⟩
  | some j =>
    by_cases z : Z.used B g₁ L + j.head ≤ B ∧ passes j.bits d = true
    swap
    · exact ⟨fun _ => 0, fun _ => 0, Fair.zero fun _ => rfl, fun g a => ⟨(if_neg fun q => by
        obtain ⟨j', e', v, w, -⟩ := cut q
        rw [(ag g a).1, e] at e'; cases e'; exact z ⟨(ag g a).2 ▸ v, w⟩).le, bot_le⟩⟩
    refine ⟨_, _, fair_of_ch.2 (first_ch (s := d') (claim := j.p.claim) (o := j.p.oracles) j.bits (md e).2.1.2.2),
      fun g a => ⟨ind_mono fun q => ?_, ?_⟩⟩
    · obtain ⟨j', e', -, -, -, w⟩ := cut q
      rw [(ag g a).1, e] at e'; cases e'; exact w
    · rw [Family.risk, ← Family.job_test u (d := d), (ag g a).1, e, (ag g a).2, Option.elim, if_pos z.2, if_pos z.1, (md e).2.2]

theorem agree_put {x d} (u : use x = 44) : AgreeAt (fun _ => True) (putAt g x d) g := by
  have : ∀ y, use y ≠ 44 → putAt g x d y = g y := fun y q => by
    unfold putAt; split
    exacts [Function.update_of_ne (by rintro rfl; exact q u) _ _, rfl]
  exact ⟨fun y q => this y (by omega), fun s _ c => this _ (by rw [use_cellIn]; cases c <;> simp)⟩

/-- **In the mean over its answer a test costs its price.** -/
theorem Family.mean_test {x L} (u : use x = 44) (g : _root_.HashCore.Game.Fn) : avg (fun d => Z.risk B x L d (putAt g x d)) ≤
    avg fun d => Z.charge B (putAt g x d) ((x, d) :: L) (Z.used B (putAt g x d) L) := by
  have j1 : ∀ d d', Z.job (putAt g x d) ((x, d') :: L) = Z.job g ((x, 0) :: L) := fun d d' =>
    (Z.job_congr (agree_put u) fun _ _ => trivial).trans (Family.job_test u)
  have u1 : ∀ d, Z.used B (putAt g x d) L = Z.used B g L := fun d => Z.used_congr (agree_put u) L fun _ _ => ⟨trivial, trivial⟩
  simp only [Family.risk, Family.charge, j1, u1]
  cases e : Z.job g ((x, 0) :: L) with
  | none => exact le_rfl
  | some j =>
    have r : j.p.Ready Z.bound j.bits :=
      (Family.job_cases e).elim (·.2.2.2.2.1) fun q => by have := q.1; rw [show site _ = x from rfl] at this; omega
    simp only [Option.elim]
    refine (avg_passes r.1 _).trans ((avg_const _).ge.trans (avg_mono fun d => ?_))
    split
    exacts [le_self_add, le_rfl]

variable (Z)

theorem Family.fair (B : ℝ≥0∞) : ∃ Φ Ψ : _root_.HashCore.Game.Fn → Log → ℝ≥0∞, FairMean Φ Ψ ∧
    (∀ g L, sumL (Ψ g) L ≤ B) ∧ ∀ g L τ, sumL (Z.price g) L ≤ B → τ <:+ L → Z.Bad g τ → 1 ≤ sumL (Φ g) L := by
  refine ⟨fun g τ => if Z.Cut B g τ (Z.used B g τ.tail) then 1 else 0,
    fun g τ => Z.charge B g τ (Z.used B g τ.tail), fun x L => ?_, fun g L => ?_, fun g L τ b s ⟨j, e, bad⟩ => ?_⟩
  · by_cases u : use x = 44
    · exact ⟨_, fun d => Family.fair_test u, Family.mean_test u⟩
    · exact ⟨_, fun d => Family.fair_step u, fun _ => le_rfl⟩
  · refine le_trans (le_of_eq ?_) (Family.used_le (Z := Z) (g := g) L)
    induction L with
    | nil => rfl
    | cons e L ih => rw [sumL, ih]; rfl
  · obtain _ | ⟨x, τ⟩ := τ
    · rcases Family.job_cases e with q | q <;> exact absurd q.1 (by decide)
    have := (sumL_mono _ s).trans b
    rw [sumL, add_comm, Family.price, e, Option.elim, ← add_assoc] at this
    have z := (add_le_add (add_le_add (Family.used_le_price (Z := Z) (B := B) (g := g) τ) le_rfl) le_rfl).trans this
    exact le_trans (le_of_eq (if_pos ⟨j, e, le_self_add.trans z, bad.imp_right (lostCut_of _ _ _ _ z)⟩).symm) (le_sumL s)

end FlashProve.Compiler
