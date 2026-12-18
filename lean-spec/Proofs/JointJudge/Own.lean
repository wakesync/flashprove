-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.JointJudge.Seat

/-! Randomness that is taken over from draws which nothing else reads has the law of one's own. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.JointJudge
open Statements HashCore.F128 Proofs.Prover Proofs.Sites Proofs.Sites.Shared Function
open Proofs.Writer (table indices)
open Top (tapeOf)

theorem table_copy {l} : ∀ (src) (σ : ℕ × ℕ × ℕ → Option (ℕ × ℕ × ℕ)), (∀ i j, σ i = some j → i ∈ l ∧ j ∈ src) →
    (∀ i i' j, σ i = some j → σ i' = some j → i = i') →
    ((table 32 src).bind fun s => (table 32 l).map fun o i => (σ i).elim (o i) s) = table 32 l
  | [], σ, m, _ => by
    have e i : σ i = none := Option.eq_none_iff_forall_ne_some.2 fun j k => nomatch (m i j k).2
    simp only [e, Option.elim_none, PMF.bind_const]
    exact PMF.map_id _
  | j :: src, σ, m, inj => by
    let τ i := if σ i = some j then none else σ i
    have of {i k} (e : τ i = some k) : σ i = some k ∧ k ≠ j := by grind
    have ih := table_copy (l := l) src τ (fun i k e => (m i k (of e).1).imp_right fun u => (List.mem_cons.1 u).resolve_left (of e).2)
      fun i i' k e e' => inj i i' k (of e).1 (of e').1
    rw [table_cons]
    by_cases hit : ∃ i, σ i = some j
    · obtain ⟨a, hit⟩ := hit
      have e (s o : Salts) v : (fun i => (σ i).elim (o i) (update s j v)) = update (fun i => (τ i).elim (o i) s) a v := funext fun i => by
        by_cases u : i = a
        · simp [u, hit]
        have no : σ i ≠ some j := fun k => u (inj _ _ _ k hit)
        simp only [update_of_ne u, τ, if_neg no]
        cases k : σ i
        exacts [rfl, update_of_ne (fun e => no (k.trans (congrArg some e))) ..]
      conv_rhs => rw [← table_fresh (m a j hit).1, ← ih]
      simp only [PMF.map, PMF.bind_bind, comp_def, PMF.pure_bind, e]
      exact congrArg _ (funext fun _ => PMF.bind_comm ..)
    · have e (s o : Salts) v : (fun i => (σ i).elim (o i) (update s j v)) = fun i => (τ i).elim (o i) s := funext fun i => by
        have no : σ i ≠ some j := fun k => hit ⟨i, k⟩
        simp only [τ, if_neg no]
        cases k : σ i
        exacts [rfl, update_of_ne (fun e => no (k.trans (congrArg some e))) ..]
      conv_rhs => rw [← ih]
      simp only [PMF.map, PMF.bind_bind, comp_def, PMF.pure_bind, e, PMF.bind_const]

variable (plan : Bool → ProverProgram) (format : Bool → CommitmentFormat)

def tapeFrom (g : Bool) (t : RandomTape) (ρ : Bool → RandomTape) : Bool → RandomTape :=
  update ρ g fun line cell => if line = 0 ∧ line < (plan g).lines ∧ cell < (plan g).cells then t 0 cell else ρ g line cell

def origin (g : Bool) (i : ℕ × ℕ × ℕ) : Option (ℕ × ℕ × ℕ) :=
  if i.1 = (bif g then 4 else 0) ∧ (i.2.1 = 0 ∧ i.2.2 < (format g).symbols ∨ i.2.1 = 1 ∧ i.2.2 = 0) then some (0, i.2) else none

def takeOne (g : Bool) (a : RandomTape × Salts) (own : (Bool → RandomTape) × Salts) : (Bool → RandomTape) × Salts :=
  (tapeFrom plan g a.1 own.1, fun i => (origin format g i).elim (own.2 i) a.2)

theorem withShared_eq (shared) : withShared plan format shared = takeOne plan format false (shared false) ∘ takeOne plan format true (shared true) := by
  funext own
  refine Prod.ext (funext fun g => ?_) (funext fun ⟨group, tree, leaf⟩ => ?_)
  · cases g <;> simp [withShared, takeOne, tapeFrom]
  · simp only [withShared, takeOne, origin, comp_apply, cond_true, cond_false]
    by_cases a : group = 0
    · subst a; simp; split <;> rfl
    by_cases b : group = 4
    · subst b; simp; split <;> rfl
    simp [a, b]

variable {plan format} {N : ℕ} (cells : ∀ g, (plan g).cells ≤ N) (symbols : ∀ g, (format g).symbols ≤ 2 ^ 35) (h : Hash)

include cells in
theorem tapeFrom_law (g) : ((PMF.uniformOfFintype (KL.Slot p128 N)).bind fun t =>
    ((twoTapes plan).run h).map (tapeFrom plan g (tapeOf (n := 1) fun _ => t))) = (twoTapes plan).run h := by
  simp only [twoTapes, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, Plans.run_sample]
  cases g
  · conv_rhs => rw [← KL.Slot.uniform (slots := (plan false).lines) (cells false)]
    simp only [PMF.map, PMF.bind_bind, comp_def, PMF.pure_bind, ← tape_written]
    congr! 7 with t a b; funext g
    cases g <;> simp [tapeFrom]
  · conv_rhs => rw [← KL.Slot.uniform (slots := (plan true).lines) (cells true)]
    simp only [PMF.map, PMF.bind_bind, comp_def, PMF.pure_bind, ← tape_written]
    rw [PMF.bind_comm]
    congr! 7 with a t b; funext g
    cases g <;> simp [tapeFrom]

include cells symbols
theorem takeOne_law (g) : (((drawShared N).run h).bind fun a => (salted (twoTapes plan) 32 h).map (takeOne plan format g a)) =
    salted (twoTapes plan) 32 h := by
  have salts := table_copy (l := indices (2 ^ 26) (2 ^ 35)) (indices (2 ^ 26) (2 ^ 35)) (origin format g)
    (fun ⟨a, b, c⟩ j e => by
      obtain ⟨k, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
      have := symbols g
      simp only [mem_indices]
      cases g <;> simp only [cond_true, cond_false] at k <;> omega)
    fun i i' j e e' => by
      obtain ⟨k, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
      obtain ⟨k', e'⟩ := Option.ite_none_right_eq_some.1 e'
      exact Prod.ext (k.1.trans k'.1.symm) (congrArg Prod.snd (Option.some.inj e')).symm
  rw [salted, Writer.run_drawSalts, run_drawShared]
  generalize table 32 (indices (2 ^ 26) (2 ^ 35)) = T at salts
  conv_rhs => rw [← tapeFrom_law cells h g, ← salts]
  simp only [PMF.map, PMF.bind_bind, comp_def, PMF.pure_bind, takeOne]
  exact congrArg _ (funext fun _ => PMF.bind_comm ..)

theorem withShared_law : (((drawShared N).run h).bind fun a => ((drawShared N).run h).bind fun b =>
    (salted (twoTapes plan) 32 h).map (withShared plan format fun g => bif g then b else a)) = salted (twoTapes plan) 32 h := by
  simp only [withShared_eq, ← PMF.map_comp, cond_true, cond_false, ← PMF.map_bind, takeOne_law cells symbols h]

omit cells symbols

theorem judge_own {J : Judge} (plans : JudgeProverSetup J) (x placement budget secrets) (cells : ∀ g, (offline J plans.description g).cells ≤ N) :
    let H := (plans.provers placement).under x
    (((drawShared N).run h).bind fun a => ((drawShared N).run h).bind fun b =>
      (H.startWith secrets (withShared (offline J plans.description) J.format fun g => bif g then b else a)).run h) =
      (H.renewingService budget secrets).start.run h := by
  intro H
  have k := congrArg (PMF.map (started H secrets h)) (withShared_law cells (JointJudge.symbols_le J) h)
  simp only [PMF.map_bind, PMF.map_comp] at k
  simp only [run_startWith]
  exact k.trans (run_renewing_start H budget secrets h).symm

theorem inOrder_fresh {α : Type} (draw : RandomizedAlgorithm α) : ∀ {n} (i : Fin n),
    (((inOrder fun _ : Fin n => draw).run h).bind fun s => (draw.run h).map (update s i)) = (inOrder fun _ => draw).run h
  | n + 1, i => by
    simp only [inOrder, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure]
    cases i using Fin.cases with
    | zero =>
      simp only [PMF.map, PMF.bind_bind, comp_def, PMF.pure_bind, Fin.update_cons_zero, PMF.bind_const]
      exact PMF.bind_comm ..
    | succ i =>
      conv_rhs => rw [← inOrder_fresh draw i]
      simp only [PMF.map, PMF.bind_bind, comp_def, PMF.pure_bind, Fin.cons_update]

/-- Of one list of draws, those at `number j g` are read by the start of `j` alone. -/
theorem inOrder_own {α β : Type} {n} (draw : RandomizedAlgorithm α) : ∀ {k} {γ : Fin k → Type} (number : Fin k → Bool → Fin n)
    (start : ∀ j, (Bool → α) → RandomizedAlgorithm (γ j)) (own : ∀ j, RandomizedAlgorithm (γ j)) (F : (Fin n → α) → (∀ j, γ j) → PMF β),
    (∀ j g j' g', number j g = number j' g' → j = j' ∧ g = g') →
    (∀ j, ((draw.run h).bind fun a => (draw.run h).bind fun b => (start j fun g => bif g then b else a).run h) = (own j).run h) →
    (∀ s j g v, F (update s (number j g) v) = F s) →
    (((inOrder fun _ : Fin n => draw).run h).bind fun s => ((inOrder fun j => start j (s ∘ number j)).run h).bind (F s)) =
      ((inOrder fun _ : Fin n => draw).run h).bind fun s => ((inOrder own).run h).bind (F s)
  | 0, _, _, _, _, _, _, _, _ => rfl
  | k + 1, γ, number, start, own, F, inj, each, blind => by
    have ih := inOrder_own draw (fun j => number j.succ) (fun j => start j.succ) (fun j => own j.succ)
      (fun s r => ((own 0).run h).bind fun a => F s (Fin.cons a r)) (fun _ _ _ _ e => (inj _ _ _ _ e).imp_left (Fin.succ_injective _ ·))
      (fun j => each j.succ) (fun s j g v => by simp only [blind])
    have first (s : Fin n → α) a b : update (update s (number 0 false) a) (number 0 true) b ∘ number 0 = fun g => bif g then b else a := funext fun
      | true => update_self ..
      | false => (update_of_ne (fun e => Bool.false_ne_true (inj 0 false 0 true e).2) ..).trans (update_self ..)
    have rest (s : Fin n → α) g a (j : Fin k) : update s (number 0 g) a ∘ number j.succ = s ∘ number j.succ :=
      funext fun _ => update_of_ne (fun e => Fin.succ_ne_zero _ (inj _ _ _ _ e).1) ..
    have fresh := inOrder_fresh h draw (n := n)
    generalize (inOrder fun _ : Fin n => draw).run h = P at ih fresh ⊢
    conv_lhs => rw [← fresh (number 0 true), ← fresh (number 0 false)]
    simp only [inOrder, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_map, PMF.bind_bind, PMF.pure_bind]
    refine Eq.trans (congrArg _ (funext fun s => ?_)) (ih.trans (congrArg _ (funext fun s => PMF.bind_comm ..)))
    rw [PMF.bind_comm _ ((own 0).run h), ← each 0, PMF.bind_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [comp_apply, PMF.bind_map, PMF.bind_bind]
    refine congrArg _ (funext fun b => ?_)
    simp only [comp_apply, first, rest, blind]

end Proofs.JointJudge
