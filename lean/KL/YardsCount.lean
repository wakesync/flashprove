-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardsCount.lean: yards under common roots: the error in numbers, and what their service asks. After KL/YardRootsCount and FinalJoinRootsHides. -/
import KL.YardsTop
import KL.YardRootsCount
import KL.KeysTimid
import KL.JointIds
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 600
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Yards
open VerifiableInference Ride Counted Star Kits Keys Function Yard KL
open RandomizedOracleAlgorithm (each)
variable {Report : Type} {n : ℕ} {V Tail : Fin n → Type} [∀ j, Fintype (Tail j)] [∀ j, Nonempty (Tail j)]
namespace Roots
variable {Y : ∀ j, Yard (V j) Report (Tail j)} {R : Roots Y} {x : ∀ j, (Y j).Secrets}
theorem meek (s : R.Secrets) {b start cost} (k : ∀ j, Meek ((Y j).service (x j)) 0 b) (stock : ∀ j y, Tame start ((R.stock j).make y))
    (bond : ∀ e, Joint.Ties (R.bond e) ∧ ∀ D o s side, Few ((R.bond e).make D o s side) cost fun _ => True) : Meek (service s x) (R.m * start) (b + R.k * (cost + 2)) := by
  have tie made e a : Tame (cost + 2) (tie s made e a) := Tame.bind (m := 0) ⟨fun _ _ _ => .quiet (own_quiet _), own_quiet _⟩ (fun _ => Tame.bind (m := 2) (n := cost)
    ⟨fun _ _ l => .step ((l.statement _ _ _ _).bind (only_pure _)), by exact fun _ _ => trivial⟩ (fun _ => ⟨fun _ _ l => .step (l.bond (bond e).1 _ _ _ _), FewAlg.queryBound ((bond e).2 ..)⟩) (by omega)) (Nat.zero_add _).le
  refine ⟨by exact Tame.bind (m := 0) ((Tame.each fun j => (k j).1).map _ le_rfl) (fun _ => (Tame.each fun j => stock j _).map _ le_rfl) (Nat.zero_add _).le,
    fun σ => ⟨fun m l => (Tame.map (((k m.1).2 _).1 m.2 l) _ le_rfl).bind (fun z => Tame.map (n := R.k * (cost + 2)) (Tame.each fun e => ?_) _ le_rfl) le_rfl, fun i y => ?_⟩⟩
  · dsimp only; generalize @ite _ _ (_) _ _ = u; cases u; exacts [.done .., (tie ..).map _ le_rfl]
  simp only [service, tied, Service.all]; cases σ.1.2[i]?; exacts [.done .., .done ..]
variable [Lifetime] {o s shows places : Fin n → ℕ} {most : ℕ}
/-- **Yards under common roots**, in numbers. -/
theorem hides (good : ∀ j, (Y j).Good (x j) ⟨o j, s j, 0, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 54 + 1⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 1, 2 ^ 48, 0⟩ (2 ^ 26) (2 ^ 54))
    (few : ∀ j, (s j ≤ 2 ^ 15 ∧ (Y j).masters ≤ (Y j).copies ∧ (Y j).copies ≤ 2 ^ 16) ∧ (Y j).firsts none + (Y j).links none ≤ most ∧ shows j ≠ 0 ∧ places j ≤ shows j * o j ∧ most * shows j ≤ 2 ^ 18 ∧ ∀ i, ((Y j).budget i).batches + shows j ≤ s j)
    {room} (good' : R.Good places room (1 / 2 ^ 180) (1 / 2 ^ 381) ⟨2 * 2 ^ 25 + 1, 4 * 2 ^ 25 + 2, 2 ^ 25, 1, 2 ^ 53 + 2 ^ 48, 0⟩ (2 ^ 25) (2 ^ 53 + 2 ^ 48)) (small : n ≤ 16 ∧ R.m ≤ 32 ∧ R.k ≤ 32 ∧ n * most < 2 ^ 16)
    {t t' : R.Secrets} (ready : Ready t (fun j => (x j).1) (1 / 2 ^ 180)) (ready' : Ready t' (fun j => (Y j).model.blank) (1 / 2 ^ 180)) {q} (le : q ≤ Lifetime.turns * (9 * 2 ^ 50)) (p any) :
    Below (service t x).world ((program t' any).world (tells x)) (Limits.all (fun j => (Y j).takes) Lifetime.turns q p)
      (∑ j, 3 * Yard.error ((Y j).firsts none + (Y j).links none) (Y j).copies (s j) / 2 + ((n * most + 2) * Lifetime.turns : ℕ) / 2 ^ 158) := fun run E => by
  have least := Lifetime.least; obtain ⟨many, m, k, all⟩ := small
  have size j : (Y j).size = (Y j).firsts none + (Y j).links none := by have := (good j).room none; show _ - 1 + 1 + _ = _; omega
  have big j : shows j ≤ s j := let ⟨i⟩ := (good j).some.1; le_add_self.trans ((few j).2.2.2.2.2 i)
  have top (j : Fin n) : most ≤ 2 ^ 16 := (Nat.le_mul_of_pos_left _ j.pos).trans all.le
  obtain ⟨Q, e⟩ : ∃ Q, R.queries ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 54 + 1⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 1, 2 ^ 48, 0⟩ (2 ^ 54) most ⟨2 * 2 ^ 25 + 1, 4 * 2 ^ 25 + 2, 2 ^ 25, 1, 2 ^ 53 + 2 ^ 48, 0⟩ (2 ^ 25) (2 ^ 53 + 2 ^ 48) Lifetime.turns q = Q := ⟨_, rfl⟩
  have bound : Q ≤ Lifetime.turns * (11 * 2 ^ 52) := by
    subst e; simp only [queries, stepCost]; rw [Nat.mul_add n, ← Nat.mul_assoc n]; generalize n * most = N at all; generalize Lifetime.turns = T at *; clear * - le least many m k all; zify at *; linarith
  let g j link := ((good j).modelLone link).some
  let ε j : ℝ≥0∞ := ((s j + 12) * (Lifetime.turns * 15) * 55 : ℕ) / 2 ^ 179 + Lifetime.turns * 29 / 2 ^ 179
  have a := below any good g (most := most) (fun j => (size j).trans_le (few j).2.1) good' (cap := fun j => s j - shows j) (shows := shows) (b := Lifetime.turns) (q := q) (p := p) ready ready' (by norm_num) (by norm_num)
    (fun j => ⟨fun i => Nat.le_sub_of_add_le ((few j).2.2.2.2.2 i), (few j).2.2.1, (few j).2.2.2.1, (Nat.sub_add_cancel (big j)).le, by have := (few j).1.1; omega⟩) fun j =>
      guardsEarly (ε := ε j) (N := Lifetime.turns * (10 * 2 ^ 53) - 2 ^ 18) (good := good j) (by norm_num) (by have := (few j).1.1; show s j ≤ _; omega) (fun W u a y L v => ?_) (by
        have := (size j).trans_le ((few j).2.1.trans (top j)); rw [e]; simp only [Yard.cost]; generalize (Y j).size = N at this; generalize Lifetime.turns = T at *; clear * - this bound least; omega) (any j) _
  · refine (a run E).trans (add_le_add le_rfl ?_)
    have two := Joint.bondError_le (S := R.star g) (n := n * most + 1) (start := n * (most * (4 * 2 ^ 48 + 7)) + R.k * 2) (turn := 2 ^ 55) (q := q + Lifetime.turns * (5 * 2 ^ 48 + 6 * 2 ^ 24 + 7)) m k all (by rw [← Nat.mul_assoc]; omega) le_rfl (by omega)
    refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ((mul_le_mul_right (le_of_eq_of_le ?_ two) 2).trans (by have : (0 : ℝ) ≤ Lifetime.turns := (by positivity); in_reals; linarith))
    swap; · have e : q + Lifetime.turns * (5 * 2 ^ 48 + 2 * 2 ^ 54 + 6 * 2 ^ 24 + 7) = q + Lifetime.turns * (5 * 2 ^ 48 + 6 * 2 ^ 24 + 7) + Lifetime.turns * 2 ^ 55 := by omega
            simp only [Joint.bondError, stepCost, e]
    obtain ⟨⟨short, fewer, copies⟩, fits, -, -, shown, -⟩ := few j; have room := (good j).room none; have top := top j; have size := size j
    have one := Kits.error_le' (K := Joint.wide (Lode.thin (g j) ((Y j).firsts none - 1) ((Y j).links none) (s j - shows j)) (fun _ => shows j) fun _ _ _ => []) (c := 13) (s := s j) (o := o j) (b := Lifetime.turns + ∑ _ : Fin (Y j).size, shows j) (w := 2 * 2 ^ 24 + 1 + (2 * 2 ^ 24 + 1) + (0 + 2)) (v := 2 * 2 ^ 48 + 9)
      (q := Q + (4 * (Y j).size + Lifetime.turns * (5 * 2 ^ 48 + 2 ^ 54 + 12)) + (Y j).size * (2 ^ 48 + 4)) short (by norm_num) rfl (by show (Y j).size ≤ _; omega) (fun _ => Nat.sub_add_cancel (big j))
      (by have := Nat.mul_le_mul_right (shows j) (size.trans_le fits); simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]; omega) (by show 0 < (Y j).size; omega) (by norm_num) (by omega)
    rw [e]
    refine (add_le_add (add_le_add (add_le_add one le_rfl) le_rfl) le_rfl).trans ?_
    simp only [Yard.apartError, At.strand, Yard.error, ε, show (Y j).firsts none - 1 + 1 + (Y j).links none = _ from size, size]
    grw [fewer]
    have some : (1 : ℝ) ≤ ((Y j).firsts none + (Y j).links none : ℕ) := by exact_mod_cast (by omega)
    generalize (Y j).firsts none + (Y j).links none = m at *
    have c : ((Y j).copies : ℝ) ≤ 2 ^ 16 := by exact_mod_cast copies
    have d : (0 : ℝ) ≤ (Y j).copies * (Lifetime.turns * s j) := by positivity
    have e : (0 : ℝ) ≤ (Y j).copies * Lifetime.turns := by positivity
    have f : (0 : ℝ) ≤ m * m := by positivity
    have u : (0 : ℝ) ≤ m * (Lifetime.turns * s j) := by positivity
    have w : (Lifetime.turns : ℝ) ≤ m * Lifetime.turns := le_mul_of_one_le_left (by positivity) some
    in_reals; linarith [Lifetime.real.2.2.2, Lifetime.real.1]
  clear bound e
  have := (good j).room (some a); obtain ⟨⟨short, -, copies⟩, -⟩ := few j
  refine (add_le_add (Kits.errorAt_le (c := 15) (s := s j) (o := o j) short (by norm_num) rfl (by show (Y j).room a ≤ _; omega) (fun _ => rfl) (by show 0 < (Y j).room a; unfold Yard.room; omega) (by norm_num) (by omega)) le_rfl).trans ?_
  rw [add_right_comm, mul_add]
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  have w : (Y j).room a * 2 * ((Y j).room a * 2) * (2 * At.strand (2 ^ 48) At.size) ≤ (Y j).room a * (Lifetime.turns * (29 * 2 ^ 77)) := by
    rw [Nat.mul_assoc, Nat.mul_assoc]; refine Nat.mul_le_mul_left _ ?_
    have b : 2 * At.strand (2 ^ 48) At.size ≤ Lifetime.turns * (1800 * 2 ^ 53) := by
      have z : At.size ≤ Lifetime.turns * (10 * 2 ^ 53) := by omega
      unfold At.strand; generalize At.size = S at z; clear * - z least; generalize Lifetime.turns = T at *; zify at z least ⊢; linarith
    have c : (Y j).room a * 2 ≤ 2 ^ 17 := by clear * - v copies; generalize (Y j).room a = r at *; omega
    refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul c b)).trans ?_
    generalize Lifetime.turns = t; zify; linarith [Nat.cast_nonneg (α := ℤ) t]
  simp only [meetError]; grw [w]
  in_reals; linarith
end Roots
end FlashProve.Compiler.Yards
