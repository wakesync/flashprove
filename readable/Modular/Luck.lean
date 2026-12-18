-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Luck at fresh coins, and sums over arrays, on plain values. -/
import Modular.Expression
import Direct.Luck
import KL.PrimeLaw
noncomputable section
open scoped Classical
namespace Readable.Direct.Mod
open KL Finset
variable [Setting] {n : ℕ}

/-! ## Luck -/
/-- Risks count eightfold, and coins have 125 bits. -/
def up (q : ℚ≥0) : ENNReal := KL.up (8 * q)
theorem up_add (a b) : up (a + b) = up a + up b := by rw [up, mul_add, KL.up_add]; rfl
theorem up_mono {a b} (h : a ≤ b) : up a ≤ up b := KL.up_mono (by gcongr)
theorem late_risk : KL.up (n / 2 ^ 125) ≤ up (degreeRisk n) := KL.up_mono <| by
  rw [degreeRisk, mul_comm slack, mul_div_assoc, mul_left_comm, div_eq_mul_inv]; gcongr; decide +kernel
def coinOf (_ a : ℕ) : F := lateCoin a
theorem luck_both {counts} {E E' : Raw → Prop} {a b} (h : Pr counts (¬ E ·) ≤ up a) (h' : Pr counts (¬ E' ·) ≤ up b) :
    Pr counts (fun raw => ¬ (E raw ∧ E' raw)) ≤ up (a + b) :=
  (Pr_mono fun _ => not_and_or.1).trans ((Pr_or _ _).trans ((add_le_add h h').trans (up_add a b).ge))
section
variable [Large]
/-- A polynomial in the coins of one run. -/
theorem luck_deg {d} {f : (Fin n → F) → F} (h : Deg d f) (few : n ≤ 2 ^ 60) :
    Pr [n] (fun raw => ¬ (f (fun i => coinOf prime (raw 0 i)) = 0 → ∀ x, f x = 0)) ≤ up (degreeRisk d) := Pr_imp fun no =>
  let ⟨x, hx⟩ := not_forall.1 no; let ⟨P, le, e⟩ := h; have := Fact.mk Large.large.1
  (Pr_mono fun _ => (e _).symm.trans).trans ((law_late_deg (counts := [n]) Large.large.2 (fun i : Fin n => (0, i)) (fun _ _ e => Fin.ext (Prod.ext_iff.1 e).2)
    (·.2) (by rintro rfl; exact hx (e x)) le).trans late_risk)
/-- Batching: constraints that were fixed before enter under fresh coins. J numbers claims that are to hold together. -/
theorem luck_linear {J : Type} (c : J → F) (a : J → ℕ → F) (few : n ≤ 2 ^ 60) : Pr [n] (fun raw => let k : CoinV := { size := n, raw := raw 0 }
    ¬ ((∀ j, c j + ∑ i ∈ range n, k i * a j i = 0) → ∀ j, c j = 0 ∧ ∀ i < n, a j i = 0)) ≤ up (degreeRisk 1) := by
  refine Pr_imp fun no => ?_
  obtain ⟨j, no⟩ := not_forall.1 no
  have d : Deg 1 fun x : Fin n → F => c j + ∑ i ∈ range n, (if h : i < n then x ⟨i, h⟩ else 0) * a j i :=
    (Deg.const _).add (Deg.sum (fun i => Deg.mul (d' := 0) (by split; exacts [.var _, .const _]) (.const _)) n)
  refine le_trans (Pr_mono fun raw h => ?_) (luck_deg d few)
  refine fun g => no ?_
  have g := g ((congrArg _ (sum_congr rfl fun i m => ?_)).trans (h j))
  · have z : c j = 0 := by simpa using g 0
    refine ⟨z, fun i m => ?_⟩
    have := g (Pi.single ⟨i, m⟩ 1)
    rw [z, zero_add, sum_eq_single i (fun b hb ne => by simp [mem_range.1 hb, ne]) (by simp [m])] at this
    simpa [m] using this
  · have m := mem_range.1 m
    simp only [m, dif_pos, CoinV.entry, coinOf]; split
    · simp [show i = 0 by omega, *]
    · simp [m]
theorem luck_degree (g : Polynomial F) (h : g.natDegree ≤ n) : Pr [1] (fun raw => ¬ (g.eval (coinOf prime (raw 0 0)) = 0 → g = 0)) ≤ up (degreeRisk n) :=
  Pr_imp fun no => have := Fact.mk Large.large.1
  (Pr_mono fun _ e => by simpa [coinOf] using e).trans ((law_late_deg (counts := [1]) (f := g.toMvPolynomial (0 : Fin 1)) Large.large.2 (fun _ => (0, 0))
    (fun _ _ _ => Subsingleton.elim ..) (by simp) (fun e => no (Polynomial.toMvPolynomial_injective 0 (e.trans (map_zero _).symm))) (by
      rw [Polynomial.toMvPolynomial, Polynomial.aeval_eq_sum_range]
      exact MvPolynomial.totalDegree_finsetSum_le fun i m => (MvPolynomial.totalDegree_smul_le ..).trans (by simp at m ⊢; omega))).trans late_risk)
end
/-- The values are those of the strings. -/
def CoinV.Drawn (k : CoinV) : Prop := k.val = fun i => if i < k.size then (lateCoin (k.raw i) : F) else 0
theorem CoinV.Drawn.ne [Large] {k : CoinV} (h : k.Drawn) {i} (lt : i < k.size) : k.val i ≠ 0 := by
  have := Large.large.2
  rw [h]; simp only [lt, if_true, Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by unfold lateCoin; omega) (by unfold lateCoin; omega)
theorem CoinV.entry_lt {k : CoinV} {i} (h : i < k.size) : k i = k.val i := by
  rw [entry]; split
  · rw [show i = 0 by omega]
  · rfl
/-! ## eq -/
def eqF : List F → ℕ → F
  | [], _ => 1
  | x :: r, i => (if i % 2 = 1 then x else 1 - x) * eqF r (i / 2)
theorem eqAtV_eqF (r : List CoinV) (i : ℕ) : eqAtV r i = eqF (r.map (·.val 0)) i := by
  induction r generalizing i with
  | nil => rfl
  | cons k r ih => simp [eqF, ← ih, eqAtV, List.mapIdx_cons, pow_succ', Nat.div_div_eq_div_mul]
@[simp] theorem eqAtV_nil (i) : eqAtV [] i = 1 := rfl
theorem eqAtV_cons (k r i) : eqAtV (k :: r) i = (if i % 2 = 1 then k.val 0 else 1 - k.val 0) * eqAtV r (i / 2) := by simp [eqAtV_eqF, eqF]
theorem eqF_append (r r' : List F) (i) : eqF (r ++ r') i = eqF r i * eqF r' (i / 2 ^ r.length) := by
  induction r generalizing i <;> simp [eqF, pow_succ', Nat.div_div_eq_div_mul, mul_assoc, *]
theorem eqF_mod (r : List F) (a i) : eqF r (2 ^ r.length * a + i) = eqF r i := by
  induction r generalizing i with
  | nil => rfl
  | cons x r ih => simp [eqF, pow_succ', mul_assoc, Nat.mul_add_div, ih]
/-- An index in two digits. -/
theorem eqAtV_append {r r' : List CoinV} {low} (high) (h : low < 2 ^ r.length) :
    eqAtV (r ++ r') (2 ^ r.length * high + low) = eqAtV r low * eqAtV r' high := by
  have := eqF_mod (r.map (·.val 0)) high low
  simp only [List.length_map] at this
  simp [eqAtV_eqF, eqF_append, this, Nat.mul_add_div, Nat.div_eq_of_lt h]
/-- The bits of i. -/
def cornerOf : ℕ → ℕ → List F
  | 0, _ => []
  | n + 1, i => (if i % 2 = 1 then 1 else 0) :: cornerOf n (i / 2)
@[simp] theorem length_corner (n i) : (cornerOf n i).length = n := by induction n generalizing i <;> simp [cornerOf, *]
theorem eqF_corner {i j} (hi : i < 2 ^ n) (hj : j < 2 ^ n) : eqF (cornerOf n i) j = if j = i then 1 else 0 := by
  induction n generalizing i j with
  | zero => simp_all [eqF, cornerOf]
  | succ n ih =>
    rw [cornerOf, eqF, ih (by omega) (by omega)]
    split_ifs <;> first | omega | simp
/-- Of degree at most 1 in each coordinate. -/
def Multilinear (g : List F → F) : Prop := ∀ p t, ∃ a b, ∀ x, g (p ++ x :: t) = a + x * b
theorem multilinear_eq (m) (c : F) (a : ℕ → F) : Multilinear fun r => c + ∑ i ∈ range m, eqF r i * a i := fun p t => by
  refine ⟨c + ∑ i ∈ range m, eqF (p ++ 0 :: t) i * a i, ∑ i ∈ range m, (eqF (p ++ 1 :: t) i - eqF (p ++ 0 :: t) i) * a i, fun x => ?_⟩
  simp only [add_assoc, mul_sum, ← sum_add_distrib, eqF_append, eqF]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  split <;> ring
theorem sum_corner {m i} (a : ℕ → F) (fit : m ≤ 2 ^ n) (hi : i < m) : ∑ j ∈ range m, eqF (cornerOf n i) j * a j = a i := by
  rw [sum_congr rfl fun j hj => by rw [eqF_corner (by omega) (by have := mem_range.1 hj; omega)]]; simp [hi]

theorem overAll_same (ns) (l) (f : Values) : overAll ns (fun i => f i * V.sameAll i l) = if InBox l ns then f l else 0 := by
  induction ns generalizing f l with
  | nil => cases l <;> simp [V.sameAll]
  | cons n ns ih =>
    cases l with
    | nil => simp [V.sameAll]
    | cons j l =>
      have this (i : ℕ) : overAll ns (fun is => f (i :: is) * V.sameAll (i :: is) (j :: l)) = if i = j then if InBox l ns then f (j :: l) else 0 else 0 := by
        split
        · subst j; rw [← ih l fun is => f (i :: is)]; simp [V.sameAll]
        · simp [V.sameAll, *]
      simp [this, ite_and]
/-! ## Linear forms -/
section
variable {M N : Type} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N] {f g : M → F} {α : Type}
abbrev Lin (f : M → N) : Prop := IsLinearMap F f
theorem Lin.id : Lin fun y : M => y := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem Lin.zero : Lin fun _ : M => (0 : N) := ⟨by simp, by simp⟩
theorem Lin.at {h : M → α → F} (l) (a : Lin h) : Lin fun y => h y l := ⟨fun x y => congrFun (a.1 x y) l, fun c x => congrFun (a.2 c x) l⟩
theorem Lin.pi {h : M → α → F} (a : ∀ l, Lin fun y => h y l) : Lin h := ⟨fun x y => funext fun l => (a l).1 x y, fun c x => funext fun l => (a l).2 c x⟩
theorem Lin.comp {K} [AddCommGroup K] [Module F K] {w : N → K} {h : M → N} (a : Lin w) (b : Lin h) : Lin fun y => w (h y) :=
  ⟨fun x y => by rw [b.1, a.1], fun c x => by rw [b.2, a.2]⟩
theorem Lin.add (a : Lin f) (b : Lin g) : Lin fun y => f y + g y :=
  ⟨fun x y => by rw [a.1, b.1]; ring, fun c x => by rw [a.2, b.2, smul_add]⟩
theorem Lin.neg (a : Lin f) : Lin fun y => -f y := ⟨fun x y => by rw [a.1]; ring, fun c x => by rw [a.2, smul_neg]⟩
theorem Lin.sub (a : Lin f) (b : Lin g) : Lin fun y => f y - g y := by simpa only [sub_eq_add_neg] using a.add b.neg
theorem Lin.left (c : F) (a : Lin f) : Lin fun y => c * f y :=
  ⟨fun x y => by rw [a.1]; ring, fun c x => by rw [a.2]; simp only [smul_eq_mul]; ring⟩
theorem Lin.right (c : F) (a : Lin f) : Lin fun y => f y * c := by simpa only [mul_comm] using a.left c
theorem Lin.ite {c : Prop} [Decidable c] (a : Lin f) (b : Lin g) : Lin fun y => if c then f y else g y := by split <;> assumption
theorem Lin.sum {s : Finset α} {f : α → M → F} (a : ∀ i ∈ s, Lin (f i)) : Lin fun y => ∑ i ∈ s, f i y :=
  ⟨fun x y => by rw [← sum_add_distrib]; exact sum_congr rfl fun i m => (a i m).1 x y,
    fun c x => by rw [smul_sum]; exact sum_congr rfl fun i m => (a i m).2 c x⟩
theorem Lin.listSum {l : List α} {f : α → M → F} (a : ∀ i ∈ l, Lin (f i)) : Lin fun y => (l.map (f · y)).sum := by
  induction l with
  | nil => exact .zero
  | cons i l ih => exact (a i (by simp)).add (ih fun j m => a j (by simp [m]))
theorem Lin.overAll {ns} {f : List ℕ → M → F} (a : ∀ l, Lin (f l)) : Lin fun y => overAll ns (f · y) := by
  induction ns generalizing f with
  | nil => exact a []
  | cons n ns ih => exact .sum fun i _ => ih fun l => a _
theorem Lin.map_overAll {w : Values → F} (a : Lin w) (ns) (c : Values) (v : List ℕ → Values) :
    w (fun l => Direct.overAll ns fun i => c i * v i l) = Direct.overAll ns fun i => w (v i) * c i := by
  induction ns generalizing c v with
  | nil => exact (a.2 (c []) (v [])).trans (mul_comm ..)
  | cons n ns ih =>
    simp only [overAll_cons, ← ih]
    exact (congrArg w (funext fun l => by rw [Finset.sum_apply])).trans
      (map_sum (a.mk' w) (fun j l => Direct.overAll ns fun i => c (j :: i) * v (j :: i) l) _)
end
open Lean Elab Tactic in
elab "linear_splitM" : tactic => withMainContext do
  let .lam n t (.app w a) k := (← instantiateMVars (← getMainTarget)).consumeMData.appArg! | throwError "no composition"
  if w.hasLooseBVars || a == .bvar 0 then throwError "no composition"
  evalTactic (← `(tactic| refine Lin.comp (w := $(← Term.exprToSyntax w)) (h := $(← Term.exprToSyntax (.lam n t a k))) ?_ ?_))
syntax "linear_knownM" : tactic
syntax "linear_formM" : tactic
/-- Proves that a form is linearM, from its build and from hypotheses on its parts. Definitions are to be unfolded first. -/
macro "linearM" : tactic => `(tactic| first | linear_formM | (refine Lin.pi fun _ => ?_; linear_formM))
macro_rules | `(tactic| linear_knownM) => `(tactic| first
  | exact Lin.id | solve_by_elim (maxDepth := 2) -constructor -symm -exfalso
  | (linear_splitM; (focus solve_by_elim (maxDepth := 2) -constructor -symm -exfalso); linearM))
macro_rules | `(tactic| linear_formM) => `(tactic| (intros; try dsimp only) <;> with_reducible first
  | exact Lin.zero
  | (refine Lin.left _ ?_; linear_formM) | (refine Lin.right _ ?_; linear_formM) | (refine Lin.add ?_ ?_ <;> linear_formM)
  | (refine Lin.sub ?_ ?_ <;> linear_formM) | (refine Lin.neg ?_; linear_formM) | (refine Lin.sum ?_; linear_formM)
  | (refine Lin.overAll ?_; linear_formM) | (refine Lin.listSum ?_; linear_formM) | (refine Lin.ite ?_ ?_ <;> linear_formM)
  | (refine Lin.at _ ?_; linear_knownM) | linear_knownM)
end Readable.Direct.Mod
