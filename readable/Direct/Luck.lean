-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Luck at fresh coins, and sums over arrays, on plain values. -/
import Direct.Expression
import Direct.Runs
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
variable {n : ℕ}

/-! ## Luck -/
theorem Pr_imp {counts} {E : Raw → Prop} {p : Prop} {q} (h : ¬ p → Pr counts E ≤ q) : Pr counts (fun raw => ¬ (E raw → p)) ≤ q :=
  (Pr_mono fun _ => Classical.not_imp.1).trans (Pr_unless h)
theorem luck_both {counts} {E E' : Raw → Prop} {a b} (h : Pr counts (¬ E ·) ≤ up a) (h' : Pr counts (¬ E' ·) ≤ up b) :
    Pr counts (fun raw => ¬ (E raw ∧ E' raw)) ≤ up (a + b) :=
  (Pr_mono fun _ => not_and_or.1).trans ((Pr_or _ _).trans ((add_le_add h h').trans (up_add a b).ge))
theorem luck_sure {counts q} : Pr counts (fun _ => ¬ True) ≤ q := (Pr_mono fun _ h => h trivial).trans (Pr_false.trans_le zero_le)
/-- A polynomial in the coins of one run. -/
theorem luck_deg {d} {f : (Fin n → F) → F} (h : Deg d f) (few : n ≤ 2 ^ 60) :
    Pr [n] (fun raw => ¬ (f (fun i => coinOf prime (raw 0 i)) = 0 → ∀ x, f x = 0)) ≤ up (degreeRisk d) := Pr_imp fun no =>
  let ⟨_, hx⟩ := not_forall.1 no
  law_deg (counts := [n]) (fun i : Fin n => (0, i)) (fun _ _ e => Fin.ext (Prod.ext_iff.1 e).2) (·.2) (by simpa using few) h hx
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
    simp only [m, dif_pos, CoinV.entry, Function.comp]; split
    · rw [show i = 0 by omega]
    · rfl
theorem luck_roots {p} [Big p] (g : Polynomial (ZMod p)) (h : g.natDegree ≤ n) :
    Pr [1] (fun raw => ¬ (g.eval (coinOf p (raw 0 0)) = 0 → g = 0)) ≤ up (slack * n / p) := by
  refine Pr_imp fun no => (law_row 0 1 le_rfl (by simp) (fun x : Fin 1 → ZMod p => g.eval (x 0) = 0) (β := n / p) ?_).trans (up_mono ?_)
  · rw [pow_one, div_mul_cancel₀ _ (by exact_mod_cast (Big.prime (p := p)).ne_zero)]
    refine Nat.cast_le.2 (le_trans (card_le_card_of_injOn (t := g.roots.toFinset) (· 0) (fun x m => by simpa [no] using m)
      fun _ _ _ _ e => funext fun i => Subsingleton.elim 0 i ▸ e) ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' g).trans h)))
  · rw [mul_div_assoc]
theorem luck_degree (g : Polynomial F) (h : g.natDegree ≤ n) : Pr [1] (fun raw => ¬ (g.eval (coinOf prime (raw 0 0)) = 0 → g = 0)) ≤ up (degreeRisk n) :=
  luck_roots g h
theorem degreeRisk_add (a b : ℕ) : degreeRisk (a + b) = degreeRisk a + degreeRisk b := by simp [degreeRisk, mul_add, add_div]
theorem degreeRisk_mono {a b : ℕ} (h : a ≤ b) : degreeRisk a ≤ degreeRisk b := by unfold degreeRisk; gcongr
/-- The values are those of the strings. -/
def CoinV.Drawn (k : CoinV) : Prop := k.val = coinOf prime ∘ k.raw
theorem CoinV.Drawn.ne {k : CoinV} (h : k.Drawn) (i) : k.val i ≠ 0 ∧ k.val i ≠ 1 := h ▸ coinOf_ne _
theorem CoinV.entry_lt {k : CoinV} {i} (h : i < k.size) : k i = k.val i := by
  rw [entry]; split
  · rw [show i = 0 by omega]
  · rfl
theorem inverse_coin {c : F} (h : c ≠ 0) : c ^ (prime - 2) * c = 1 := by
  rw [← pow_succ]; exact ZMod.pow_card_sub_one_eq_one h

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

variable {R : Type} [CommRing R]
/-! ## Arrays -/
@[simp] theorem onFirst_cons {ι α : Type} [OfNat α 0] (f : ι → List ι → α) (i l) : onFirst f (i :: l) = f i l := rfl
@[simp] theorem onNone_nil {ι α : Type} [OfNat α 0] (e : α) : onNone e ([] : List ι) = e := rfl
@[simp] theorem tops_nil : Readable.tops [] = [] := rfl
@[simp] theorem tops_cons (n ns) : Readable.tops (n :: ns) = (n - 1) :: Readable.tops ns := rfl
@[simp] theorem overAll_nil (f : List ℕ → R) : overAll [] f = f [] := rfl
@[simp] theorem overAll_cons (n ns) (f : List ℕ → R) : overAll (n :: ns) f = ∑ i ∈ range n, overAll ns fun is => f (i :: is) := rfl
/-- An index of an array with these sizes. -/
abbrev InBox (l shape : List ℕ) : Prop := List.Forall₂ (· < ·) l shape
theorem InBox.in {l shape} (h : InBox l shape) : In l (Readable.tops shape) :=
  List.forall₂_map_right_iff.2 (h.imp fun _ _ a => Nat.le_sub_one_of_lt a)
theorem clip_inside {l shape} {x : List ℕ → R} (h : InBox l shape) : clip (Readable.tops shape) x l = x l := if_pos h.in
@[simp] theorem clip_nil (x : List ℕ → R) : clip [] x [] = x [] := if_pos .nil
/-- One index at a time; simp finds i < n among its hypotheses. -/
@[simp] theorem clip_cons {i ns l} {x : List ℕ → R} (h : i < n) : clip ((n - 1) :: ns) x (i :: l) = clip ns (fun l => x (i :: l)) l := by
  simp [clip, Nat.le_sub_one_of_lt h]
theorem clip_cons_le {i ns l} {x : List ℕ → R} (h : i ≤ n) : clip (n :: ns) x (i :: l) = clip ns (fun l => x (i :: l)) l := by simp [clip, h]
theorem overAll_congr {ns} {f g : List ℕ → R} (h : ∀ l, InBox l ns → f l = g l) : overAll ns f = overAll ns g := by
  induction ns generalizing f g with
  | nil => exact h _ .nil
  | cons n ns ih => exact sum_congr rfl fun i m => ih fun l a => h _ (.cons (mem_range.1 m) a)
theorem overAll_add (ns) (f g : List ℕ → R) : overAll ns (fun l => f l + g l) = overAll ns f + overAll ns g := by
  induction ns generalizing f g <;> simp [sum_add_distrib, *]
theorem overAll_mul (ns) (c : R) (f : List ℕ → R) : overAll ns (fun l => c * f l) = c * overAll ns f := by
  induction ns generalizing f <;> simp [mul_sum, *]
@[simp] theorem overAll_zero (ns) : overAll ns (fun _ => (0 : R)) = 0 := by induction ns <;> simp [*]
theorem overAll_append (ns ms) (f : List ℕ → R) : overAll (ns ++ ms) f = overAll ns fun l => overAll ms fun l' => f (l ++ l') := by
  induction ns generalizing f <;> simp [*]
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
/-- Sums against a tie with an offset, and over two digits. -/
theorem sum_shift (first a : ℕ) (f : ℕ → R) : ∑ i ∈ range n, (if a = first + i then 1 else 0) * f i =
    if first ≤ a ∧ a < first + n then f (a - first) else 0 := by
  split
  · rw [sum_eq_single (a - first) (fun b _ ne => by rw [if_neg (by omega), zero_mul]) (by simp; omega), if_pos (by omega), one_mul]
  · exact sum_eq_zero fun i m => by rw [if_neg (by have := mem_range.1 m; omega), zero_mul]
theorem sum_tied {a : ℕ} (h : a < n) (f : ℕ → R) : ∑ i ∈ range n, (if i = a then 1 else 0) * f i = f a := by simp [h]
theorem sum_split {m a : ℕ} (h : a < m * n) (f : ℕ → ℕ → R) :
    ∑ i ∈ range m, ∑ j ∈ range n, (if a = n * i + j then 1 else 0) * f i j = f (a / n) (a % n) := by
  have pos : 0 < n := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)
  rw [sum_congr rfl fun i _ => sum_congr rfl (g := fun j => (if a = n * i + j then 1 else 0) * f ((n * i + j) / n) ((n * i + j) % n)) fun j m => by
    rw [Nat.mul_add_div pos, Nat.mul_add_mod, Nat.div_eq_of_lt (mem_range.1 m), Nat.mod_eq_of_lt (mem_range.1 m), add_zero],
    ← sum_range_mul fun e => (if a = e then 1 else 0) * f (e / n) (e % n)]
  simp [h]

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
elab "linear_split" : tactic => withMainContext do
  let .lam n t (.app w a) k := (← instantiateMVars (← getMainTarget)).consumeMData.appArg! | throwError "no composition"
  if w.hasLooseBVars || a == .bvar 0 then throwError "no composition"
  evalTactic (← `(tactic| refine Lin.comp (w := $(← Term.exprToSyntax w)) (h := $(← Term.exprToSyntax (.lam n t a k))) ?_ ?_))
syntax "linear_known" : tactic
syntax "linear_form" : tactic
/-- Proves that a form is linear, from its build and from hypotheses on its parts. Definitions are to be unfolded first. -/
macro "linear" : tactic => `(tactic| first | linear_form | (refine Lin.pi fun _ => ?_; linear_form))
macro_rules | `(tactic| linear_known) => `(tactic| first
  | exact Lin.id | solve_by_elim (maxDepth := 2) -constructor -symm -exfalso
  | (linear_split; (focus solve_by_elim (maxDepth := 2) -constructor -symm -exfalso); linear))
macro_rules | `(tactic| linear_form) => `(tactic| (intros; try dsimp only) <;> with_reducible first
  | exact Lin.zero
  | (refine Lin.left _ ?_; linear_form) | (refine Lin.right _ ?_; linear_form) | (refine Lin.add ?_ ?_ <;> linear_form)
  | (refine Lin.sub ?_ ?_ <;> linear_form) | (refine Lin.neg ?_; linear_form) | (refine Lin.sum ?_; linear_form)
  | (refine Lin.overAll ?_; linear_form) | (refine Lin.listSum ?_; linear_form) | (refine Lin.ite ?_ ?_ <;> linear_form)
  | (refine Lin.at _ ?_; linear_known) | linear_known)
example (x : SecretV) (h : Lin x.entry) (c : ℕ → F) (b : (ℕ → F) → F) (hb : Lin b) : IsLinearMap F fun y => (fun v : Values =>
  -∑ i ∈ range n, ∑ j ∈ range n, c i * c j * v [i, j] * c i + overAll [n] (fun l => c 0 * v l) + b fun i => v [i]) (x.entry y) := by linear
end Readable.Direct
