-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysKit.lean: number formats whose parts read their own block's inputs alone, and the two ends in integers. -/
import Mathlib
import Language.SafeguardMeaning
import Language.Statement
namespace KL.Says
open Finset StatementLanguage
instance : ScoreArithmetic ℚ := ⟨0, (· + ·), fun n x => n * x, fun x y => decide (x ≤ y), (↑)⟩
/-- A probe is a row of integers. -/
abbrev Meant := Meaning (ℕ → ℤ) ℚ
structure Rules where
  (Numbers Stream Input Branch : Type)
  supports : Architecture → Bool
  embed : Architecture → Numbers → (token : ℕ) → Stream
  enter : Architecture → Numbers → Site → Block → Stream → Input
  part : Architecture → Numbers → Site → ℕ → Operation → (ℕ → Input) → (position : ℕ) → Branch
  leave : Architecture → Numbers → Site → Block → Input → List Branch → Stream
  raises : Architecture → Numbers → Site → Input → (left : Stream) → Bool
  /-- Further saturations, which may go by the position. -/
  halves : Architecture → Numbers → Site → Block → (position : ℕ) → Input → (left : Stream) → Bool := fun _ _ _ _ _ _ _ => false
  finish : Architecture → Numbers → Stream → Input
  logit : Architecture → Numbers → Input → ℕ → ℚ
  probed : Input → ℕ → ℚ
  marked : Numbers → ℕ → Bool
namespace Rules
variable (R : Rules) (a : Architecture) (N : R.Numbers)
@[reducible] def format : NumberFormat :=
  { R with
    Probe := ℕ → ℤ, Score := ℚ, embed a N token _ := R.embed a N token, part a N site k p n _ x := .of n (R.part a N site k p.operation x.get)
    raises a N site b t x y := (R.raises a N site x (R.leave a N site b x y) || R.halves a N site b t x (R.leave a N site b x y), false), finish a N s := (R.finish a N s, false), probe a x p := ∑ c ∈ range a.width, R.probed x c * p c }
def meaning : Meant := R.format.meaning a N

/-! ## The interpreter without tables -/
def block (site : Site) (b : Block) (s : ℕ → R.Stream × Bool) (t : ℕ) : R.Stream × Bool :=
  let x i := R.enter a N site b (s i).1; let left := R.leave a N site b (x t) (b.parts.zipIdx.map fun q => R.part a N site q.2 q.1.operation x t)
  (left, (s t).2 || (R.raises a N site (x t) left || R.halves a N site b t (x t) left))
def before (tokens : List ℕ) : ℕ → ℕ → R.Stream × Bool
  | 0 => fun t => (R.embed a N (tokens.getD t 0), false)
  | l + 1 => (a.layers.getD l []).zipIdx.foldl (fun s q => R.block a N ⟨l, q.2⟩ q.1 s) (before tokens l)
def Shows (z : R.format.State) (s : ℕ → R.Stream × Bool) : Prop := z.stream.get = (s · |>.1) ∧ z.always.get = (s · |>.2) ∧ z.ifUsed.get = fun _ => false
variable {R a N} {n : ℕ} {tokens : List ℕ}
theorem shows (l) : R.Shows (R.format.stateBefore a N n tokens l) (R.before a N tokens l) := by
  induction l with
  | zero => exact ⟨Table.get_of .., Table.get_of .., Table.get_of ..⟩
  | succ l ih =>
    rw [NumberFormat.stateBefore, before, NumberFormat.runLayer]
    generalize (a.layers.getD l []).zipIdx = q, R.format.stateBefore a N n tokens l = z, R.before a N tokens l = s at ih ⊢
    induction q generalizing z s with
    | nil => exact ih
    | cons x q more => exact more _ _ (by simp [Shows, NumberFormat.runBlock, block, ih.1, ih.2.1, ih.2.2, Function.comp_def])
theorem kept {l site} (q : List (Block × ℕ)) (h : ∀ x ∈ q, site ≠ ⟨l, x.2⟩) (z : R.format.State) : (q.foldl (fun z (b, k) => R.format.runBlock a N n ⟨l, k⟩ b z) z).inputs site = z.inputs site := by
  induction q generalizing z with
  | nil => rfl
  | cons x q more => rw [List.foldl_cons, more fun y m => h y (.tail _ m)]; exact if_neg (h x (.head _))
theorem input {l b rest m} (h : a.layers.getD l [] = b :: rest) (lt : l < m) :
    ((R.format.stateBefore a N n tokens m).inputs ⟨l, 0⟩).map (·.get) = some fun t => R.enter a N ⟨l, 0⟩ b (R.before a N tokens l t).1 := by
  induction m, lt using Nat.le_induction with
  | base =>
    rw [NumberFormat.stateBefore, NumberFormat.runLayer, h, List.zipIdx_cons, List.foldl_cons, kept _ fun x m e => by have := (List.mem_zipIdx m).1; have := (Site.mk.inj e).2; omega]
    simp [NumberFormat.runBlock, (shows l).1]
  | succ m lt ih => rw [NumberFormat.stateBefore, NumberFormat.runLayer, kept _ fun x _ e => by have := (Site.mk.inj e).1; omega, ih]
end Rules

/-- Row i of those that a probe may read: the layers' inputs, then the head's. -/
def tap (layers i : ℕ) : Tap := if i < layers then .layer i else .output
/-- At the last token of each text the meaning has these logits, rows and caps. -/
structure Agrees (m : Meant) (width : ℕ) (logits : List ℕ → ℕ → ℤ) (seen : List ℕ → ℕ → ℕ → ℚ) (Capped : List ℕ → Prop) : Prop where
  logit : ∀ l v, m.logit l (l.length - 1) v = logits l v
  probe : ∀ l, ∀ i ≤ m.layers, ∀ p, m.probe l (tap m.layers i) (l.length - 1) p = some (∑ c ∈ range width, seen l i c * p c)
  flagged : ∀ l u, m.flagged l (l.length - 1) u ↔ Capped l
theorem Rules.agrees {R : Rules} {a N logits seen Capped} (first : ℕ → Block) (h : ∀ i < a.layers.length, ∃ rest, a.layers.getD i [] = first i :: rest)
    (k : ∀ l, let s i := R.before a N l i (l.length - 1); let n := a.layers.length; let last := R.finish a N (s n).1
      (∀ v, R.logit a N last v = logits l v) ∧ (∀ i < n, R.probed (R.enter a N ⟨i, 0⟩ (first i) (s i).1) = seen l i) ∧ R.probed last = seen l n ∧ ((s n).2 ↔ Capped l)) : Agrees (R.meaning a N) a.width logits seen Capped := by
  have s (l : List ℕ) := Rules.shows (R := R) (a := a) (N := N) (n := l.length) (tokens := l) a.layers.length
  refine ⟨fun l v => ?_, fun l i hi p => ?_, fun l u => ?_⟩
  · simp only [meaning, NumberFormat.meaning, NumberFormat.lastState, (s l).1, (k l).1]
  · replace hi : i ≤ a.layers.length := hi
    rcases hi.lt_or_eq with lt | rfl
    · obtain ⟨_, e⟩ := h i lt; obtain ⟨x, e, f⟩ := Option.map_eq_some_iff.1 (Rules.input (R := R) (N := N) (n := l.length) (tokens := l) e lt)
      simp only [meaning, NumberFormat.meaning, NumberFormat.lastState, tap, if_pos lt, e, f, Option.map_some, (k l).2.1 i lt]
    · simp only [meaning, NumberFormat.meaning, NumberFormat.lastState, tap, lt_irrefl, if_false, (s l).1, (k l).2.2.1]
  · simp [meaning, NumberFormat.meaning, NumberFormat.lastState, (s l).2.1, (s l).2.2, (k l).2.2.2]

/-- A logit leaves out low bits. A token that can't be answered loses 2 ^ drop. -/
structure Ends where
  (embedding head : ℕ → ℕ → ℤ)
  unused : ℕ → ℤ
  (low drop : ℕ)
  gain : ℤ
def Ends.loss (E : Ends) (a : Architecture) (v : ℕ) : ℤ := match a.answerable with
  | .all => 0 | .below n => if n ≤ v ∧ v < a.vocabulary then 2 ^ E.drop else 0 | .marked => 2 ^ E.drop * E.unused v
def Ends.logit (E : Ends) (a : Architecture) (inputs : ℕ) (x : ℕ → ℤ) (v : ℕ) : ℚ := (((if a.logitGain = .one then 1 else E.gain) * ∑ c ∈ range inputs, x c * E.head v c - E.loss a v) / 2 ^ E.low : ℤ)
def Ends.Lawful (E : Ends) (a : Architecture) : Prop := a.answerable = .marked → ∀ v < a.vocabulary, E.unused v = 0 ∨ E.unused v = 1
theorem split {α} [AddCommMonoid α] (a b : ℕ) (f : ℕ → ℕ → α) : ∑ n ∈ range (a * b), f (n / b) (n % b) = ∑ i ∈ range a, ∑ j ∈ range b, f i j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    exact congrArg _ (sum_congr rfl fun j m => by have := mem_range.1 m; rw [mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]; rfl)
theorem layer_at {α} {n i} {f : ℕ → List α} (h : i < n) : ((List.range n).map f).getD i [] = f i := by simp [h]
end KL.Says
