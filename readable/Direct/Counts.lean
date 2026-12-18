-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the counts of a run say of its steps and tosses. -/
import Direct.Tidy
import Protocol.ForProofs.Budgets
namespace Readable
open KL List
open scoped NNRat
def Step.counts (x : Step) : Counts := Counts.after {} 0 x
def Step.counted : Step → Bool | .define .. => false | _ => true
def Toss.strings (t : Toss) : ℕ := (t.runs.toList.map (·.1)).sum
def Toss.risk (t : Toss) : ℚ≥0 := t.risks.toList.sum
def tot (l : List Step) (f : Counts → ℕ) : ℕ := (l.map (f ·.counts)).sum
/-- A toss may have spare strings that aren't counted. -/
structure Tallied (c : Counts) (l : List Step) (ts : List Toss) (spare : ℕ) : Prop where
  said : tot l (·.moves) = c.moves ∧ tot l (·.asks) = c.asks ∧ tot l (·.first) = c.first ∧ tot l (·.second) = c.second
  effort : tot l (·.effort) + (ts.map fun t => 2 ^ (t.work + 9)).sum = c.effort + 512 * draws l
  strings : (ts.map (·.strings)).sum ≤ c.strings + spare
  risks : ∀ t ∈ ts, t.risk + 1 / 2 ^ 160 ≤ 2 ^ t.work / 2 ^ 128
  spent : (ts.map fun t => t.risk / 2 ^ t.work).sum * 2 ^ 200 ≤ (c.spent : ℚ≥0)
def Program.Counted (P : Program) : Prop := Tallied P.counts P.steps P.tosses P.tosses.length
variable {c : Counts} {l m : List Step} {ts : List Toss} {x : Step} {f : Counts → ℕ} {s : ℕ}
@[simp] theorem tot_nil : tot [] f = 0 := rfl
@[simp] theorem tot_cons : tot (x :: l) f = f x.counts + tot l f := rfl
@[simp] theorem tot_append : tot (l ++ m) f = tot l f + tot m f := by simp [tot]
theorem Tallied.start : Tallied {} [] [] 0 := ⟨by simp, rfl, le_rfl, nofun, by simp⟩
theorem Tallied.emit (h : Tallied c l ts s) (nd : x.isDraw = false) : Tallied (c.after 0 x) (l ++ [x]) ts s := by
  obtain ⟨a, b, d, e, g⟩ := h
  cases x <;> cases nd <;> exact ⟨by simp [a, Step.counts, Counts.after], by simp [draws, Step.isDraw, Step.counts, Counts.after] at b ⊢; omega, d, e, g⟩
theorem Tallied.draw {work} (h : Tallied c l ts s) : Tallied (c.after work .draw) (l ++ [.draw]) (ts ++ [{ work := work }]) s := by
  obtain ⟨a, b, d, e, g⟩ := h
  refine ⟨by simp [a, Step.counts, Counts.after], by simp [draws, Step.isDraw, Step.counts, Counts.after] at b ⊢; omega, by simpa [Toss.strings, Counts.after] using d,
    forall_mem_append.2 ⟨e, forall_mem_singleton.2 ?_⟩, by simpa [Toss.risk, Counts.after] using g⟩
  rw [show Toss.risk _ = 0 from rfl, zero_add]; exact div_le_div₀ zero_le (one_le_pow₀ one_le_two) (by positivity) (by norm_num)
theorem Tallied.run {t : Toss} {n use risk} (h : Tallied c l (ts ++ [t]) s) (few : t.risk + risk + 1 / 2 ^ 160 ≤ 2 ^ t.work / 2 ^ 128) :
    Tallied (c.run t.work n risk) l (ts ++ [{ t with runs := t.runs.push (n, use), risks := t.risks.push risk }]) s := by
  obtain ⟨a, b, d, e, g⟩ := h
  refine ⟨by simpa [Counts.run] using a, by simpa [Counts.run] using b, by simp [Counts.run, Toss.strings] at d ⊢; omega,
    forall_mem_append.2 ⟨(forall_mem_append.1 e).1, forall_mem_singleton.2 (by simpa [Toss.risk] using few)⟩, ?_⟩
  have : risk / 2 ^ t.work * 2 ^ 200 ≤ (ceilDiv (inUnits risk) (2 ^ t.work) : ℚ≥0) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    refine (Nat.le_ceil _).trans ?_
    have := Nat.lt_mul_div_succ (inUnits risk + 2 ^ t.work - 1) (Nat.two_pow_pos t.work)
    have : inUnits risk ≤ ceilDiv (inUnits risk) (2 ^ t.work) * 2 ^ t.work := by rw [ceilDiv, mul_comm]; rw [mul_add] at this; omega
    exact_mod_cast this
  simp only [Counts.run, Toss.risk, map_append, sum_append, map_singleton, sum_singleton, Array.toList_push, add_div, add_mul, Nat.cast_add, ← add_assoc] at g ⊢
  exact add_le_add g this
/-- Other steps and tosses with the same counts. -/
theorem Tallied.like {l' : List Step} {ts'} {c' : Counts} (h : Tallied c l ts s) (loud : l'.filter (·.counted) = l.filter (·.counted)) (e : { c' with numbers := 0 } = { c with numbers := 0 })
    (k) (d : Forall₂ (fun t t' : Toss => t'.work = t.work ∧ t'.risks = t.risks ∧ t'.strings ≤ t.strings + k) ts ts') : Tallied c' l' ts' (s + ts'.length * k) := by
  have quiet (l : List Step) : let m := l.filter (·.counted); draws m = draws l ∧ ∀ f : Counts → ℕ, f {} = 0 → tot m f = tot l f := by
    induction l with | nil => simp | cons x l ih => cases x <;> simp_all +contextual [draws, Step.isDraw, Step.counts, Counts.after, Step.counted, filter_cons]
  have a (f : Counts → ℕ) (o : f {} = 0) : tot l' f = tot l f := by rw [← (quiet l').2 f o, loud, (quiet l).2 f o]
  have b : draws l' = draws l := by rw [← (quiet l').1, loud, (quiet l).1]
  obtain ⟨_, _, _, _, _, _, _, _⟩ := c; obtain ⟨_, _, _, _, _, _, _, _⟩ := c'; cases e
  have same {α} (g : ℕ → ℚ≥0 → α) : (ts'.map fun t => g t.work t.risk) = ts.map fun t => g t.work t.risk := by
    clear h; induction d with | nil => rfl | cons u _ ih => rw [map_cons, ih, Toss.risk, u.1, u.2.1]; rfl
  have few : (ts'.map (·.strings)).sum ≤ (ts.map (·.strings)).sum + ts'.length * k := by
    clear h same; induction d with | nil => simp | cons u _ ih => simp only [map_cons, sum_cons, length_cons, add_mul]; omega
  refine ⟨by simpa [a] using h.said, by rw [a _ rfl, b, same fun w _ => 2 ^ (w + 9)]; exact h.effort, few.trans ((Nat.add_le_add_right h.strings _).trans_eq (add_assoc ..)), fun t u => ?_, by rw [same fun w r => r / 2 ^ w]; exact h.spent⟩
  obtain ⟨y, v, w⟩ := mem_map.1 (same Prod.mk ▸ mem_map_of_mem (f := fun t : Toss => (t.work, t.risk)) u)
  rw [← (Prod.mk.inj w).1, ← (Prod.mk.inj w).2]; exact h.risks y v
end Readable
