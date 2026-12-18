-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperFillWalk.lean: the walk stays within its words, and these keep the recurrence. -/
import KL.SuperWalk
namespace KL.Super
open Finset Spec
variable (f : ℤ) (k : ℕ → Token)
def prior : ℕ → Words | 0 => .first | t + 1 => walk f k t
def jumpAt (t : ℕ) : ℤ := (prior f k t).jump f (k t)
theorem walk_eq (t) : walk f k t = (prior f k t).next f (k t) := by cases t <;> rfl
/-- The age in the bucket, and the length of the bucket before. -/
def ages : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | t + 1 => let J := jumpAt f k (t + 1); if J = 0 then ((ages t).1 + 1, (ages t).2) else (0, if J = 1 then (ages t).1 + 1 else 0)
theorem ages_le (t) : 0 ≤ (ages f k t).1 ∧ 0 ≤ (ages f k t).2 ∧ (ages f k t).1 + (ages f k t).2 ≤ t := by
  induction t with
  | zero => simp [ages]
  | succ t ih => simp only [ages]; split_ifs <;> dsimp only <;> omega
def honestWords (t : ℕ) : St := let w := walk f k t; let J := jumpAt f k t; let c := jumpAt f k (t + 1); let a := ages f k t; let slack := St.slack w.depth f (k t)
  ⟨w.depth, if 2 ≤ J then J - 2 else 0, if J = 1 then 1 else 0, if 2 ≤ J then 1 else 0, ((prior f k t).total + 2 ^ 36) / 2 ^ 38, slack % 2, slack / 2, if c = 1 then 1 else 0, if 2 ≤ c then 1 else 0,
    if c = 0 then w.total + 2 ^ 36 else 0, if c = 0 then 0 else w.total + 2 ^ 36, if c = 0 then a.1 else 0, if c = 1 then a.1 else 0, if 2 ≤ c then a.1 else 0, if c = 0 then a.2 else 0, if c = 0 then 0 else a.2⟩
def Token.Fits (k : Token) : Prop := 18 * 2 ^ 22 ≤ k.height ∧ k.height < 63 * 2 ^ 22 ∧ 0 ≤ k.decay ∧ k.decay ≤ 2 ^ 32 ∧ -22 * 2 ^ 22 ≤ k.lift ∧ k.lift ≤ 0
theorem weighing_low (a : ℤ) (l : a / 2 ^ 22 < 7) : weighing.value a ≤ 2 ^ 12 * 4089 :=
  (weighing.value_le a _ 13 (weighing.within_le a 0 4089) fun j h c => l.trans_le ((show ∀ j ≤ 24, 13 < j → 7 ≤ weighing.octaves.start j by decide +kernel) j h c)).2
variable {f k} (hf : 0 ≤ f ∧ f ≤ 9) (hk : ∀ t, (k t).Fits)
include hf hk
theorem walk_within {t} (ht : t < 8192) : let w := walk f k t; let J := jumpAt f k t
    (0 ≤ w.depth ∧ w.depth < 64 * 2 ^ 26 ∧ (56 * 2 ^ 26 ≤ w.depth → w.total ≤ 2 ^ 24 * (t + 1) + 2 ^ 30)) ∧ (0 ≤ J ∧ J < 18 ∧ ((prior f k t).depth < 0 → 2 ≤ J)) ∧ ((k t).height - w.depth / 16) / 2 ^ 22 < 18 ∧
      ((prior f k t).total + 2 ^ 36) / 2 ^ 38 ≤ J ∧ (J = ((prior f k t).total + 2 ^ 36) / 2 ^ 38 ∨ St.slack w.depth f (k t) < 2) := by
  have step (t : ℕ) (p : Words) (h : p = .first ∨ (0 ≤ p.total ∧ p.total ≤ 14 * 2 ^ 34) ∧ 0 ≤ p.depth ∧ p.depth < 64 * 2 ^ 26 ∧ (56 * 2 ^ 26 ≤ p.depth → p.total ≤ 2 ^ 24 * t + 2 ^ 30)) (ht : t < 8192) :
      let w := p.next f (k t); let J := p.jump f (k t)
      (0 ≤ w.depth ∧ w.depth < 64 * 2 ^ 26 ∧ (56 * 2 ^ 26 ≤ w.depth → w.total ≤ 2 ^ 24 * (t + 1) + 2 ^ 30)) ∧ (0 ≤ J ∧ J < 18 ∧ (p.depth < 0 → 2 ≤ J)) ∧ ((k t).height - w.depth / 16) / 2 ^ 22 < 18 ∧
        (p.total + 2 ^ 36) / 2 ^ 38 ≤ J ∧ (J = (p.total + 2 ^ 36) / 2 ^ 38 ∨ St.slack w.depth f (k t) < 2) := by
    have a := hk t; have c := weighing_low ((k t).height - (p.depth - (k t).decay + 2 ^ 29 * p.jump f (k t)) / 16)
    have j : p.jump f (k t) = max _ (max _ _) := rfl
    simp only [Words.next, Token.Fits] at a ⊢
    generalize p.jump f (k t) = J at *; generalize weighing.value _ = v at *
    rcases h with rfl | h <;> simp only [St.slack] at * <;> exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega⟩
  induction t with
  | zero => exact step 0 _ (.inl rfl) ht
  | succ t ih => exact step (t + 1) (walk f k t) (.inr ⟨(walk_total f k t).1, (ih (by omega)).1⟩) ht
theorem honest_words {t m : ℕ} (ht : t < 8192) (hm : (t : ℤ) < 2 ^ (10 + m)) : let x := honestWords f k t
    x.Holds m ∧ x.now m f (k t) = (if t = 0 then St.beside m 0 0 0 2 0 0 (-2 ^ 29) else (honestWords f k (t - 1)).before m) := by
  have q := walk_within hf hk ht; have a := ages_le f k t; have b := (walk_total f k t).1
  have c : 0 ≤ jumpAt f k (t + 1) := (walk_step f k t).1
  have p : 0 ≤ (prior f k t).total ∧ (prior f k t).total ≤ 14 * 2 ^ 34 := by cases t; exacts [by simp [prior], (walk_total ..).1]
  have n : (walk f k t).depth = (prior f k t).depth - (k t).decay + 2 ^ 29 * jumpAt f k t ∧ (walk f k t).total =
      (if jumpAt f k t = 0 then (prior f k t).total else (prior f k t).total / 256) + weighing.value ((k t).height - (walk f k t).depth / 16) := by
    rw [walk_eq]; exact ⟨rfl, rfl⟩
  have s : 0 ≤ St.slack (walk f k t).depth f (k t) ∧ St.slack (walk f k t).depth f (k t) ≤ 2 := by unfold St.slack; omega
  refine ⟨?_, ?_⟩
  · simp only [St.Holds, St.jump, St.same, honestWords] at q ⊢
    clear n; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  cases t with
  | zero =>
    have j := q.2.1.2.2 (by simp [prior]); clear q a b
    simp only [St.now, if_true]; congr 1 <;> simp only [St.total, St.age, St.length, St.jump, honestWords, ages, prior] at * <;> omega
  | succ t =>
    have u : (ages f k (t + 1)).1 = (if jumpAt f k (t + 1) = 0 then (ages f k t).1 + 1 else 0) ∧ (ages f k (t + 1)).2 =
        if jumpAt f k (t + 1) = 0 then (ages f k t).2 else if jumpAt f k (t + 1) = 1 then (ages f k t).1 + 1 else 0 := by simp only [ages]; split_ifs <;> exact ⟨rfl, rfl⟩
    have q' := q.2.1.1; clear q a b
    simp only [St.now, St.before, Nat.add_sub_cancel, if_neg t.succ_ne_zero]
    congr 1 <;> simp only [St.carry, St.total, St.age, St.length, St.jump, St.same, honestWords, prior] at * <;> omega
end KL.Super
