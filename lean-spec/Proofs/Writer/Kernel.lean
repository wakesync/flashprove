-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Writer.Defs

/-! The kernel's provers meet the side conditions of `Plays`. -/

noncomputable section
namespace Proofs.Writer
open Statements Proofs.Prover
open FlashProve.Compiler (Coins)
variable {β : Type}

theorem take_sum_add_le (counts : List ℕ) (l) : (counts.take l).sum + counts.getD l 0 ≤ counts.sum := by
  induction counts generalizing l with
  | nil => simp
  | cons c cs ih => cases l with
    | zero => simp
    | succ l => have := ih l; simp only [List.take_succ_cons, List.sum_cons, List.getD_cons_succ]; omega

theorem rawOf_robust (counts : List ℕ) {n coins} (c : Coins n coins) :
    ∃ coins', Coins counts.sum coins' ∧ KL.rawOf counts coins = KL.rawOf counts coins' := by
  refine ⟨(List.range counts.sum).map fun i => coins.getD i (List.replicate 32 0), ⟨by simp, fun x m => ?_⟩, ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
    rw [List.getD_eq_getElem?_getD]
    cases e : coins[i]? with
    | none => rfl
    | some y => exact c.2 _ (List.mem_of_getElem? e)
  · funext l i
    unfold KL.rawOf
    split
    · have := take_sum_add_le counts l
      have lt : (counts.take l).sum + i < counts.sum := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt, Option.map_some, Option.getD_some]
      cases coins[(counts.take l).sum + i]? <;> rfl
    · rfl

variable {p : ℕ} [KL.Big p] {cfg : KL.Config} {G : KL.Ground p} {result : KL.Leaves (ZMod p) → KL.Coins (ZMod p) → β}

theorem robust_kernel {ω rand keeps} (acts) : ∀ ms z σ κ, Robust (KL.prover cfg G ω rand result keeps acts ms z σ κ) := by
  induction acts with
  | nil => intros; simp [KL.prover, Robust]
  | cons a acts ih =>
    intro ms z σ κ
    cases a <;> try (simp only [KL.prover]; exact ih ..)
    rcases ms with _ | ⟨m, ms⟩
    · simp only [KL.prover]; exact ih ..
    cases m <;> simp only [KL.prover, Robust] <;> try exact ih ..
    refine ⟨fun n coins c => ?_, fun _ => ih ..⟩
    exact (rawOf_robust _ c).imp fun _ k => ⟨k.1, by rw [k.2]⟩

/-- The number of oracles in a script. -/
def commits (ms : List KL.Move) : ℕ := ms.countP fun m => m matches .commit ..

theorem sends_kernel {ω rand keeps} {ok : ℕ → Prop} (acts) : ∀ ms z σ κ i, (∀ j < i + commits ms, ok j) →
    Sends ok (KL.prover cfg G ω rand result keeps acts ms z σ κ) i := by
  induction acts with
  | nil => intros; simp [KL.prover, Sends]
  | cons a acts ih =>
    intro ms z σ κ i h
    cases a <;> try (simp only [KL.prover]; exact ih _ _ _ _ _ h)
    rcases ms with _ | ⟨m, ms⟩
    · simp only [KL.prover]; exact ih _ _ _ _ _ h
    have less : ∀ j < i + commits ms, ok j := fun j k => h j (by unfold commits at *; rw [List.countP_cons]; omega)
    cases m <;> simp only [KL.prover, Sends] <;> try (intros; exact ih _ _ _ _ _ less)
    simp only [commits, List.countP_cons, if_true] at h
    exact ⟨h _ (by omega), ih _ _ _ _ _ fun j k => h j (by unfold commits at k; omega)⟩

/-- `attemptOnce` and `attemptBoth` unfold to `KL.prover`, and `Check.follow_eq` gives `same`. -/
theorem plays_kernel {ω rand keeps acts ms z σ κ trees} {s : Strategy}
    (same : s = Check.strategyOf (KL.prover cfg G ω rand result keeps acts ms z σ κ))
    (few : commits ms ≤ trees ∨ trees = 2 ^ 26) : Plays trees s (KL.prover cfg G ω rand result keeps acts ms z σ κ) :=
  ⟨same, robust_kernel .., sends_kernel _ _ _ _ _ _ fun j lt => few.imp (by omega) id⟩

theorem accepts_mono {α : Type} {mayDrop : Prop} {agree agree' : β → α → Prop} (le : ∀ b a, agree b a → agree' b a)
    (src : FlashProve.Iop.Prover ℕ β) : ∀ (v : FlashProve.Iop.Verifier ℕ α) words,
    v.Accepts mayDrop agree src words → v.Accepts mayDrop agree' src words := by
  induction src <;> intro v words h <;> unfold FlashProve.Iop.Verifier.Accepts at h ⊢ <;> refine h.imp id ?_
  · exact fun ⟨o, e, a⟩ => ⟨o, e, le _ _ a⟩
  · next ih => exact fun ⟨o, e, a⟩ => ⟨o, e, ih _ _ a⟩
  · next ih => exact fun ⟨o, e, a⟩ => ⟨o, e, ih _ _ a⟩
  · next ih => exact fun ⟨o, e, a⟩ => ⟨o, e, fun c k => ih _ _ _ (a c k)⟩
  · next ih => exact fun ⟨o, l, e, f, g, a⟩ => ⟨o, l, e, f, g, ih _ _ a⟩

end Proofs.Writer
