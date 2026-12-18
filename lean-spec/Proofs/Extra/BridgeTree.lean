-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Held.Trees
import Proofs.Wrapper.Congruence

/-! Trees that count on what a world shows, as runs against it. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Bridge
open Statements Proofs.Held Proofs.Wrapper
variable {J : Interface} {Out : Type} (F : Batch J.Mode → Shown J → Prop)

def play (W : World PMF J) : Tree J Out → W.State → PMF Out
  | .stop o, _ => .pure o
  | .query x k, σ => (W.query σ x).bind fun y => play W (k y.1) y.2
  | .sample b k, σ => (W.draw b).bind fun d => play W (k d) σ
  | .nextBatch _ b k, σ => (W.batch σ b).bind fun y => play W (k y.1) y.2
  | .bitCheck i a k, σ => (W.ask σ i a).bind fun y => play W (k y.1) y.2

def prune : Tree J Out → Tree J Out
  | .stop o => .stop o
  | .query x k => .query x fun d => prune (k d)
  | .sample b k => .sample b fun d => prune (k d)
  | .nextBatch o b k => .nextBatch o b fun s => if F b s then prune (k s) else .stop o
  | .bitCheck i a k => .bitCheck i a fun p => prune (k p)

/-- Where batches are shown as F says, the tree keeps the limits and ends in E. -/
def Fine (P : List (Shown J) → Batch J.Mode → Prop) (a : ℕ) (E : Out → ServiceView J → Prop) : Tree J Out → ServiceView J → ℕ → Prop
  | .stop o, u, _ => E o u
  | .query x k, u, q => 0 < q ∧ ∀ d, Fine P a E (k d) { u with trace := u.trace ++ [(x, d)] } (q - 1)
  | .sample _ k, u, q => ∀ d, Fine P a E (k d) { u with randomSamples := u.randomSamples ++ [d.val] } q
  | .nextBatch _ b k, u, q => P u.batches b ∧ ∀ s, F b s → Fine P a E (k s) { u with batches := u.batches ++ [s] } q
  | .bitCheck i w k, u, q => (u.asks.length < a ∧ i < u.batches.length) ∧ ∀ p, Fine P a E (k p) { u with asks := u.asks ++ [(i, w, p)] } q

variable {F} {P : List (Shown J) → Batch J.Mode → Prop} {a : ℕ} {E : Out → ServiceView J → Prop}

theorem Fine.bounded : ∀ {t : Tree J Out} {u q}, Fine F P a E t u q → (prune F t).erase.Bounded q (a - u.asks.length) u.batches.length
  | .stop _, _, _, _ => trivial
  | .query .., _, _, k => ⟨k.1, fun d => (k.2 d).bounded⟩
  | .sample .., _, _, k => fun d => (k d).bounded
  | .nextBatch _ b _, _, _, k => fun s => by
    by_cases f : F b s
    · simpa only [if_pos f, List.length_append, List.length_singleton] using (k.2 s f).bounded
    · simp only [if_neg f]; trivial
  | .bitCheck .., _, _, k => ⟨Nat.sub_pos_of_lt k.1.1, k.1.2, fun p => by simpa only [List.length_append, List.length_singleton, Nat.sub_add_eq] using (k.2 p).bounded⟩

theorem Fine.fits : ∀ {t : Tree J Out} {u q}, Fine F P a E t u q → ∀ qs ss bs ps, ∀ b ∈ ((prune F t).replay qs ss bs ps).2, P (u.batches ++ bs) b
  | .stop _, _, _, _, _, _, _, _, _, m | .query .., _, _, _, [], _, _, _, _, m | .sample .., _, _, _, _, [], _, _, _, m | .bitCheck .., _, _, _, _, _, _, [], _, m => by
    simp [prune, Tree.replay] at m
  | .query .., _, _, k, _ :: _, _, _, _, _, m => (k.2 _).fits _ _ _ _ _ (by simpa only [prune, Tree.replay] using m)
  | .sample .., _, _, k, _, _ :: _, _, _, _, m => (k _).fits _ _ _ _ _ (by simpa only [prune, Tree.replay] using m)
  | .bitCheck .., _, _, k, _, _, _, _ :: _, _, m => (k.2 _).fits _ _ _ _ _ (by simpa only [prune, Tree.replay] using m)
  | .nextBatch .., _, _, k, _, _, [], _, _, m => by
    simp only [prune, Tree.replay, Option.mem_def, Option.some.injEq] at m; simpa [← m] using k.1
  | .nextBatch _ c _, _, _, k, _, _, s :: _, _, _, m => by
    simp only [prune, Tree.replay] at m
    by_cases f : F c s
    · rw [if_pos f] at m; simpa using (k.2 s f).fits _ _ _ _ _ m
    · simp [f, Tree.replay] at m

variable {W : World PMF J} (shows : ∀ σ b, ∀ y ∈ (W.batch σ b).support, F b y.1) {N : ℕ} (few : ∀ l b, P l b → l.length < N)
include shows few

theorem Fine.steps {root} : ∀ {t : Tree J Out} {u q}, Fine F P a E t u q → InStep root u (prune F t) → ∀ r σ, u.batches.length + r = N →
    (W.steps (scheduler root) (prune F t).erase r u σ).map (fun w => (back root w, E (back root w) w)) = (play W t σ).map (·, True)
  | .stop o, u, _, k, i, _, _, _ => by
    have : back root u = o := congrArg Prod.fst (i [] [] [] [])
    exact (PMF.pure_map ..).trans (by rw [this, eq_true (show E o u from k), play, PMF.pure_map])
  | .query .., _, _, k, i, _, _, e => (PMF.map_bind ..).trans (Eq.symm ((PMF.map_bind ..).trans (congrArg _ (funext fun y => ((k.2 y.1).steps (i.query _) _ _ e).symm))))
  | .sample .., _, _, k, i, _, _, e => (PMF.map_bind ..).trans (Eq.symm ((PMF.map_bind ..).trans (congrArg _ (funext fun y => ((k y).steps (i.sample _) _ _ e).symm))))
  | .bitCheck .., _, _, k, i, _, _, e => (PMF.map_bind ..).trans (Eq.symm ((PMF.map_bind ..).trans (congrArg _ (funext fun y => ((k.2 y.1).steps (i.part _) _ _ e).symm))))
  | .nextBatch .., _, _, k, _, 0, _, e => absurd (few _ _ k.1) (by omega)
  | .nextBatch _ b _, u, _, k, i, r + 1, σ, e => by
    rw [prune, Tree.erase, World.steps, show scheduler root u = some b from congrArg Prod.snd (i [] [] [] [])]
    refine (PMF.map_bind ..).trans (Eq.symm ((PMF.map_bind ..).trans (bind_congr_support fun y m => Eq.symm ?_)))
    have f := shows _ _ y m
    have j := i.batch y.1
    simp only [if_pos f] at j ⊢
    exact (k.2 _ f).steps j _ _ (by simp; omega)

theorem experiment {root : Commitment → J.Published → Tree J Out} {q} (fine : ∀ c p, Fine F P a E (root c p) { commitment := c, published := p } q) :
    let root' c p := prune F (root c p)
    (W.experiment (scheduler root') (fun c p => (root' c p).erase) N).map (fun w => (back root' w, E (back root' w) w)) =
      (W.start.bind fun y => play W (root y.1 y.2.1) y.2.2).map (·, True) :=
  (PMF.map_bind ..).trans (Eq.symm ((PMF.map_bind ..).trans (congrArg _ (funext fun _ => ((fine _ _).steps shows few (fun _ _ _ _ => rfl) _ _ (Nat.zero_add _)).symm))))

end Proofs.Bridge
