-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sums through a link. -/
import Direct.Match
import Modular.Expression
namespace Readable.Direct.Mod.Defer
open Finset Function
variable [Setting] {A B : Axes} {η ξ : Place}
theorem volume_pos (h : ∀ a ∈ A, 0 < a.size) : 0 < Readable.volume A := List.prod_pos (by simpa using h)
theorem volume_of_sizes (h : sizes A = sizes B) : Readable.volume A = Readable.volume B := congrArg List.prod h
theorem overAll_on (n : A.Nodup) (f : List ℕ → F) (η : Place) : overAll (sizes A) f = sumOn A (fun ξ => f (A.map ξ)) η := by
  induction A generalizing f η with
  | nil => rfl
  | cons a A ih =>
    obtain ⟨k, n⟩ := List.nodup_cons.1 n
    exact sum_congr rfl fun i _ => (ih n _ (update η a i)).trans (sumOn_congr' fun ξ _ u => by simp [u a k])
theorem exists_place (n : A.Nodup) {l} (h : List.Forall₂ (· < ·) l (sizes A)) : ∃ ξ, InRange ξ ∧ l = A.map ξ := by
  induction A generalizing l with
  | nil => cases h; exact ⟨0, .zero, rfl⟩
  | cons a A ih =>
    obtain ⟨k, n⟩ := List.nodup_cons.1 n
    cases h with | cons h t =>
    obtain ⟨ξ, r, rfl⟩ := ih n t
    exact ⟨_, r.update h, by simpa using fun b m => (update_of_ne (by rintro rfl; exact k m) ..).symm⟩
theorem below (r : InRange ξ) (p : ∀ a ∈ A, 0 < a.size) : List.Forall₂ (· < ·) (A.map ξ) (sizes A) := by
  simpa [sizes, List.forall₂_same] using fun a m => r a (p a m)
theorem sumOn_pick (n : A.Nodup) (r : InRange ξ) (p : ∀ a ∈ A, 0 < a.size) (f : List ℕ → F) :
    sumOn A (fun ζ => (if index A ξ = index A ζ then 1 else 0) * f (A.map ζ)) ξ = f (A.map ξ) := by
  rw [sumOn_index (g := fun i => if i = index A ξ then f (A.map ξ) else 0) n r fun ζ s _ => by
    by_cases e : index A ξ = index A ζ
    · simp [e, List.map_congr_left (index_inj r s (volume_pos p) e)]
    · simp [e, Ne.symm e]]
  simp [index_lt r (volume_pos p)]
theorem map_eq_of_index (r : InRange ξ) (p : ∀ a ∈ A, 0 < a.size) (s : sizes A = sizes B) (e : index A ξ = index B ξ) : A.map ξ = B.map ξ := by
  induction A generalizing B with
  | nil => cases B <;> simp_all [sizes]
  | cons a A ih =>
    obtain _ | ⟨b, B⟩ := B; · simp [sizes] at s
    have q := volume_pos fun x m => p x (List.mem_cons_of_mem _ m)
    have v := volume_of_sizes (List.cons.inj s).2
    rw [index, index, ← v, KL.digit_eq (index_lt r q) (v ▸ index_lt r (v ▸ q))] at e
    simp [e.1, ih (fun x m => p x (List.mem_cons_of_mem _ m)) (List.cons.inj s).2 e.2]
theorem index_live (r : InRange ξ) (σ : Axis → Axis) (k : Axis → Bool) (one : ∀ a ∈ A, k a = false → (σ a).size = 1) :
    index ((A.filter k).map σ) ξ = index (A.map σ) ξ ∧ Readable.volume ((A.filter k).map σ) = Readable.volume (A.map σ) := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have ih := ih fun x m => one x (List.mem_cons_of_mem _ m)
    cases e : k a
    · have u := one a (by simp) e; have := r (σ a) (by omega)
      simp [e, index, ih, show ξ (σ a) = 0 by omega, u]
    · simp [e, index, ih]
/-- The link fixes the indices on runs and along. -/
theorem sum_linked {card : Axis} {runs chunk inChunk along : Axes} {n : ℕ} (once : (card :: runs ++ chunk ++ inChunk ++ along).Nodup)
    (p : ∀ a ∈ card :: runs ++ chunk ++ inChunk ++ along, 0 < a.size) (cards : card.size = 2 * n)
    (same : Readable.volume runs = Readable.volume chunk) (a : ℕ → ℕ → ℕ → ℕ)
    (lt : ∀ s c, ∀ i < Readable.volume inChunk, a s c i < Readable.volume along) (f : Place → F) (w : ℕ → ℕ → List ℕ → F)
    (h : ∀ s < 2, ∀ c < n, ∀ ξ, InRange ξ → ξ card = n * s + c → index chunk ξ = index runs ξ →
      index along ξ = a s (index chunk ξ) (index inChunk ξ) → w s c ((chunk ++ inChunk).map ξ) = f ξ) :
    sumOn (card :: runs ++ chunk ++ inChunk ++ along) (fun ξ => (if index chunk ξ = index runs ξ ∧
      index along ξ = a (ξ card / n) (index runs ξ) (index inChunk ξ) then 1 else 0) * f ξ) 0 =
    overAll (2 :: sizes (chunk ++ inChunk)) fun i => ∑ c ∈ range n, w i.head! c i.tail := by
  have perm : (card :: runs ++ chunk ++ inChunk ++ along).Perm ((chunk ++ inChunk) ++ card :: (runs ++ along)) := by
    rw [List.perm_iff_count]; intro v; simp only [List.count_append, List.count_cons]; omega
  obtain ⟨n1, n2, apart⟩ := List.nodup_append.1 (perm.nodup_iff.1 once)
  obtain ⟨k, n2⟩ := List.nodup_cons.1 n2
  have pos {A : Axes} (s : ∀ v ∈ A, v ∈ card :: runs ++ chunk ++ inChunk ++ along) := volume_pos fun v m => p v (s v m)
  simp only [overAll, overAll_on n1 _ 0, List.head!_cons, List.tail_cons]
  rw [sumOn_perm perm, sumOn_append, ← sumOn_sum]
  refine sumOn_congr .zero fun η r _ => ?_
  rw [sumOn, cards, sum_digits]
  refine sum_congr rfl fun s hs => sum_congr rfl fun c hc => ?_
  rw [mem_range] at hs hc
  have lt := lt s (index chunk η) _ (index_lt r (pos (by simp +contextual)))
  rw [sumOn_index (g := fun i => if i = Readable.volume along * index chunk η + a s (index chunk η) (index inChunk η) then
    w s c ((chunk ++ inChunk).map η) else 0) n2 (r.update (by rw [cards]; nlinarith)) fun ξ x u => ?_]
  · have := index_lt r (A := chunk) (pos (by simp +contextual))
    rw [sum_ite_eq', if_pos (by rw [mem_range, volume_append, same]; nlinarith)]
  have e v (m : v ∈ chunk ++ inChunk) : η v = ξ v := by
    rw [u v fun z => apart v m v (List.mem_cons_of_mem _ z) rfl, update_of_ne (apart v m _ (by simp))]
  have c0 : ξ card = n * s + c := by rw [u _ k, update_self]
  rw [index_congr fun v m => e v (List.mem_append_left _ m), index_congr fun v m => e v (List.mem_append_right _ m)] at lt ⊢
  rw [List.map_congr_left e, index_append, c0, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, add_zero]
  simp only [KL.digit_eq (index_lt x (pos (A := along) (by simp +contextual))) lt]
  by_cases z : index chunk ξ = index runs ξ
  · simp only [← z, true_and, ite_mul, one_mul, zero_mul]; split_ifs with y; exacts [(h s hs c hc ξ x c0 z y).symm, rfl]
  · simp [z, Ne.symm z]
end Readable.Direct.Mod.Defer
