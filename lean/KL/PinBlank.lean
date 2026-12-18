-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PinBlank.lean: the plainest weights that keep the fix strict and the pins. -/
import KL.PinTotal
set_option exponentiation.threshold 900
namespace KL.Bf16.Whole
open Finset Function Spec Ends Nemotron
variable (X : Whole)
/-- The least of all that the pins allow. -/
def choice : Choice := let Z := X.Z
  ⟨max 1 Z.least, max 1 Z.epsilon, if Z.used = 0 then X.ends.lines else min Z.used X.ends.lines, Z.keyHeads.headD 1 - 1, (Z.pinAt · 0 = 1), fun i => ((List.range Z.rows.length).find? (Z.pinAt i 1).testBit).getD 0⟩
def keepable : Bool := let S := X.choice; (S.ready X ∧ 0 < X.Z.turns ∧ X.Z.sources < 2 ^ 100) ∧ (S.group < min X.Z.heads X.Z.sources ∧ 0 ∉ X.Z.keyHeads) ∧
  ∀ i < X.Z.layers, X.Z.pinAt i 1 ≠ 0 → (X.Z.pinAt i 1).testBit (S.row i) ∧ S.row i < X.Z.rows.length
/-- The words that the choice and the menu set. -/
def moved : List String := "turn_q" :: "turn_k" :: Choice.keys
variable {X} {W : World} {w : Tensors}
theorem meets (k : X.keepable) (h : Lies X.blank W) (same : ∀ i key, key ∉ moved → w i key = W.weights i key) (norms : ∀ q ∈ X.Z.norms, ∀ a ≤ 1, ∑ j ∈ range 4, numbers w q.1 q.2 [a, j] = X.choice.total a / 2 ^ 64)
    (words' : X.Z.pinned ≠ [] → ∃ u, ∀ i, ∀ key ∈ ["dense", "head/unused"], w i key = X.choice.refit u i key) : X.Meets w X.choice.group X.choice.width X.choice.row := by
  obtain ⟨⟨r, -⟩, ⟨g, g'⟩, l⟩ := of_decide_eq_true k
  have z {i} (key ixs) (m : X.among i (key, ixs) ∈ X.sets) (n : key ∈ ["router", "o", "down", "routed_down", "heard", "embedding/lines"]) (y) : numbers w i key y = 0 := by
    rw [numbers_eq, same i key (by clear * - n; revert key; decide +kernel), blank_zero h m (by clear * - n; revert key; decide +kernel)]; simp [Spec.limbed]
  have lay {i s} (hi : i < X.Z.layers) (m : s ∈ words X.Z i) : X.among i s ∈ X.sets := List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map_of_mem m⟩)
  have o {i} (hi : i < X.Z.layers) := z "o" (.on [X.Z.d] :: channel X.Z.head) (lay hi (by simp [words, shapes, each])) (by simp)
  refine ⟨fun _ => ⟨g, fun i hi _ _ => .inr ⟨fun _ _ _ _ => o hi _, fun b _ _ => z _ (each [X.Z.head, X.Z.source]) (lay hi (by simp [words, farShapes, b])) (by simp) _⟩⟩,
    fun _ i hi hk _ _ _ _ _ => z _ (each [X.Z.expert, X.Z.d]) (lay hi (by simp [words, shapes, hk])) (by simp) _, fun _ => ⟨(of_decide_eq_true r).2.1, fun i key m => ⟨?_, ?_⟩, fun i hi d _ _ => ⟨fun _ _ _ _ => o hi _, fun hk _ _ =>
      ⟨z _ (each [X.Z.d, X.Z.neuron]) (lay hi (by simp [words, shapes, hk])) (by simp) _, fun _ _ => z _ (each [X.Z.expert, X.Z.neuron, X.Z.d]) (lay hi (by simp [words, shapes, hk])) (by simp) _⟩,
      fun _ hk => z _ (each [X.Z.d, X.Z.wide i]) (lay hi (by simp [words, shapes, (Nat.zero_lt_of_lt hk).ne'])) (by simp) _⟩, fun _ _ _ _ _ => z _ _ (List.mem_append_right _ (.tail _ (.tail _ (.head _)))) (by simp) _⟩,
    le_max_right .., fun n => ?_, fun n v lt => ?_, fun n => ⟨?_, g⟩, fun i hi n _ => ?_, l⟩
  · rw [norms _ (Frame.mem_norms.2 m) 0 zero_le_one, Choice.total, if_pos rfl]; push_cast; ring
  · rw [norms _ (Frame.mem_norms.2 m) 1 le_rfl, norms _ (Frame.mem_norms.2 (.inr ⟨rfl, rfl⟩)) 1 le_rfl]
  · rw [norms _ Frame.first_mem 1 le_rfl, show X.choice.total 1 = X.Z.epsilon from max_eq_right (by omega)]
  · obtain ⟨u, e⟩ := words' fun c => n (by simp [Frame.used, c])
    rw [numbers_eq, e 0 _ (by simp), ← numbers_eq, Choice.refit_unused, show X.choice.used = _ from if_neg n, if_congr (show _ ↔ X.Z.used ≤ v by omega) rfl rfl]; simp
  · simp only [choice]; generalize X.Z.keyHeads = y at *; rcases y with _ | ⟨_ | _, _⟩ <;> simp at n g' ⊢
  obtain ⟨u, e⟩ := words' fun c => by simp [Frame.pinAt, c] at n
  rw [numbers_eq, e i _ (by simp), ← numbers_eq, Choice.refit_dense]; simp only [choice]; generalize X.Z.pinAt i 0 = y at *; interval_cases y <;> simp
theorem kept (ok : X.Z.ok X.B) (k : X.keepable) (p : X.pieced) (F : X.lax.free.Format w) (P : X.Meets (X.patched X.choice.row w) X.choice.group X.choice.width X.choice.row) :
    X.Format (X.patched X.choice.row w) ∧ ∀ i key l, 2 * |X.patched X.choice.row w i key l| < prime := by
  obtain ⟨⟨r, some, few⟩, -⟩ := of_decide_eq_true k
  obtain ⟨⟨S, V, D, e, hot, R⟩, small⟩ := F.fixedAt (X := X.lax) rfl some p (row := X.choice.row) fun n i => by
    simp only [choice]; cases c : List.find? ..; exacts [List.length_pos_iff.2 (of_decide_eq_true p n).1, List.mem_range.1 (List.mem_of_find?_eq_some c)]
  replace e : V.weights = X.patched X.choice.row w := e
  obtain ⟨U, u, -⟩ := Meets.passes (e ▸ P) ⟨ok.1, ok.2.2.1, ok.2.2.2.2.1, ok.2.2.2.2.2.1, ok.2.2.2.2.2.2.2.1, by have := (of_decide_eq_true r).2.2.2; omega⟩ ok.2.1 few (e ▸ S) D R hot
  exact ⟨⟨S, U, e ▸ u⟩, small⟩
variable (ok : X.Z.ok X.B) (few : X.ends.lines < 2 ^ 100) (k : X.keepable) (h : Lies X.blank W)
include ok few k h
/-- **Weights that keep menu, strict and pins**, with the plainest matrices. -/
theorem blank_kept (p : X.pieced) : ∃ T : Tensors, X.Format T ∧ (∀ i key l, 2 * |T i key l| < prime) ∧ ∀ i key, key ∉ moved → T i key = W.weights i key := by
  have r := (of_decide_eq_true k).1.1
  have F := Choice.refit_format (X := X.lax.free) r (lax_once rfl).1 rfl (blank_format (X := X.lax.free) ok few rfl rfl (blank_free (X := X.lax) ▸ h)) fun _ _ => by
    rw [numbers_eq, blank_zero h (List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp)]; simp [Spec.limbed]
  have own (i) {key} (n : key ∉ ["turn_q", "turn_k"]) : X.patched X.choice.row (X.choice.refit W.weights) i key = X.choice.refit W.weights i key := funext fun _ => if_neg (n ·.2)
  have same (i key) (n : key ∉ moved) := (own i fun m => n (List.mem_append_left Choice.keys m)).trans (Choice.refit_other (fun m => n (.tail _ (.tail _ m))) i)
  have := kept ok k p F (meets k h same (fun q m a _ => ?_) fun _ => ⟨_, fun i key m => own i (by clear * - m; revert key; simp)⟩)
  · exact ⟨_, this.1, this.2, same⟩
  have n : q.2 ∈ Choice.normKeys := by rcases Frame.mem_norms.1 (show (q.1, q.2) ∈ _ from m) with ⟨-, e | e⟩ | ⟨-, e⟩ <;> simp [Choice.normKeys, e]
  simp only [numbers_eq, own q.1 (key := q.2) (by generalize q.2 = y at n; revert y; decide +kernel)]; exact Choice.refit_norm r _ n a
/-- Without menu and pins they are the plainest weights themselves. -/
theorem blank_plain (free : X.Z.fixes = [] ∧ X.Z.pinned = []) : X.Format W.weights := by
  have e : X.patched X.choice.row W.weights = W.weights := by funext i key l; exact if_neg (·.1.1 free.1)
  refine e ▸ (kept ok k (decide_eq_true (absurd free.1 ·)) (blank_format (X := X.lax.free) ok few rfl rfl (blank_free (X := X.lax) ▸ h)) (e.symm ▸ meets k h (fun _ _ _ => rfl) (fun ⟨i, key⟩ m a le => ?_) (absurd free.2))).1
  have c : key ∈ ["numbers1", "numbers2", "last/numbers"] ∧ X.among i (key, each [number, piece]) ∈ X.sets := by
    have lay {s} (hi : i < X.Z.layers) (m : s ∈ words X.Z i) : X.among i s ∈ X.sets := List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map_of_mem m⟩)
    rcases Frame.mem_norms.1 m with ⟨h, rfl | rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨by simp, lay h (by simp [words, shapes])⟩, ⟨by simp, lay h (by simp [words, shapes])⟩, ⟨by simp, List.mem_append_right _ (.head _)⟩]
  rw [show X.choice.total a = if a = 0 then 2 ^ 64 else 1 by simp [Choice.total, choice, Frame.least, Frame.epsilon, free.2], sum_congr rfl (g := fun j => (Spec.limbed (limbOf (plainWord key [a, j])) / 2 ^ 133 : ℚ)) fun j m => ?_]
  · replace c := c.1; clear * - c le; revert a; revert key; decide +kernel
  have := blank_at h c.2 ((ok_zero.update (v := number) le).update (v := piece) (Nat.le_of_lt_succ (mem_range.1 m)))
  simp only [among_is, vals_each, List.map, update_self, update_other (u := number) (v := piece) (by simp)] at this
  rw [numbers_eq]; congr 2; refine sum_congr rfl fun y u => congrArg _ ((this y (mem_range.1 u)).trans (congrFun (congrArg _ ?_) _))
  replace c := c.1; clear * - c; revert key; simp [blankWord, shown]
end KL.Bf16.Whole
