-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.VerifierDescription
import Proofs.Standard.Requests

/-! On the page alone: at a class divisible by 7, the valid outputs are the well-formed ones
that the model draws token by token. -/

namespace Proofs.Outputs
open Statements

theorem firstMaximum_spec (n : ℕ) (f : ℕ → ℤ) : (0 < n → firstMaximum n f < n) ∧
    (∀ u < n, f u ≤ f (firstMaximum n f)) ∧ ∀ u < firstMaximum n f, f u < f (firstMaximum n f) := by
  induction n with
  | zero => simp [firstMaximum]
  | succ n ih =>
    have e : firstMaximum (n + 1) f = if f n > f (firstMaximum n f) then n else firstMaximum n f := by
      simp only [firstMaximum_eq_old, firstMaximum_old, List.range_succ, List.foldl_append]; rfl
    obtain ⟨a, b, c⟩ := ih
    rw [e]; split_ifs with h
    · refine ⟨fun _ => by omega, fun u l => ?_, fun u l => (b u l).trans_lt h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
      exacts [(b u l).trans h.le, le_rfl]
    · refine ⟨fun _ => ?_, fun u l => ?_, c⟩
      · rcases n with _ | n
        exacts [Nat.zero_lt_one, Nat.lt_succ_of_lt (a n.succ_pos)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
      exacts [b u l, not_lt.1 h]

theorem lead_spec {n a : ℕ} (f : ℕ → ℤ) (small : a < n) :
    let lead (u : ℕ) : ℤ := f u - f a + if u < a then 1 else 0
    0 ≤ lead (firstMaximum n lead) ∧ (lead (firstMaximum n lead) = 0 ↔ firstMaximum n f = a) := by
  intro lead
  obtain ⟨p, q, -⟩ := firstMaximum_spec n lead
  obtain ⟨p', q', r'⟩ := firstMaximum_spec n f
  have h1 := q a small
  have h2 := q _ (p' (by omega))
  have h3 := q' a small
  have h4 := q' _ (p (by omega))
  have h5 := r' a
  have h6 := r' (firstMaximum n lead)
  generalize firstMaximum n lead = x, firstMaximum n f = y at *
  simp only [lead] at h1 h2 ⊢
  refine ⟨by omega, fun z => by omega, ?_⟩
  rintro rfl; omega

theorem gap_spec {n} (logits : Logits) (r : DecodedRequest) (t) (small : r.text.getD (t + 1) 0 < n) :
    0 ≤ gap n logits r t ∧ (gap n logits r t = 0 ↔
      (firstMaximum n fun u => logits (r.text.take (t + 1)) u + noiseAt r.seed r.temperature t u) = r.text.getD (t + 1) 0) :=
  lead_spec (fun u => logits (r.text.take (t + 1)) u + noiseAt r.seed r.temperature t u) small

theorem meets_iff (r : DecodedRequest) (g : ℕ → ℤ) (exact : 7 ∣ r.score) (pos : 0 < r.promptLength) (lt : r.promptLength < r.text.length)
    (nonneg : ∀ t ∈ Finset.Ico (r.promptLength - 1) (r.text.length - 1), 0 ≤ g t) :
    r.MeetsScore g ↔ ∀ t ∈ Finset.Ico (r.promptLength - 1) (r.text.length - 1), g t = 0 := by
  have low : ∀ t ∈ Finset.Ico (r.promptLength - 1) (r.text.length - 1), 0 ≤ min (g t) 2816 := fun t m => le_min (nonneg t m) (by decide)
  simp only [DecodedRequest.MeetsScore, scoreNumbers, Nat.mod_eq_zero_of_dvd exact, List.getD_cons_zero, Nat.mul_zero, Nat.min_zero, Nat.cast_zero]
  constructor
  · intro h t m
    have := (Finset.sum_eq_zero_iff_of_nonneg low).1 (le_antisymm h.1 (Finset.sum_nonneg low)) t m
    omega
  · intro h
    refine ⟨Finset.sum_nonpos fun t m => by rw [h t m]; decide, ?_, fun _ => ?_⟩
    · rw [Finset.filter_false_of_mem fun t m => by rw [h t m]; decide]; exact Nat.zero_le _
    · rw [h _ (Finset.mem_Ico.2 (by omega))]; decide

theorem drawn_eq (n) (logits : Logits) (c) {prompt : List Token} (output : List Token) (long : 9 < prompt.length) {k} (lt : k < output.length) :
    let r := request (c :: prompt) output; let t := prompt.length - 10 + k
    r.text.getD (t + 1) 0 = output[k] ∧ drawnToken n logits (prompt ++ output.take k) =
      firstMaximum n fun u => logits (r.text.take (t + 1)) u + noiseAt r.seed r.temperature t u := by
  intro r t
  have e : t + 1 = (prompt.drop 9).length + k := by simp [t]; omega
  have rt : r.text = prompt.drop 9 ++ output := rfl
  have text : (request (0 :: (prompt ++ output.take k)) []).text = r.text.take (t + 1) := by
    rw [rt, e, List.take_length_add_append]
    simp [request, List.drop_append_of_le_length long.le]
  have seed : (request (0 :: (prompt ++ output.take k)) []).seed = r.seed := by
    simp only [request, r, List.tail_cons, List.take_append_of_le_length (by omega : 8 ≤ prompt.length)]
  have heat : (request (0 :: (prompt ++ output.take k)) []).temperature = r.temperature :=
    List.getD_append _ _ _ 8 (by omega)
  have len : (r.text.take (t + 1)).length - 1 = t := by rw [rt, List.length_take, List.length_append]; omega
  constructor
  · rw [rt, e, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem]
  · simp only [drawnToken, text, seed, heat, len]

theorem meets_iff_drawn {n longest first} (logits : Logits) {c} (exact : 7 ∣ c) {prompt output : List Token}
    (fits : (request (c :: prompt) output).Fits n longest first) :
    (request (c :: prompt) output).MeetsScore (gap n logits (request (c :: prompt) output)) ↔
      ∀ k (h : k < output.length), drawnToken n logits (prompt ++ output.take k) = output[k] := by
  obtain ⟨-, pos, lt, -, small, -⟩ := fits
  have pl : (request (c :: prompt) output).promptLength = prompt.length - 9 := by simp [request]
  have tl : (request (c :: prompt) output).text.length = prompt.length - 9 + output.length := by simp [request]
  have long : 9 < prompt.length := by omega
  have spec (t) (m : t ∈ Finset.Ico ((request (c :: prompt) output).promptLength - 1) ((request (c :: prompt) output).text.length - 1)) :=
    gap_spec (n := n) logits (request (c :: prompt) output) t (by
      rw [List.getD_eq_getElem _ _ (by have := Finset.mem_Ico.1 m; omega)]; exact small _ (List.getElem_mem _))
  rw [meets_iff _ _ exact pos lt fun t m => (spec t m).1]
  constructor
  · intro h k l
    obtain ⟨a, b⟩ := drawn_eq n logits c output long l
    have m : prompt.length - 10 + k ∈ Finset.Ico ((request (c :: prompt) output).promptLength - 1) ((request (c :: prompt) output).text.length - 1) :=
      Finset.mem_Ico.2 (by omega)
    exact b.trans (((spec _ m).2.1 (h _ m)).trans a)
  · intro h t m
    have := Finset.mem_Ico.1 m
    obtain ⟨k, rfl⟩ : ∃ k, t = prompt.length - 10 + k := ⟨t - (prompt.length - 10), by omega⟩
    have l : k < output.length := by omega
    obtain ⟨a, b⟩ := drawn_eq n logits c output long l
    exact (spec _ m).2.2 (b.symm.trans ((h k l).trans a.symm))

end Proofs.Outputs

/-- The right side is `WellFormed` and `IsModelOutput` of the compiled system. Any scope. -/
theorem Statements.ParsedVerifierDescription.validOutput_iff_drawn {scope} (files : Statements.ParsedVerifierDescription scope) (w : files.iop.Weights)
    {c : ℕ} (exact : 7 ∣ c) (prompt output : List ℕ) :
    files.iop.ValidOutput w (c :: prompt) output ↔ files.iop.WellFormed (c :: prompt) output ∧
      ∀ k (h : k < output.length), files.iop.nextToken w (prompt ++ output.take k) = some output[k] :=
  and_congr_right fun well => (Proofs.Outputs.meets_iff_drawn _ exact well.2.2).trans
    (forall₂_congr fun _ _ => Option.some_inj.symm)
