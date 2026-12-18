-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/FS/Main.lean: the log of a list of queries, sums and weights over the moments of a log, and the
event Hit: lemmas for the union bound over births.
-/
import HashCoreProof.FS.Bad
import HashCoreProof.FS.Tables
noncomputable section
open scoped Classical ENNReal
open VerifiableInference MeasureTheory
namespace HashCore.Game

/-- The log of a list of queries with answers, newest first: byte strings only, each once. -/
def mkLog : QueryLog → Log
  | [] => []
  | e :: l => if bitsOfBytes (bytesOfBits e.1) = e.1 then push (bytesOfBits e.1) (digOfDigest e.2) (mkLog l)
      else mkLog l

/-- The log of the queries xs under h. -/
def logOf (h : Hash) (xs : Qs) : Log := mkLog (xs.map fun x => (x, h x))

variable {h h' : Hash} {xs : Qs} {x : BitString}

theorem logOf_congr (e : ∀ x ∈ xs, h x = h' x) : logOf h xs = logOf h' xs :=
  congrArg mkLog (List.map_congr_left fun x m => by rw [e x m])

theorem logOf_bytes (b : Bytes) : logOf h (bitsOfBytes b :: xs) = push b (fn h b) (logOf h xs) := by
  simp [logOf, mkLog, bytesOfBits_bitsOfBytes, fn]

/-- x is a byte string that the log of xs does not hold. -/
def New (h : Hash) (x : BitString) (xs : Qs) : Prop :=
  bitsOfBytes (bytesOfBits x) = x ∧ ¬ Asked (logOf h xs) (bytesOfBits x)

theorem logOf_cons : logOf h (x :: xs) =
    if New h x xs then (bytesOfBits x, digOfDigest (h x)) :: logOf h xs else logOf h xs := by
  unfold New
  simp only [logOf, List.map_cons, mkLog, push]
  split_ifs <;> simp_all

theorem asked_logOf {y : Bytes} : ∀ {xs : Qs}, Asked (logOf h xs) y ↔ bitsOfBytes y ∈ xs
  | [] => by simp [logOf, mkLog, Asked]
  | x :: xs => by
    have ih := asked_logOf (y := y) (xs := xs)
    rw [logOf_cons, List.mem_cons, ← ih]
    split
    · next n =>
      simp only [Asked, List.mem_cons, Prod.mk.injEq, exists_or, exists_eq_right_right, exists_and_left,
        exists_eq, and_true]
      exact or_congr_left ⟨fun e => e ▸ n.1, fun e => by rw [← e, bytesOfBits_bitsOfBytes]⟩
    · next n =>
      refine ⟨.inr, fun q => q.elim (fun e => ?_) id⟩
      subst e
      rw [New, bytesOfBits_bitsOfBytes] at n
      simpa using n

theorem of_logOf : ∀ xs : Qs, Of (fn h) (logOf h xs)
  | [] => fun _ _ m => nomatch m
  | x :: xs => by
    rw [logOf_cons]; split
    · next n =>
      intro y d m
      rcases List.mem_cons.1 m with q | q
      · cases q; rw [fn, n.1]
      · exact of_logOf xs _ _ q
    · exact of_logOf xs

theorem length_logOf : ∀ xs : Qs, (logOf h xs).length ≤ xs.length
  | [] => le_rfl
  | x :: xs => by have := length_logOf xs; rw [logOf_cons]; split <;> simp <;> omega

theorem suffix_logOf {ys : Qs} (s : xs <:+ ys) : logOf h xs <:+ logOf h ys := by
  obtain ⟨t, rfl⟩ := s
  induction t with
  | nil => exact List.suffix_refl _
  | cons a t ih =>
    rw [List.cons_append, logOf_cons]; split
    exacts [ih.trans (List.suffix_cons _ _), ih]

/-- A sum over the moments of a log. -/
def sumL (φ : Log → ℝ≥0∞) : Log → ℝ≥0∞
  | [] => 0
  | e :: L => φ (e :: L) + sumL φ L

theorem le_sumL {φ : Log → ℝ≥0∞} {e τ} : ∀ {L : Log}, e :: τ <:+ L → φ (e :: τ) ≤ sumL φ L
  | [], s => by simp at s
  | _ :: _, s => (List.suffix_cons_iff.1 s).elim (fun q => q ▸ le_self_add)
      fun q => (le_sumL q).trans le_add_self

/-- A weight on moments as a weight on queries. -/
def wt (φ : Fn → Log → ℝ≥0∞) : Wt := fun h x xs =>
  if New h x xs then φ (short (fn h)) (logOf h (x :: xs)) else 0

theorem tot_wt (φ : Fn → Log → ℝ≥0∞) : ∀ xs, tot (wt φ) h xs = sumL (φ (short (fn h))) (logOf h xs)
  | [] => rfl
  | x :: xs => by
    rw [tot, tot_wt φ xs, wt, logOf_cons]; split
    exacts [rfl, zero_add _]

theorem short_congr (e : ∀ y : Sh, h (bitsOfBytes y.1) = h' (bitsOfBytes y.1)) :
    short (fn h) = short (fn h') := congrArg ext (funext fun y => congrArg digOfDigest (e y))

theorem measurable_wt (φ : Fn → Log → ℝ≥0∞) (x xs) : Measurable fun h => wt φ h x xs :=
  measurable_of_local (S := {y | y ∈ x :: xs} ∪ Set.range fun y : Sh => bitsOfBytes y.1)
    ((List.finite_toSet _).union (Set.finite_range _)) fun a b e => by
    rw [wt, wt, New, New, short_congr fun y => e _ (.inr ⟨y, rfl⟩),
      logOf_congr fun y m => e y (.inl m), logOf_congr fun y m => e y (.inl (List.mem_cons_of_mem _ m))]

variable {X : Bytes → List Dig}

theorem card_places {k : ℕ} (hX : ∀ x, (X x).length ≤ k) (x) : (places X x).toFinset.card ≤ k + 10 :=
  (List.toFinset_card_le _).trans (by have := hX x; simp [places]; omega)

theorem card_seen {k : ℕ} (hX : ∀ x, (X x).length ≤ k) : ∀ L : Log, (seen X L).card ≤ 1 + (k + 11) * L.length
  | [] => by simp [seen]
  | e :: L => by
    have := card_seen hX L
    have := card_places hX e.1
    have := Finset.card_union_le (places X e.1).toFinset (seen X L)
    refine (Finset.card_insert_le _ _).trans ?_
    rw [List.length_cons, mul_add]; omega

/-- The newest answer was seen before or is a place of its own query. -/
def Hit (X : Bytes → List Dig) (τ : Log) : Prop := out τ ∈ (places X (site τ)).toFinset ∪ seen X τ.tail

theorem good_or_hit : ∀ xs : Qs, Good X (logOf h xs) ∨ ∃ e τ, e :: τ <:+ logOf h xs ∧ Hit X (e :: τ)
  | [] => .inl trivial
  | x :: xs => by
    rw [logOf_cons]; split
    · next n =>
      rcases good_or_hit xs with c | ⟨e, τ, s, q⟩
      · by_cases q : Hit X ((bytesOfBits x, digOfDigest (h x)) :: logOf h xs)
        exacts [.inr ⟨_, _, List.suffix_refl _, q⟩, .inl ⟨n.2, q, c⟩]
      · exact .inr ⟨e, τ, s.trans (List.suffix_cons _ _), q⟩
    · exact good_or_hit xs

theorem avg_mem (S : Finset Dig) {q : Digest → Prop} (e : ∀ d, q d ↔ digOfDigest d ∈ S) :
    avg (fun d : Digest => if q d then 1 else 0) = (S.card : ℝ≥0∞) / 2 ^ 256 := by
  have : (fun d : Digest => if q d then (1 : ℝ≥0∞) else 0) = fun d => if digEquiv d ∈ S then 1 else 0 :=
    funext fun d => if_congr (e d) rfl rfl
  rw [this]
  refine (avg_equiv digEquiv fun d => if d ∈ S then 1 else 0).trans ?_
  rw [avg, ← Finset.mul_sum, Finset.sum_boole, card_bitVec, mul_comm, div_eq_mul_inv,
    Nat.cast_pow, Nat.cast_ofNat]
  simp

theorem sumL_len (k : ℕ) : ∀ L : Log, sumL (fun τ => ((k * τ.length : ℕ) : ℝ≥0∞) / 2 ^ 256) L
    = ((k * (L.length * (L.length + 1) / 2) : ℕ) : ℝ≥0∞) / 2 ^ 256
  | [] => by simp [sumL]
  | e :: L => by
    rw [sumL, sumL_len k L, ← ENNReal.add_div, ← Nat.cast_add, ← mul_add, List.length_cons]
    congr 3
    rw [show (L.length + 1) * (L.length + 1 + 1) = L.length * (L.length + 1) + 2 * (L.length + 1) by ring,
      Nat.add_mul_div_left _ _ two_pos, add_comm]

theorem sumL_add (φ ψ : Log → ℝ≥0∞) : ∀ L, sumL (fun τ => φ τ + ψ τ) L = sumL φ L + sumL ψ L
  | [] => by simp [sumL]
  | e :: L => by simp only [sumL, sumL_add φ ψ L]; ring

end HashCore.Game
