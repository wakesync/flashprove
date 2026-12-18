-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Finds.lean: under labels that are uniform at the tries, the searches of a proof fail with probability at most 2^-369 each, whatever the moves are,
as long as they don't read the tries.
-/
import Hide.Twin2.RenderStates

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace HashCore.Hide.Twin2
open Prob VerifiableInference FlashProve.Compiler Addr

variable {A Name : Type}

/-- The label at the address is uniform and independent of the others. -/
def Resamples (p : PMF (A → Digest)) (a : A) : Prop := ∀ F : Digest → (A → Digest) → ℝ≥0∞,
  expect (unif Digest) (fun d => expect p fun ω => F d (Function.update ω a d)) = expect p fun ω => F (ω a) ω

theorem labLaw_resamples {S : Finset A} {a : A} (ha : a ∈ S) : Resamples (labLaw S) a := labLaw_update ha

variable {p : PMF (A → Digest)} {i : Ad → A}

/-- The value does not read the labels of the tries. -/
def Blind {β : Type} (i : Ad → A) (g : (A → Digest) → β) : Prop := ∀ ω work n d, g (Function.update ω (i (.try work n)) d) = g ω

theorem blind_tosses (apart : ∀ toss j work n, i (.cell toss j) ≠ i (.try work n)) : Blind i (tossesAt · i) := fun _ _ _ _ =>
  funext fun _ => funext fun _ => Function.update_of_ne (apart _ _ _ _) ..

theorem Blind.comp {β γ : Type} {g : (A → Digest) → β} (blind : Blind i g) (f : β → γ) : Blind i fun ω => f (g ω) := fun ω w n d => congrArg f (blind ω w n d)

theorem hit_update (inj : ∀ w n n', i (.try w n) = i (.try w n') → n = n') (ω : A → Digest) (work bits n : ℕ) (d : Digest) : ∀ tries first, n < first →
    hit (Function.update ω (i (.try work n)) d) i work bits tries first = hit ω i work bits tries first
  | 0, _, _ => rfl
  | tries + 1, first, lt => by
    simp only [hit, Function.update_of_ne fun e => lt.ne' (inj _ _ _ e), hit_update inj ω work bits n d tries (first + 1) (by omega)]

theorem miss_le (inj : ∀ w n n', i (.try w n) = i (.try w n') → n = n') {g : (A → Digest) → ℝ≥0∞} (blind : Blind i g) (work bits : ℕ) : ∀ tries first,
    (∀ n < first + tries, Resamples p (i (.try work n))) →
    expect p (fun ω => g ω * if hit ω i work bits tries first = none then 1 else 0) ≤ expect p g * failP bits ^ tries
  | 0, _, _ => by simp [hit]
  | tries + 1, first, fresh => by
    have test : ∀ d : Digest, number (digestBytes d) % 2 ^ bits = 0 ↔ passes bits (digOfDigest d) = true := fun d => by
      rw [passes, beq_iff_eq, show number (digestBytes d) = (digOfDigest d).toNat by rw [number_eq, digestBytes_eq]; exact (ofLE_le 32 _).trans (Nat.mod_eq_of_lt (digOfDigest d).isLt)]
    have e := fresh first (by omega) fun d ω => (if passes bits (digOfDigest d) then 0 else 1) * (g ω * if hit ω i work bits tries (first + 1) = none then 1 else 0)
    simp only [blind _ _ _ _, hit_update inj _ _ _ _ _ _ _ (Nat.lt_succ_self _), expect_const_mul, expect_mul_const] at e
    refine le_trans (le_of_eq ((expect_congr _ fun ω => ?_).trans e.symm)) ?_
    · simp only [hit, test]
      split_ifs <;> simp_all
    · rw [pow_succ', mul_left_comm]
      exact mul_le_mul_right (miss_le inj blind work bits tries (first + 1) fun n h => fresh n (by omega)) _

/-- The bits of the proofs of work among the moves. -/
def worksOf (moves : List (Move Name)) : List ℕ := moves.filterMap fun | .work bits => some bits | _ => none

theorem finds_of {ω : A → Digest} : ∀ (moves : List (Move Name)) (first : ℕ),
    (∀ w bits, (worksOf moves)[w]? = some bits → hit ω i (first + w) bits (2 ^ (bits + 9)) 0 ≠ none) → Finds ω i moves first
  | [], _, _ => trivial
  | .work bits :: rest, first, h => ⟨Option.isSome_iff_ne_none.2 (h 0 bits rfl), finds_of rest _ fun w b e => by rw [Nat.add_right_comm]; exact h (w + 1) b e⟩
  | .message _ :: rest, first, h | .oracle _ _ :: rest, first, h | .coins _ :: rest, first, h | .draw _ :: rest, first, h | .answer _ _ _ _ :: rest, first, h =>
    finds_of rest first h

theorem works_small : ∀ (moves : List (Move Name)) (taken : ℕ), RegularMoves moves taken → ∀ bits ∈ worksOf moves, bits ≤ 55
  | [], _, _ => nofun
  | .work _ :: rest, _, r => List.forall_mem_cons.2 ⟨r.1, works_small rest _ r.2⟩
  | .message _ :: rest, _, r | .oracle _ _ :: rest, _, r | .answer _ _ _ _ :: rest, _, r => works_small rest _ r
  | .coins _ :: rest, _, r => works_small rest _ r.2
  | .draw _ :: rest, _, r => works_small rest _ r.2.2

/-- Each proof of work adds a state. -/
theorem works_le_states : ∀ (moves : List (Move Name)) (pending : Bool), (worksOf moves).length ≤ states moves pending
  | [], _ => le_rfl
  | .work _ :: rest, _ => by have := works_le_states rest false; simp only [worksOf, List.filterMap_cons, List.length_cons, states] at this ⊢; omega
  | .message _ :: rest, _ => works_le_states rest _
  | .coins _ :: rest, _ | .answer _ _ false _ :: rest, _ => (works_le_states rest false).trans (Nat.le_add_left _ _)
  | .oracle _ _ :: rest, _ | .draw _ :: rest, _ | .answer _ _ true _ :: rest, _ => (works_le_states rest false).trans (Nat.le_add_left _ _)

/-- **The searches find their numbers**, but for 2^-369 each. The weight g and the moves may read all labels but the tries'; moves need be regular and their searches few only where g is not 0. -/
theorem finds_le (inj : ∀ w n n', i (.try w n) = i (.try w n') → n = n') {g : (A → Digest) → ℝ≥0∞} {moves : (A → Digest) → List (Move Name)} {M : ℕ}
    (blind : Blind i g) (blind' : Blind i moves) (small : ∀ ω, g ω ≠ 0 → RegularMoves (moves ω) 0 ∧ (worksOf (moves ω)).length ≤ M)
    (fresh : ∀ work < M, ∀ n < 2 ^ 64, Resamples p (i (.try work n))) :
    expect p (fun ω => g ω * if Finds ω i (moves ω) 0 then 0 else 1) ≤ M * (expect p g / 2 ^ 369) := by
  let pick (w bits : ℕ) (ω : A → Digest) : ℝ≥0∞ := g ω * if (worksOf (moves ω))[w]? = some bits then 1 else 0
  have each : ∀ w < M, ∑ bits ∈ Finset.range 56, expect p (fun ω => pick w bits ω * if hit ω i w bits (2 ^ (bits + 9)) 0 = none then 1 else 0) ≤ expect p g / 2 ^ 369 := fun w lt => by
    refine (Finset.sum_le_sum fun bits m => (miss_le inj (g := pick w bits) (fun ω a b d => by simp only [pick, blind ω, blind' ω]) w bits _ 0 fun n h => fresh w lt n ?_).trans
      (mul_le_mul_right (failP_pow (by have := Finset.mem_range.1 m; omega)) _)).trans ?_
    · have : 2 ^ (bits + 9) ≤ 2 ^ 64 := Nat.pow_le_pow_right Nat.two_pos (by have := Finset.mem_range.1 m; omega)
      rw [workCap] at h; omega
    · rw [← Finset.sum_mul, missP, ← expect_finset_sum, mul_one_div]
      refine ENNReal.div_le_div_right (expect_mono _ fun ω => ?_) _
      rw [← Finset.mul_sum]
      refine (mul_le_mul_right ?_ _).trans (mul_one _).le
      cases (worksOf (moves ω))[w]? with
      | none => simp
      | some b => simp only [Option.some.injEq, Finset.sum_ite_eq]; split_ifs <;> simp
  refine le_trans ?_ ((Finset.sum_le_sum fun w m => each w (Finset.mem_range.1 m)).trans (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
  simp only [← expect_finset_sum]
  refine expect_mono _ fun ω => ?_
  by_cases zero : g ω = 0
  · simp [zero]
  split_ifs with finds
  · simp
  obtain ⟨w, bits, e, miss⟩ : ∃ w bits, (worksOf (moves ω))[w]? = some bits ∧ hit ω i w bits (2 ^ (bits + 9)) 0 = none := by
    by_contra n
    exact finds (finds_of _ 0 fun w bits e h => n ⟨w, bits, e, by simpa using h⟩)
  have hw : w < M := (List.getElem?_eq_some_iff.1 e).1.trans_le (small ω zero).2
  have hb := works_small _ _ (small ω zero).1 bits (List.mem_of_getElem? e)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.2 hw))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.2 (by omega : bits < 56)))
  simp [pick, e, miss]

end HashCore.Hide.Twin2
