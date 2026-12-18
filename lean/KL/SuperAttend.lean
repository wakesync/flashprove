-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperAttend.lean: attention's tables have one setting, and its rules force its update. -/
import KL.SuperCut
import KL.SuperRules
import KL.SuperTiles
import KL.NemAttend
namespace KL.Super.AttentionRules
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified Weight times Carries attentionWeights
open Nemotron.Axis
open Nemotron.AttentionRules (span_lt)
open Attention (steps coarse lifts gates fine within falling)
variable {W W' : World} {B : Batch} {i a s n : ℕ} {e : Env} {S : Site} {r : ℕ → Row} {L : Starts} {t : Cell} {x : Ex}

theorem steps_ok : steps.ok ∧ (∀ k ≤ 16, (steps.start k = 0 ↔ k = 0) ∧ steps.width 0 = 0 ∧ (steps.start k < 1 + 15 * 2 ^ 17 → steps.start k + 2 ^ steps.width k ≤ 1 + 15 * 2 ^ 17) ∧ (|coarse.getD k 0| ≤ 2 ^ 15 ∧ |lifts.getD k 0| ≤ 2 ^ 6) ∧
    (1 + 15 * 2 ^ 17 ≤ steps.start k → coarse.getD k 0 = 0)) ∧ ∀ p < 2 ^ 7, (∀ k < 7, (within (p : ℕ)).getD k 0 = bit (p : ℕ) k) ∧ |weigh ((within (p : ℕ)).getD · 0) 0 fine| ≤ 200 ∧ ∀ k < 17, let g := gates.getD k (0, [])
      (within (p : ℕ)).getD (7 + k) 0 = (g.1 + weigh ((within (p : ℕ)).getD · 0) 0 g.2) / 2 ∧ 7 ≤ g.2.length ∧ g.2.length ≤ 7 + k ∧ |g.1 + weigh ((within (p : ℕ)).getD · 0) 0 g.2| ≤ 9 := by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem inStep_val {b : ℕ → ℤ} {cs : List ℤ} (h7 : 7 ≤ cs.length) (h : ∀ k < 7, t.bits W e (10 + k) = b k) (h' : ∀ k, 7 + k < cs.length → t.bits W e (47 + k) = b (7 + k)) : (inStep t cs).val W e = weigh b 0 cs := by
  have app (l l' : List ℤ) (f) : weigh b f (l ++ l') = weigh b f l + weigh b (f + l.length) l' := by
    induction l generalizing f with
    | nil => simp [weigh]
    | cons c l ih => simp [weigh, ih, add_assoc, add_comm 1]
  conv_rhs => rw [← List.take_append_drop 7 cs, app]
  rw [inStep, Ex.val_add, Cell.val_form, Cell.val_form, weigh_congr (b' := b) (first' := 0) _ fun k hk => by simpa using h k (by simp at hk; omega),
    weigh_congr (cs.drop 7) (b' := b) (first' := 7) fun k hk => h' k (by simp at hk; omega), List.length_take_of_le h7]
/-- An entry of the scores: its gap, and the planes that follow from it. -/
theorem scores_lay (b : Bits (t.bits W e) 64) (z : ∀ r ∈ (x - steps.value t 0) :: steps.entry t 0 ++ (List.range 17).map (gateRule t), prime ∣ r.val W e) :
    ∃ A, 0 ≤ A ∧ A ≤ 2 ^ 32 ∧ prime ∣ A - x.val W e ∧ steps.Lay (t.bits W e) 0 A ∧ (∀ k < 17, t.bits W e (47 + k) = (within ((A - steps.start (steps.piece A)) / 2 ^ 10 % 2 ^ 7)).getD (7 + k) 0) ∧
      (fallen t).val W e = falling A ∧ |falling A| ≤ 2 ^ 24 ∧
      (1 + 15 * 2 ^ 17 ≤ A → falling A = 0) ∧ (atTop t).val W e = if A = 0 then 1 else 0 := by
  simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.mem_range] at z
  obtain ⟨A, P⟩ := Pieces.lay steps_ok.1 b z.1.2 (by decide)
  have r : (0 : ℤ) ≤ A ∧ A < 1 + 2 ^ 17 * 15 + 2 ^ 31 := P.range steps_ok.1
  have o : spell (t.bits W e) 10 7 = (A - steps.start (steps.piece A)) / 2 ^ 10 % 2 ^ 7 := by rw [← P.offset, show steps.widest = 31 from rfl, (spell_cut b 0 31 10).1, (spell_cut b 10 21 7).2]
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (b.spell 10 7).1
  have q := steps_ok.2.2 p (by have := (b.spell 10 7).2; omega)
  have low (k) (hk : k < 7) : t.bits W e (10 + k) = (within p).getD k 0 := by rw [q.1 k hk, ← hp]; exact b.bit_spell hk
  have gate (k) (hk : k < 17) : t.bits W e (47 + k) = (within p).getD (7 + k) 0 := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have l := q.2.2 k hk; have y := z.2 k hk; have u := b (47 + k) (by omega); have := abs_le.1 l.2.2.2
      simp only [gateRule, Ex.val_mul, Ex.val_sub, Ex.val_add, Ex.val_num, Ex.val_one, Ex.val_ofNat, Cell.val_plane, inStep_val l.2.1 low fun j hj => ih j (by omega) (by omega)] at y
      have := never (A := 20) (B := 20) y (abs_le.2 (by omega)) (abs_le.2 (by omega))
      rw [l.1]; omega
  have k := steps_ok.2.1 _ P.le; have lo := P.low; have hi := P.high
  have top : (atTop t).val W e = if steps.piece A = 0 then 1 else 0 := P.pick _
  have f : falling A = coarse.getD (steps.piece A) 0 * (-122 + weigh ((within p).getD · 0) 0 fine + lifts.getD (steps.piece A) 0) := by rw [← hp, o]; rfl
  have l := abs_le.1 q.2.1; have l' := abs_le.1 k.2.2.2.1.2
  refine ⟨A, r.1, by omega, by simpa [P.value] using (dvd_neg.2 z.1.1), P, by rw [← o, hp]; exact gate,
    by simp only [fallen, f, Ex.val_mul, Ex.val_add, Ex.val_num, P.pick, inStep_val (cs := fine) (by decide) low fun j hj => gate j (by simp [fine] at hj; omega)],
    f ▸ (abs_mul_le k.2.2.2.1.1 (B := 2 ^ 9) (abs_le.2 (by omega))).trans (by norm_num), fun h => by rw [f, k.2.2.2.2 (by omega), zero_mul], ?_⟩
  rw [top]; by_cases c : steps.piece A = 0
  · rw [c] at lo hi; rw [k.2.1, (steps_ok.2.1 0 (by omega)).1.2 rfl] at *; omega
  · have := (P.le |> Pieces.mono steps_ok.1 (Nat.zero_le _)); have := (steps_ok.2.1 0 (by omega)).1.2 rfl; omega
end KL.Super.AttentionRules
