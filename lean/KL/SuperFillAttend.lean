-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperFillAttend.lean: attention's tables can always be filled. -/
import KL.SuperFill
import KL.SuperSizes
import KL.SuperAttend
namespace KL.Super.AttentionRules
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries attentionWeights
open Nemotron.Axis
open Nemotron.AttentionRules (span_lt)
open Super.Attention (steps gates within falling best score)
variable {w : Layer} {A : ℤ} {B : Batch} {i : ℕ} {S : Site} {W : World} {e : Env} {u : Cell} {a : Ex}
def cellKeys : List String := ["project/queries", "project/keys", "average/table", "attend/words", "scores/table", "project/q", "project/k", "project/v", "attend/sums", "average/o", "scores/weights"].map ("attention/" ++ ·)
def gapFields (A : ℤ) : List (ℕ × ℤ) := steps.fields A (singles 17 (fun k => (within ((A - steps.start (steps.piece A)) / 2 ^ 10 % 2 ^ 7)).getD (7 + k) 0) [])
theorem scores_of (b : ∀ n, Bits (u.bits W e) n) (s : Spells (u.bits W e) 0 (gapFields A)) (hA : 0 ≤ A ∧ A < 1 + 2 ^ 17 * 15 + 2 ^ 31) :
    (a.val W e = A → ∀ r ∈ (a - steps.value u 0) :: steps.entry u 0 ++ (List.range 17).map (gateRule u), r.val W e = 0) ∧
    (fallen u).val W e = falling A ∧ (1 + 15 * 2 ^ 17 ≤ A → falling A = 0) ∧ (atTop u).val W e = if A = 0 then 1 else 0 := by
  have P := Pieces.lay_of steps_ok.1 b s hA.1 hA.2
  have o : spell (u.bits W e) 10 7 = (A - steps.start (steps.piece A)) / 2 ^ 10 % 2 ^ 7 := by rw [← P.offset, show steps.widest = 31 from rfl, (spell_cut (b 31) 0 31 10).1, (spell_cut (b 31) 10 21 7).2]
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le ((b 17).spell 10 7).1
  have lt : p < 2 ^ 7 := by have := ((b 17).spell 10 7).2; omega
  have q := steps_ok.2.2 p lt
  have r := (show ∀ p < 2 ^ 7, ∀ k < 17, let g := gates.getD k (0, []); 0 ≤ g.1 + weigh ((within (p : ℕ)).getD · 0) 0 g.2 ∧ g.1 + weigh ((within (p : ℕ)).getD · 0) 0 g.2 ≤ 3 by decide +kernel) p lt
  have gate := (singles_at s.2.2 (by rw [← o, hp]; exact fun k hk => by have := r k hk; beta_reduce; rw [(q.2.2 k hk).1]; omega)).1
  rw [← o, hp] at gate
  replace gate (k) (hk : k < 17) : u.bits W e (47 + k) = (within p).getD (7 + k) 0 := gate k hk
  have z {a : Ex} (ha : a.val W e = A) : ∀ r ∈ (a - steps.value u 0) :: steps.entry u 0 ++ (List.range 17).map (gateRule u), r.val W e = 0 :=
    List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨by rw [Ex.val_sub, ha, P.value, sub_self], P.keeps steps_ok.1 b⟩, List.forall_mem_map.2 fun k hk => by
      have hk := List.mem_range.1 hk; have l := q.2.2 k hk
      simp only [gateRule, Ex.val_mul, Ex.val_sub, Ex.val_add, Ex.val_num, Ex.val_one, Ex.val_ofNat, Cell.val_plane, inStep_val (t := u) (W := W) (e := e) (b := ((within p).getD · 0)) l.2.1 (fun j hj => by rw [q.1 j hj, ← hp]; exact (b 17).bit_spell hj) fun j hj => gate j (by omega), mul_eq_zero]
      rw [gate k hk, l.1]; omega⟩
  obtain ⟨A', l0, l1, y, -, -, v⟩ := scores_lay (b 64) (dvd_of (z (a := .num A) rfl))
  obtain rfl := eq_of_near y (abs_le.2 (by omega)) (abs_le.2 (by simp only [Ex.val_num]; omega))
  exact ⟨z, v.1, v.2.2⟩
/-- What an entry of the scores lays, for the row t of a request that starts at o, and the key j. -/
def laidGap (w : Layer) (X : ℕ → Row) (o t g h j : ℕ) : ℤ := (if o ≤ j ∧ j ≤ t then best w (fun r => X (o + r)) (t - o) g h else 2 ^ 31 + 15 * 2 ^ 17 + 1 - 2 ^ 30) - score w X t g h j
end KL.Super.AttentionRules
