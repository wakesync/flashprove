-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysTurned.lean: the format gives each bf16 layer true words for its turns. -/
import KL.SaysTurns
import KL.TurnHolds
namespace KL.Says.Words
open Bf16 Says.Fix Real
open StatementLanguage hiding Model Layer
theorem rounded_scale : rounded (8 / log 2 * (1 / √(128 : ℕ))) = 66856 / 2 ^ 16 := by
  have a := log_two_gt_d9; have b := log_two_lt_d9; have c : 11.3137 ≤ √128 := le_sqrt_of_sq_le (by norm_num); have d : √128 ≤ 11.31371 := sqrt_le_iff.2 (by norm_num)
  have k : 33427.5 / 2 ^ 15 ≤ 8 / log 2 * (1 / √128) ∧ 8 / log 2 * (1 / √128) < 33428.5 / 2 ^ 15 := by
    rw [div_mul_div_comm, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]; constructor <;> nlinarith
  rw [Nat.cast_ofNat]; generalize 8 / log 2 * (1 / √128) = x at k
  have l : lost (2 ^ 52 * x) = 37 := by
    have : ⌊|2 ^ 52 * x|⌋₊.log2 = 52 := by
      rw [abs_of_pos (by nlinarith [k.1])]
      refine (Nat.log2_eq_iff (Nat.floor_pos.2 (by nlinarith [k.1])).ne').2 ⟨Nat.le_floor (by push_cast; nlinarith [k.1]), (Nat.floor_lt (by nlinarith [k.1])).2 (by push_cast; nlinarith [k.2])⟩
    rw [lost, this]
  rw [rounded, sixteen, l, show ⌊2 ^ 52 * x / 2 ^ 37 + 1 / 2⌋ = 33428 from Int.floor_eq_iff.2 (by push_cast; constructor <;> nlinarith [k.1, k.2])]; norm_num
variable {X : Whole} {w : Spec.Tensors} (F : X.Format w) {i : ℕ} (hi : i < X.Z.layers)
include F hi
/-- Ahead of the first chunk's last row no query is late. -/
theorem far_turns (h : X.Z.bound ∧ X.Z.isFar i) : let x := far (X.Z.late 1); Turns x.position x.scale x.factor (numbers w i) (X.Z.turns - 1) := by
  refine ⟨by unfold far Frame.late; split <;> rfl, _, .inr ⟨128, rfl, rfl⟩, fun t ht p hp k two => ?_⟩
  replace ht : t + 1 < X.Z.turns := by omega
  obtain ⟨q, z⟩ := F.still hi h.1 h.2 (Nat.lt_of_succ_lt ht) hp (Nat.le_of_lt_succ two)
  rw [q, z 0 zero_le_one, z 1 le_rfl]
  have l : later t (X.Z.late 1) = 1 := by unfold Frame.late; split <;> simp [later, Nat.div_eq_of_lt ht]
  interval_cases k <;> simp [far, angle, lift, l, rounded_zero, rounded_one]
  have := rounded_scale; simp at this; rw [this]
theorem at_cases (ok : formed X.Z) (offset) : let x := Words.at X.Z (numbers w i) i offset
    (X.Z.bound ∧ X.Z.isFar i) ∧ x = far (X.Z.late offset) ∨ ¬(X.Z.bound ∧ X.Z.isFar i) ∧ (X.Z.fixes = [] ∧ x = loose X.Z ∨ X.Z.fixes ≠ [] ∧ (x.span = (loose X.Z).span ∧ x.free = false ∧ (X.Z.bound → x.position ≠ .none ∧ x.scale = .inverseRoot 128)) ∧
      (x.position ∈ X.Z.positions ∧ x.scale ∈ X.Z.scales ∧ x.factor ∈ X.Z.factors) ∧ Turns x.position x.scale x.factor (numbers w i) X.Z.turns) := by
  intro x; by_cases h : X.Z.bound ∧ X.Z.isFar i; · exact .inl ⟨h, if_pos h⟩
  refine .inr ⟨h, ?_⟩; simp only [x, Words.at, if_neg h]
  by_cases e : X.Z.fixes = []; · exact .inl ⟨e, by simp [rowIn, List.getElem?_nil, Frame.rowOf, Frame.rowBy, Frame.rows, rowsOf, e]⟩
  obtain ⟨r, a, m, t⟩ : ∃ r, rowIn X.Z (X.Z.pinAt i 1) (numbers w i) = some r ∧ r ∈ X.Z.rows ∧ Turns r.position r.scale r.factor (numbers w i) X.Z.turns := by
    unfold rowIn; rcases f : List.find? .. with _ | j; · exact F.turns hi e h (of_decide_eq_true ok).2.2 (of_decide_eq_true ok).2.1
    have l := List.mem_range.1 (List.mem_of_find?_eq_some f)
    exact ⟨_, by simp [l], List.getElem_mem l, Frame.laid_turns e (of_decide_eq_true ok).2.2 l (by have := List.find?_some f; exact (of_decide_eq_true this).2)⟩
  rw [a]
  exact .inr ⟨e, ⟨rfl, by have := t.1; revert this; simp only [Option.elim, free]; cases r.position <;> simp [plainWords], fun b => by
    have u := (of_decide_eq_true (of_decide_eq_true ok).2.2 e).1 b r m; obtain ⟨_, -, rfl⟩ := List.mem_map.1 (id m)
    exact ⟨u.1, (if_pos ((Row.read_known _).2 u.1).1).trans (congrArg _ u.2)⟩⟩, Frame.row_words m, t⟩
omit F hi in
theorem fewer {P s q w a b} (h : Turns P s q w a) (k : b ≤ a) : Turns P s q w b := h.imp_right fun ⟨c, x, y⟩ => ⟨c, x, fun t m => y t (m.trans_le k)⟩
omit F hi in
theorem loose_free (Z) : (loose Z).free := by unfold loose; split <;> rfl
theorem at_near (ok : formed X.Z) {offset} : (Words.at X.Z (numbers w i) i offset).near X.Z.turns := by
  obtain ⟨-, e⟩ | ⟨-, ⟨-, e⟩ | ⟨-, ⟨a, b, c⟩, -⟩⟩ := at_cases F hi ok offset
  exacts [by simp [e, near, far, free], by rw [e, loose]; split <;> simp [near, free], by simp only [near, a, b, loose]; split <;> simp [*]]
theorem at_rules (ok : formed X.Z) (offset) : let x := Words.at X.Z (numbers w i) i offset; Rule.AllHold (x.position.rules 128) ∧ x.factor.all (0 < ·.step) ∧ Rule.AllHold x.span.rules := by
  obtain ⟨⟨⟨p, -⟩, q⟩, some, -⟩ := of_decide_eq_true ok
  obtain ⟨-, e⟩ | ⟨-, ⟨-, e⟩ | ⟨-, ⟨a, -⟩, b, -⟩⟩ := at_cases F hi ok offset
  · simp only [e, far, Frame.late]; split <;> simp [some, Position.rules, Span.rules]
  · simp only [e, loose]; split <;> simp [some, Position.rules, Span.rules, Column.rules]
  exact ⟨p _ b.1, q _ b.2.2, by rw [a, loose]; split <;> simp [some, Span.rules]⟩
end KL.Says.Words
