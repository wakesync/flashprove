-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalBf16Turns.lean: the tables of turns in bf16, computed. Cf. Hugging Face transformers (Copyright 2025 The LLAMA4 and HuggingFace Inc. team; Apache-2.0) for a part. -/
import KL.EvalBf16Blocks
import KL.TurnNumbers
namespace KL.Eval.Bf16
open Says Says.Fix Real
open Dsl (Decimal)
deriving instance DecidableEq for Llama3, RoPE
def term (x : Decimal) : Re := .num ((if x.negative then -1 else 1) * x.mantissa * 10 ^ x.exponent)
@[simp] theorem term_val (x) : (term x).val = decimalValue x := rfl
def RoPE.term (R : RoPE) (i : ℕ) : Re := let f := Re.fall ((if R.theta.negative then -1 else 1) * R.theta.mantissa * 10 ^ R.theta.exponent) (2 * i) 128
  match R.scaling with
  | none => f
  | some s => let a := (Bf16.term s.high_freq_factor - f * .num s.original_context / (.num 2 * .pi)) / (Bf16.term s.high_freq_factor - Bf16.term s.low_freq_factor).max (.num (1 / 10 ^ 9))
    f * (.num 1 + (a.max (.num 0)).min (.num 1) * (.num 1 / Bf16.term s.factor - .num 1))
theorem RoPE.term_val (R : RoPE) (i) : (R.term i).val = R.frequency i := by
  unfold RoPE.term frequency; cases R.scaling
  · rfl
  · simp only [Re.val_mul, Re.val_add, Re.val_min, Re.val_sub, Re.val_div, Bf16.term_val]; simp only [Re.val, Re.val_sub, Re.val_div, Bf16.term_val, decimalValue]; push_cast; rfl
def standard : Re := .num 8 / .log (.num 2) * .fall 128 1 2
theorem standard_val : standard.val = 8 / log 2 / √128 := by simp [standard, Re.val, sqrt_eq_rpow, rpow_neg, div_eq_mul_inv]
/-- A table that isn't laid out. -/
def loose (context : ℕ) (f : ℕ → ℕ → ℚ × ℚ) : RotaryTable := ⟨context, fun t => ⟨64, fun i => if t < context ∧ i < 64 then f t i else 0⟩⟩
theorem loose_eq {context f g} (h : ∀ t < context, ∀ i < 64, f t i = g t i) : loose context f = table context g := by
  unfold loose table mat vec; congr 1; funext t; congr 1; funext i; dsimp only; split; exacts [h _ ‹_ ∧ _›.1 _ ‹_ ∧ _›.2, rfl]
def RoPE.place (R : RoPE) (t : ℕ) : ℕ := R.period.elim t (t % ·)
def RoPE.places (R : RoPE) (context : ℕ) : ℕ := match R.period with | some (p + 1) => min context (p + 1) | _ => context
theorem RoPE.place_lt (R : RoPE) {t context} (h : t < context) : R.place t < R.places context := by
  unfold place places; rcases R.period with _ | _ | p <;> simp [h]; exact ⟨(Nat.mod_le ..).trans_lt h, Nat.le_of_lt_succ (Nat.mod_lt _ p.succ_pos)⟩
def RoPE.times (R : RoPE) (context : ℕ) (c : Re) : Option RotaryTable := let all := rows 64 fun i => columnOf (R.places context) (R.term i) c
  if ∀ i < 64, (all i).isSome then some (loose context fun t i => let a := (all i).getD #[]; (a.getD (2 * R.place t) 0 / 2 ^ 52, a.getD (2 * R.place t + 1) 0 / 2 ^ 52)) else none
theorem RoPE.times_ok {R : RoPE} {context c T} (h : R.times context c = some T) :
    T = table context fun t i => let angle := R.place t * R.frequency i; (round16 (c.val * cos angle), round16 (c.val * sin angle)) := by
  obtain ⟨all, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
  refine loose_eq fun t l i m => ?_
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (all i m); replace e : columnOf .. = _ := e
  have k {k} (two : k < 2) := (columnOf_ok e (R.place_lt l) two).1; rw [R.term_val] at k
  simp only [rows_get, e, Option.getD_some, round16_eq]; exact Prod.ext (k zero_lt_two).symm (k one_lt_two).symm
def RoPE.made (R : RoPE) (context : ℕ) : Option (RotaryTable × RotaryTable) := (R.times context standard).bind fun q => (R.times context (.num 1)).map (q, ·)
def worked (x : Re) : Option ℚ := (numberOf x).map fun n : ℤ => (n : ℚ) / 2 ^ 52
theorem rounding_ok {x y} (h : worked x = some y) : y = round16 x.val := by obtain ⟨n, e, rfl⟩ := Option.map_eq_some_iff.1 h; rw [round16_eq]; exact (number_ok e).1.symm
def LogPosition.factor (T : LogPosition) (k : ℕ) : Option ℚ := let f : Re := if k = 0 then .num 1 else .num 1 + term T.scale * .log (.num (1 + k))
  if T.rounding = .apart then (worked standard).bind fun c => (worked f).map (c * ·) else worked (standard * f)
theorem LogPosition.factor_ok {T : LogPosition} {k y} (h : T.factor k = some y) : let f := 1 + decimalValue T.scale * log (1 + k); let c := 8 / log 2 / √128
    y = if T.rounding = .apart then round16 c * round16 f else round16 (c * f) := by
  intro f c; unfold factor at h
  have e : (if k = 0 then Re.num 1 else .num 1 + term T.scale * .log (.num (1 + k))).val = f := by split <;> simp [f, Re.val, *]
  generalize (if k = 0 then Re.num 1 else _) = x at h e; dsimp only at h; split_ifs at h ⊢
  · obtain ⟨a, u, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨b, v, rfl⟩ := Option.map_eq_some_iff.1 h; rw [rounding_ok u, rounding_ok v, standard_val, e]
  · rw [rounding_ok h, Re.val_mul, standard_val, e]
/-- Tables that were made ahead are taken from the list. -/
def Position.made (context : ℕ) (known : List (RoPE × Option (RotaryTable × RotaryTable))) : Position → Option (RotaryTable × RotaryTable)
  | .secret q k => some (q, k)
  | .rope R => match known.lookup R with | some x => x | .none => R.made context
  | .none .none => (worked standard).map fun c => (loose context fun _ _ => (c, 0), loose context fun _ _ => (1, 0))
  | .none (some T) => let n := (context - 1 + T.offset) / T.floor + 1; let all := rows n T.factor
    if ∀ k < n, (all k).isSome then some (loose context fun t _ => ((all ((t + T.offset) / T.floor)).getD 0, 0), loose context fun _ _ => (1, 0)) else .none
def ahead (context : ℕ) (l : List RoPE) : List (RoPE × Option (RotaryTable × RotaryTable)) := l.eraseDups.map fun R => (R, R.made context)
theorem Position.made_ok {context l p T} (h : Position.made context (ahead context l) p = some T) : T = p.rotaryTables context := by
  rcases p with (_ | L) | R | ⟨q, k⟩
  · obtain ⟨c, e, rfl⟩ := Option.map_eq_some_iff.1 h; rw [rounding_ok e, standard_val]; rfl
  · obtain ⟨all, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
    refine Prod.ext (loose_eq fun t lt _ _ => ?_) rfl
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (all ((t + L.offset) / L.floor) (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))))
    rw [e]; exact Prod.ext (LogPosition.factor_ok e) rfl
  · have e : R.made context = some T := by
      rw [made] at h; split at h; swap; · exact h
      obtain ⟨a, b, u, -⟩ := List.lookup_eq_some_iff.1 ‹_›
      obtain ⟨S, -, v⟩ := List.mem_map.1 (show (R, _) ∈ ahead context l by rw [u]; exact List.mem_append_right _ (.head _))
      cases v; exact h
    obtain ⟨q, u, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨k, v, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [RoPE.times_ok u, RoPE.times_ok v, standard_val, show (Re.num 1).val = 1 from Rat.cast_one]; rfl
  · cases h; rfl
end KL.Eval.Bf16
