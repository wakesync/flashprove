-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TurnWords.lean: what the words for turns, scales and late queries mean in bf16, and the rows of a menu. Cf. Hugging Face transformers (Copyright 2024 The HuggingFace Team; Apache-2.0) for a part. Cf. Hugging Face transformers (Copyright 2025 The LLAMA4 and HuggingFace Inc. team; Apache-2.0) for a part. -/
import KL.TurnNumbers
import Language.Architecture
namespace KL.Says.Fix
open Real
open StatementLanguage hiding Term

abbrev Factor := StatementLanguage.Factor
/-! ## What the words mean -/
def exactly (d : Decimal) : ℚ := (if d.negative then -1 else 1) * d.mantissa * 10 ^ d.exponent
instance : Coe Decimal ℝ := ⟨(exactly ·)⟩
/-- The turn of pair p from one position to the next. -/
noncomputable def angle (p : ℕ) : Position → ℝ
  | .rotary base _ turned period _ s => let f := (base : ℝ) ^ (-(2 * p : ℕ) / period : ℝ); let slowed (x k : ℝ) := f * (1 + min (max x 0) 1 * (1 / k - 1))
    if turned ≤ 2 * p then 0 else match s with
    | .linear k => f / k
    | .llama3 k low high context => slowed ((high - f * context / (2 * π)) / max (high - low : ℝ) (1 / 10 ^ 9)) k
    | .yarn k fast slow _ context cut => let pair (turns : ℝ) := period / 2 * log (context / turns / (2 * π)) / log base
      let low := max (if cut then (⌊pair fast⌋ : ℝ) else pair fast) 0; let high := min (if cut then (⌈pair slow⌉ : ℝ) else pair slow) (period - 1); slowed ((p - low) / max (high - low) (1 / 10 ^ 3)) k
    | _ => f
  | _ => 0
/-- The factor on rotated entries. -/
def lift (p : ℕ) : Position → ℚ | .rotary _ _ turned _ _ (.yarn _ _ _ a ..) => if 2 * p < turned then exactly a else 1 | _ => 1
noncomputable def later (t : ℕ) : Option QueryFactor → ℝ | some ⟨.value slope, step, offset, _, _, _⟩ => 1 + slope * log (1 + ((t + offset) / step : ℕ)) | _ => 1
def plainWords (P : Position) (q : Option QueryFactor) : Bool := (match P with | .rotary _ _ _ _ _ (.byPair _) => false | .none | .rotary _ 0 _ _ .neighbours _ => true | _ => false) &&
  match q with | none | some ⟨.value _, _, _, false, false, false⟩ => true | _ => false
/-- **Keys turn as the word says; queries too, with all factors of a score in octaves times 8.** Each entry of the tables is the number for that real number, in two pieces. -/
def Turns (P : Position) (scale : Factor) (q : Option QueryFactor) (w : String → List ℕ → ℚ) (rows : ℕ) : Prop := plainWords P q ∧ ∃ c : ℝ, (scale = .scalar ∨ ∃ n, scale = .inverseRoot n ∧ c = 1 / √n) ∧
  ∀ t < rows, ∀ p < 64, ∀ k < 2, let x := if k = 0 then cos (t * angle p P) else sin (t * angle p P)
  w "turn_k" [t, p, k, 0] + w "turn_k" [t, p, k, 1] = rounded x ∧ w "turn_q" [t, p, k, 0] + w "turn_q" [t, p, k, 1] = rounded (8 / log 2 * c * lift p P ^ 2 * later t q * x)

/-! ## As terms -/
def angleTerm (p : ℕ) : Position → Re
  | .rotary base _ turned period _ s => let d x := Re.num (exactly x); let f := Re.fall (exactly base) (2 * p) period; let slowed (x : Re) k := f * (.num 1 + (x.max (.num 0)).min (.num 1) * (.num 1 / d k - .num 1))
    if turned ≤ 2 * p then .num 0 else match s with
    | .linear k => f / d k
    | .llama3 k low high context => slowed ((d high - f * .num context / (.num 2 * .pi)) / (d high - d low).max (.num (1 / 10 ^ 9))) k
    | .yarn k fast slow _ context cut => let pair turns := Re.num period / .num 2 * .log (.num context / d turns / (.num 2 * .pi)) / .log (d base)
      let low := Re.max (if cut then (pair fast).floor else pair fast) (.num 0); let high := Re.min (if cut then (pair slow).ceil else pair slow) (.num period - .num 1)
      slowed ((.num p - low) / (high - low).max (.num (1 / 10 ^ 3))) k
    | _ => f
  | _ => .num 0
theorem angle_val (p P) : (angleTerm p P).val = angle p P := by
  cases P <;> simp only [angleTerm, angle] <;> (repeat' split) <;> simp_all [Re.val]
structure Row where
  (position : Position) (head : ℕ) (boost : ℚ) (factor : Option QueryFactor)
namespace Row
variable (r : Row)
def scale : Factor := if r.boost = 1 then .inverseRoot r.head else .scalar
def gain (p : ℕ) : Re := .num 8 / .log (.num 2) * (.num r.boost * .fall r.head 1 2) * .num (lift p r.position ^ 2)
theorem gain_val (p) : (r.gain p).val = 8 / log 2 * (r.boost / √r.head) * lift p r.position ^ 2 := by simp [gain, Re.val, sqrt_eq_rpow, rpow_neg, div_eq_mul_inv]
/-- The step of position t, and its factor. -/
def stepOf (t : ℕ) : ℕ := r.factor.elim 0 fun q => (t + q.offset) / q.step
def lateTerm (k : ℕ) : Re := match r.factor with | some ⟨.value slope, _, _, _, _, _⟩ => .num 1 + .num (exactly slope) * .log (.num (1 + k)) | _ => .num 1
theorem late_val (t) : (r.lateTerm (r.stepOf t)).val = later t r.factor := by
  unfold lateTerm later stepOf; split <;> simp_all [Re.val]
/-- A row from 23 numbers. A decimal is its digits and places. -/
def read (l : List ℕ) : Row := let n i := l.getD i 0; let d i := Decimal.of false (n i) (-n (i + 1))
  let s : RotaryScaling := match n 0 with | 2 => .linear (d 5) | 3 => .llama3 (d 5) (d 7) (d 9) (n 13) | 4 => .yarn (d 5) (d 7) (d 9) (d 11) (n 13) (n 14 ≠ 0) | _ => .none
  if n 0 = 0 then ⟨.none, n 15, exactly (d 16) ^ 2, if n 18 = 0 then none else some { slope := .value (d 19), step := n 21, offset := min (n 22) 8192 }⟩
  else ⟨.rotary (d 1) 0 (min (n 3) 128) (n 4) .neighbours s, n 15, 1, none⟩
theorem read_known (l) : let r := read l; plainWords r.position r.factor ∧ (r.position ≠ .none → r.boost = 1 ∧ r.factor = none) := by
  simp only [read]; (repeat' split) <;> simp [plainWords]
end Row
def rowsOf (l : List ℕ) : List Row := (List.range (min (l.length / 23) 1024)).map fun j => .read (l.drop (23 * j))
end KL.Says.Fix
