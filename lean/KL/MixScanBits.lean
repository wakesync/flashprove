-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixScanBits.lean: the planes of the scan's words, with their forms and entry rules (functions/hybrid/scan.py). -/
import KL.MixScanF
import KL.Bf16Entry
namespace KL.Bf16.Mix
open Spec Lin
/-- Planes of two tables, read as one entry: cut planes of a from first on, and then those of b, which is so wide. -/
structure Spliced where
  (a b : Nm) (ixs : List Ix) (first cut width : ℕ)
def Spliced.plane (t : Spliced) (k : ℕ) : Ex := if k < t.cut then .leaf t.a (.num (t.first + k) :: t.ixs) else .leaf t.b (.num (k - t.cut) :: t.ixs)
def Spliced.bits (t : Spliced) (W : World) (e : Env) (k : ℕ) : ℤ := if k < t.cut then W t.a ((t.first + k) :: vals e t.ixs) else W t.b ((k - t.cut) :: vals e t.ixs)
def _root_.KL.Spec.Lin.on (f : Lin) (t : Spliced) : Ex := .total (.num f.c :: (f.ks.filter (·.2 ≠ 0)).map fun q => .num q.2 * t.plane q.1)
def _root_.KL.Spec.Never.on (r : Never) (t : Spliced) : Ex := .total (r.map fun q => q.1.on t * q.2.on t)
@[simp] theorem ex_val {W e} (f : Lin) (t : Spliced) : (f.on t).val W e = f.val (t.bits W e) := by
  have p (k) : (t.plane k).val W e = t.bits W e k := by unfold Spliced.plane Spliced.bits; split <;> rfl
  obtain ⟨c, l⟩ := f
  simp only [Lin.on, val, Ex.val_total, List.map_cons, List.sum_cons, Ex.val_num, add_right_inj]
  induction l with
  | nil => rfl
  | cons q l ih => by_cases h : q.2 = 0 <;> simp_all
theorem never_val {W e} (f : Never) (t : Spliced) : (f.on t).val W e = f.val (t.bits W e) := by simp [Never.on, Never.val, Function.comp_def]
theorem Spliced.congr {t : Spliced} {W e e'} (h : vals e' t.ixs = vals e t.ixs) : t.bits W e' = t.bits W e := funext fun _ => by rw [bits, h, bits]
/-- A curve on an entry: where the piece's one-hot, the argument and the fields begin. -/
structure Laid where
  curve : Curve
  (piece r first : ℕ)
namespace Laid
variable (c : Laid)
def count : ℕ := c.curve.first.length - 1
def of (v : List ℤ) : Lin := pick c.piece c.count (v.getD · 0)
/-- The rules and the result, from the field f and the number q on. -/
def steps : List Turn → ℕ → Lin → List Never × Lin
  | [], _, q => ([], q)
  | s :: l, f, q => let rest := steps l (f + s.width) (number (f + s.cut) (s.width - s.cut) - ⟨s.raised, []⟩)
    ([(number f s.width - pick c.piece c.count (s.coefs.getD · 0 * 2 ^ s.read + (2 * s.raised + 1) * 2 ^ (s.cut - 1)), 1), ((-1 : ℤ) * q, number (c.r + (c.curve.places - s.read)) s.read)] :: rest.1, rest.2)
def rules : List Never := (c.steps c.curve.turns c.first (c.of c.curve.first)).1
def out : Lin := (c.steps c.curve.turns c.first (c.of c.curve.first)).2
def spelled (octave : Lin) : Lin := (2 ^ 20 : ℤ) * octave + (2 ^ c.curve.places : ℤ) * state c.piece c.count + number c.r c.curve.places
end Laid
namespace Scan
/-! The tables steps and curves: piece, power, r, the logarithm's fields, and the key's octave, piece, r and two curves -/
def soft : Laid := ⟨stepping, 0, 42, 64⟩
def up : Laid := ⟨rising, 245, 260, 276⟩
def down : Laid := ⟨falling, 245, 260, 309⟩
def logged : Lin := soft.out + (2 ^ 20 : ℤ) * state 30 12
def raised : Lin := up.spelled (pick 183 62 (· - 40))
def stepRules : List Never := [hot 0 30, hot 30 12, (List.range 13).map fun e => (among 30 12 (· = e), among 0 30 (!suits · e)), never (among 0 30 fun p => p = 0 ∨ p = 30) (number 42 22), hot 183 62, hot 245 15] ++
  (soft.rules ++ (up.rules ++ down.rules))
/-! The tables curves and state: the decay's octave, below, above, piece, r and fields; the depth's low bits, r, piece, octave and field; u, the jump, and three ages -/
def fade : Laid := ⟨decaying, 52, 59, 76⟩
def ask : Laid := ⟨asking, 185, 169, 207⟩
def summed : Lin := fade.spelled (pick 0 36 (· - 31) - number 36 8 + number 44 8)
def decay : Never := [(fade.out, pick 0 36 fun j => if j = 0 ∨ j = 36 then 0 else 2 ^ (j - 1)), ((24 * 2 ^ 48 : ℤ) * plane 35, 1)]
def deep : Lin := ask.spelled (state 200 7)
def fine : Lin := (2 ^ 28 : ℤ) * deep + number 141 28
def old (k : ℕ) : Lin := among 257 4 (· ≤ k)
def before (n k : ℕ) : Lin := number (261 + n * k) n
def stateRules : List Never := [hot 0 36, [(1 - among 0 36 (· = 0), number 36 8), (1 - plane 35, number 44 8)], hot 52 7, hot 200 7, hot 185 15, hot 257 4,
  [(number 237 20, 1), ((-1 : ℤ) * ask.out, pick 200 7 fun j => 2 ^ (7 - j))]] ++ (fade.rules ++ ask.rules)
/-- Three numbers side by side. -/
def digits (n : ℕ) (f : ℕ → Lin) (first : ℕ := 0) : Lin := total ((List.range (3 - first)).map fun k => (4 ^ (n * (first + k)) : ℤ) * f k)
def moved (n : ℕ) : Never := (List.range 3).map fun k => (among 257 4 (· = k), digits n (before n · + 1) k)
def drop (k : ℕ) : ℤ := [65280, 255, 1].getD k 0
end Scan
end KL.Bf16.Mix
