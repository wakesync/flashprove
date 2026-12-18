-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslAngles.lean: beside table = recurrence, theta stands for a value of rotation. -/
import KL.DslValue
import KL.TurnWords
namespace KL.Dsl
open Says Says.Fix
namespace Value
def decimal : Value → StatementLanguage.Decimal | .atom (.real d) => ⟨d.negative, d.mantissa, d.exponent, d.normal⟩ | _ => { mantissa := 1 }
/-- The rotation that theta and scaling name, for heads of 128. -/
def rotation (rope : Value) : StatementLanguage.Position := let s := rope.field "scaling"; let d key := (s.field key).decimal
  .rotary (rope.field "theta").decimal 0 128 128 .halves (if s.isNode "llama3" then .llama3 (d "factor") (d "low_freq_factor") (d "high_freq_factor") (s.field "original_context").number else .none)
/-- The integer nearest to x / 2 ^ 82, if it is one for all x within r of c. -/
def nearest (c r : ℤ) : Option ℤ := let a := (c - r + 2 ^ 81) / 2 ^ 82; if a = (c + r + 2 ^ 81) / 2 ^ 82 then some a else none
def turnAt (rope : Value) (p : ℕ) : Option Value := do let z ← spin (angleTerm p rope.rotation); pure (.list [.int (← nearest z.re z.err), .int (← nearest z.im z.err)])
def byTheta (x : Value) : Bool := x.isNode "RoPE" && (x.field "table").isWord "recurrence" && !(x.field "theta").isWord "none"
/-- With rotation in the place of theta and scaling. Where a number lies too near a tie there is none. -/
def byTurn : Value → Option Value
  | rope@(.node name fields) => ((List.range 64).mapM rope.turnAt).map fun turn =>
      .node name (fields.map fun y => (y.1, if y.1 = "rotation" then .list turn else if y.1 ∈ ["theta", "scaling"] then .word "none" else y.2))
  | _ => none
/-- 64 first entries 2 ^ 31 a are the amplitude a; other lists are marked. -/
def leveled : Value → Value
  | .node "RoPE" fields => .node "RoPE" (fields.map fun y => let a := (y.2.entry [0]).integer / 2 ^ 31; if y = ("amplitude", .list (.replicate 64 (.int (2 ^ 31 * a)))) then (y.1, .int a)
      else if y matches ("amplitude", .list _) then (y.1, .list [.word "by_pair", y.2]) else y)
  | other => other

theorem nearest_ok {c r n : ℤ} {x : ℝ} (h : nearest c r = some n) (k : |c - Says.one * x| ≤ (r : ℝ)) : n = ⌊2 ^ 46 * x + 1 / 2⌋ := by
  obtain ⟨e, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
  have : (((c - r + 2 ^ 81) / 2 ^ 82 : ℤ) : ℝ) * 2 ^ 82 ≤ c - r + 2 ^ 81 ∧ (c + r + 2 ^ 81 : ℝ) < (((c - r + 2 ^ 81) / 2 ^ 82 : ℤ) + 1) * 2 ^ 82 := by norm_cast; omega
  rw [abs_le, Says.one] at k; rw [eq_comm, Int.floor_eq_iff]; push_cast at k; constructor <;> linarith [k.1, k.2, this.1, this.2]
/-- **The entries are 2 ^ 46 times cosine and sine of the pair's angle, to the nearest integer.** -/
theorem turnAt_ok {rope p x} (h : turnAt rope p = some x) : let a := angle p rope.rotation
    x = .list [.int ⌊2 ^ 46 * Real.cos a + 1 / 2⌋, .int ⌊2 ^ 46 * Real.sin a + 1 / 2⌋] := by
  simp only [turnAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨z, u, _, a, _, b, rfl⟩ := h
  have w := spin_ok u; rw [angle_val] at w
  rw [nearest_ok (x := Real.cos (angle p rope.rotation)) a (le_trans (by simp [-Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]) ((Complex.abs_re_le_norm _).trans w)),
    nearest_ok (x := Real.sin (angle p rope.rotation)) b (le_trans (by simp [-Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im]) ((Complex.abs_im_le_norm _).trans w))]
end Value

def Model.turned (model : Model) : Model := let all := (model.layers.parts.filter (·.isNode "RoPE")).eraseDups.map fun x => (x, ((if x.byTheta then x.byTurn else none).getD x).leveled)
  if all.all fun x => x.1 = x.2 then model else { model with fields := model.fields.map fun y => (y.1, y.2.rewrite fun x => if x.isNode "RoPE" then (all.lookup x).getD x else x) }
/-- **What the semantics read**: the proved variant, the files' numbers, and rotation for theta. -/
def Spec.resolved (spec : Spec) (files : List (String × Value)) : Spec := let own := spec.filled files; { own with families := own.families.map (·.turned) }
/-- Each theta beside recurrence has its value of rotation. -/
def Spec.turnsClear (resolved : Spec) : Bool := resolved.families.all fun family => !family.layers.parts.any (·.byTheta)
/-- Before turned: each RoPE stands in the layers, holds no other, and has its value of rotation (KL/EvalResolve). -/
def Spec.turnsFound (filled : Spec) : Bool := filled.families.all fun family => let all := (family.layers.parts.filter (·.isNode "RoPE")).eraseDups
  family.value.parts.all (fun x => x.isNode "RoPE" → x ∈ all) && all.all fun x => x.parts.tail.all (!·.isNode "RoPE") && (x.byTheta → x.byTurn.isSome)
end KL.Dsl
