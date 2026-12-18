-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Scripts
import Proofs.Standard.Basic

/-! Written-out forms of definitions. -/
noncomputable section
namespace Statements

def Script.rewritten_old (t : KL.Term) (rewrite : KL.Rw) : List KL.Term :=
  let v := t.bound.getLast?.getD ⟨0, 0⟩
  let put (vs : List KL.Var) (x : KL.Aff) : KL.Term :=
    ⟨t.coef, t.bound.dropLast ++ vs,
      substitute (Function.update (form ·) v x) t.fs⟩
  let first (f : List KL.Factor) (n : ℕ) : KL.Term :=
    ⟨t.coef, t.bound, f ++ t.fs.drop n⟩
  match rewrite, t.fs with
  | .rename name, _ => [put [⟨v.top, name⟩] (form ⟨v.top, name⟩)]
  | .split v₁ v₂, _ => [put [v₁, v₂] (place [v₁, v₂])]
  | .cut v₁ v₂, _ =>
      [put [v₁] (form v₁), put [v₂] (form v₂ (v₁.top + 1))]
  | .single, _ => [put [] (fixed 0)]
  | .count, _ => [⟨(v.top + 1) * t.coef, t.bound.dropLast, t.fs⟩]
  | .copy x w f, _ => [⟨t.coef, t.bound ++ [w], agree x (form w) :: f⟩]
  | .order bound f, _ => [⟨t.coef, bound, f⟩]
  | .back term _, _ => [term]
  | .vanish, _ => []
  | .untie, _ => [first [] 1]
  | .retie x y, _ => [first [agree x y] 1]
  | .digits _ x₁ x₂ y₁ y₂, _ => [first [agree x₁ y₁, agree x₂ y₂] 1]
  | .high m x₁ _ y₁ _, (.tie n, _) :: _ => [first [agree x₁ y₁ (n - m)] 1]
  | .low _ x₁ x₂ y₁ y₂, (.tie n, _) :: _ =>
      [first [agree x₁ y₁, agree x₂ y₂ n] 1]
  | .bitOf m x₁ x₂, (.bit k n, _) :: _ => [first
      [if n < m then (.bit k n, [x₂]) else (.bit k (n - m), [x₁])] 1]
  | .bitAt, (.bit k n, [x]) :: _ =>
      if x.c / 2 ^ n % 2 = 1 then [first [coin k] 1]
      else [first [] 1, negative (first [coin k] 1)]
  | .bitAt, (.vec k, _) :: _ => [first [coin k] 1]
  | .powers, (.pow k m, _) :: (.pow _ n, _) :: _ =>
      [first [coin k (m + n)] 2]
  | .powers, (.power a, x :: index) :: (_, y :: _) :: _ =>
      [first [(.power a, ⟨x.c + y.c, x.ms ++ y.ms⟩ :: index)] 2]
  | _, _ => []

theorem Script.rewritten_eq_old : @Script.rewritten = @Script.rewritten_old := by
  unfold Script.rewritten Script.rewritten_old; simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; rfl

end Statements
