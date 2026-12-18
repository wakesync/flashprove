-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.EvalTop
set_option autoImplicit false
open KL
namespace Statements

/-! **Unpadded models.** A model (`KL.Eval.LanguageModel`) is _unpadded_ unless it is in bf16 and a latent expert has the selection bias $-1020 \cdot 2^{120}$, which marks an absent expert. -/
def IsUnpadded : Eval.LanguageModel → Prop
  | .bf16 N => ∀ layer : List Eval.Bf16.Block, layer ∈ N.layers →
    ∀ b ∈ layer, ∀ E, b.sublayer = .latentMoE E →
      ∀ e < E.experts, E.selection_bias e ≠ -1020 * 2 ^ 120
  | _ => True

/-! **Models with no computed table.** A model _has no computed table_ if no attention block in `int_transformer` has an angle table of the type `nearest` (`KL.Eval.Int.RoPE`), and each attention block in bf16 has private rotary tables (`KL.Eval.Bf16.Position`). -/
def HasNoComputedTable : Eval.LanguageModel → Prop
  | .transformer N => ∀ layer ∈ N.layers, ∀ A W, .attention A W ∈ layer →
    ∀ R ∈ A.pos, ¬ (R.table matches .nearest ..)
  | .bf16 N => ∀ layer : List Eval.Bf16.Block, layer ∈ N.layers →
    ∀ b ∈ layer, ∀ A, b.sublayer = .attention A → (A.pos matches .secret ..)
  | _ => True

/-! **Membership tests with auxiliary input.** Such a test has a set of _auxiliary inputs_. It accepts or rejects a parsed class definition, a model and an auxiliary input. -/
structure ModelTest where
  Helpers : Type
  accepts : Dsl.Spec → Eval.LanguageModel → Helpers → Bool

end Statements
