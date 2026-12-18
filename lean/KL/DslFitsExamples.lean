-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslFitsExamples.lean: small members and non-members. -/
import KL.DslFits
namespace KL.Dsl.Examples
open Value

def block (hidden act eps : Value) : Value := .node "MLP" [("hidden", hidden), ("act", act), ("eps", eps)]
def model (width layers : Value) : Spec := { families := [{ scheme := .bf16, fields := [("d_model", width), ("layers", layers)] }] }
def family : Spec := model (.size "v1" 8 64 8) (.times "v4" 1 3 1 (.list [block (.size "v2" 1 32 1) (.choice (.word "silu") (.word "gelu")) (.once "v3" .secret)]))
def stack (blocks : List Value) (width : Int := 48) : Spec := model (.int width) (.list (blocks.map (.list [·])))
def plain (hidden : Int) (act := "silu") (eps : Value := .int 5) : Value := block (.int hidden) (.word act) eps

theorem a_member : (stack [plain 16, plain 16 "gelu"]).Member family := by decide +kernel
theorem equal_entries : (stack (.replicate 2 (plain 16 (eps := .byLayer (.list [.int 5, .int 5]))))).Member family := by decide +kernel
theorem a_variable_of_the_member : (stack (.replicate 2 (plain 16 (eps := .once "v1" .secret)))).Member family := by decide +kernel
theorem private_at_each_place : ¬ (stack (.replicate 2 (plain 16 (eps := .secret)))).Member family := by decide +kernel
theorem two_values_of_a_variable : ¬ (stack [plain 16, plain 8]).Member family := by decide +kernel
theorem two_numbers_for_a_variable : ¬ (stack [plain 16, plain 16 (eps := .int 6)]).Member family := by decide +kernel
theorem over_a_bound : ¬ (stack [plain 33]).Member family := by decide +kernel
theorem off_the_step : ¬ (stack [plain 16] 44).Member family := by decide +kernel
theorem too_deep : ¬ (stack (.replicate 4 (plain 16))).Member family := by decide +kernel
theorem not_among_the_choices : ¬ (stack [plain 16 "relu2"]).Member family := by decide +kernel
theorem a_class_is_no_member : ¬ family.Member family := by decide +kernel

end KL.Dsl.Examples
