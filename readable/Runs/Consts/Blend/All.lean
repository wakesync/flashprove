-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Blend.H32L0
import Consts.Blend.H32L1
import Consts.Blend.H32L2
import Consts.Blend.H32L31
import Consts.Blend.H32L32
import Consts.Blend.H64L0
import Consts.Blend.H64L1
import Consts.Blend.H64L2
import Consts.Blend.H64L31
import Consts.Blend.H64L32
import Consts.Blend.H128L0
import Consts.Blend.H128L1
import Consts.Blend.H128L2
import Consts.Blend.H128L31
import Consts.Blend.H128L32
import Consts.Blend.H256L0
import Consts.Blend.H256L1
import Consts.Blend.H256L2
import Consts.Blend.H256L31
import Consts.Blend.H256L32
import Consts.Blend.Moves
import Consts.Floats
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open KL KL.Ends Consts.Small
namespace Blend
attribute [local irreducible] homeOk Bf16.Mix.Sizes.ok
theorem ok32 : Blend.sizes.ok frame ⟨8, 13, 32, false⟩ := ok (by
  simp only [List.forall_mem_cons]; refine ⟨fun k h => ?_, fun k h => ?_, fun k h => ?_, fun k h => ?_, fun k h => ?_, List.forall_mem_nil _⟩ <;> interval_cases k
  exacts [home32_0_0, home32_0_1, home32_0_2, home32_0_3, home32_1_0, home32_1_1, home32_1_2, home32_1_3, home32_2_0, home32_2_1, home32_2_2, home32_2_3, home32_31_0, home32_31_1, home32_31_2, home32_31_3, home32_32_0, home32_32_1, home32_32_2, home32_32_3]) moves32 (by decide)
theorem ok64 : Blend.sizes.ok frame ⟨8, 6, 64, false⟩ := ok (by
  simp only [List.forall_mem_cons]; refine ⟨fun k h => ?_, fun k h => ?_, fun k h => ?_, fun k h => ?_, fun k h => ?_, List.forall_mem_nil _⟩ <;> interval_cases k
  exacts [home64_0_0, home64_0_1, home64_0_2, home64_0_3, home64_1_0, home64_1_1, home64_1_2, home64_1_3, home64_2_0, home64_2_1, home64_2_2, home64_2_3, home64_31_0, home64_31_1, home64_31_2, home64_31_3, home64_32_0, home64_32_1, home64_32_2, home64_32_3]) moves64 (by decide)
theorem ok128 : Blend.sizes.ok frame ⟨8, 2, 128, false⟩ := ok (by
  simp only [List.forall_mem_cons]; refine ⟨fun k h => ?_, fun k h => ?_, fun k h => ?_, fun k h => ?_, fun k h => ?_, List.forall_mem_nil _⟩ <;> interval_cases k
  exacts [home128_0_0, home128_0_1, home128_0_2, home128_0_3, home128_1_0, home128_1_1, home128_1_2, home128_1_3, home128_2_0, home128_2_1, home128_2_2, home128_2_3, home128_31_0, home128_31_1, home128_31_2, home128_31_3, home128_32_0, home128_32_1, home128_32_2, home128_32_3]) moves128 (by decide)
theorem ok256 : Blend.sizes.ok frame ⟨8, 1, 256, false⟩ := ok (by
  simp only [List.forall_mem_cons]; refine ⟨fun k h => ?_, fun k h => ?_, fun k h => ?_, fun k h => ?_, fun k h => ?_, List.forall_mem_nil _⟩ <;> interval_cases k
  exacts [home256_0_0, home256_0_1, home256_0_2, home256_0_3, home256_1_0, home256_1_1, home256_1_2, home256_1_3, home256_2_0, home256_2_1, home256_2_2, home256_2_3, home256_31_0, home256_31_1, home256_31_2, home256_31_3, home256_32_0, home256_32_1, home256_32_2, home256_32_3]) moves256 (by decide)
theorem served (n) : (lineup n).served := tidy
theorem suits : ∀ x ∈ keys, x.1.suits (batch x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have at' {n B B'} (h : Blend.sizes.ok frame B) (k : Lineup.holds 8192 B) (e : B = B') : (lineup n).suits B' := e ▸ Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, k⟩, h⟩
  simp only [keys, List.map, List.forall_mem_cons]
  exact ⟨at' ok32 rfl (by kern), at' ok64 rfl (by kern), at' ok128 rfl (by kern), at' ok256 rfl (by kern), List.forall_mem_nil _⟩
end Blend
