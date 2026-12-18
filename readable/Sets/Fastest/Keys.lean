-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Settings
import Consts.Ends
import Consts.Ten
import Consts.Runs
open KL KL.Dsl KL.Ten KL.Klv KL.Bridge KL.Ends KL.Spec KL.Eval.Int Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
namespace Fastest
def G : Longer := Every.longer Z
def ending : Ends.Model := { Model.ofTen Z with limits := Every.limitsBy Z 50 (wordOf true) }
theorem fine : Fine Z G 500000 2048 4197184 ending :=
  ⟨(show G.chunk = 8192 by kern) ▸ turns, ok, full, sane, by kern, by rw [ending, ← show tenLimits Z = Every.limitsBy Z 50 (wordOf true) from if_pos (by swift)]; kern, by kern⟩
/-- Rows and slots of the keys of fastest, fastest-quiet, fastest-8K and fastest-single. -/
theorem whole : ∀ k ∈ [(1024, 344), (2048, 152), (4096, 64), (8192, 24), (1024, 8), (2048, 8), (4096, 8), (8192, 8)], Meets Z G 500000 ending (terms k.1) k.2 1 256 := by kern
theorem shared : ∀ k ∈ [(1024, 344), (2304, 136), (4096, 64), (8192, 24)], Meets Z G 500000 ending (terms k.1) (k.2 * (k.1 / 32)) (k.1 / 32) 256 := by kern
theorem classified : ∀ k ∈ [(1024, 336), (2048, 160), (4096, 64), (8192, 16)], Meets Z G 500000 ending (terms k.1 (some 96)) k.2 0 256 := by kern
end Fastest
