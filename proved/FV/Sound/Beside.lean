-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Beside.lean is sound. -/
import FV.Lower.Beside
import FV.Sound.Terms
namespace FV.Low
variable {ν : Values} {k : Known} {σ : KL.Leaves Z} {ρ : KL.Coins Z}

theorem Known.laid_ok (h : k.Holds ν σ ρ) {i} : (k.laid i).Post ν (·.Holds ν σ ρ) := by
  unfold Known.laid
  cases known : k.leaves[i]?
  exacts [.pure h, .ite (fun _ => .map ((dense_ok (h.leaves known)).mono fun _ => h.add)) fun _ => .pure h]

theorem defineBeside_ok (h : k.Holds ν σ ρ) {params body} : (defineBeside k params body).Post ν (·.Is ν (KL.bodyVal σ ρ params [] body)) :=
  (M.Post.foldlM (fun _ (k : Known) => k.Holds ν σ ρ) h fun _ _ _ _ h => Known.laid_ok h).bind fun _ h => define_ok h
end FV.Low
