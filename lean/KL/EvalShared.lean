-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalShared.lean: causal convolutions and signed bytes. -/
import KL.EvalKit

namespace KL.Eval

/-! **Causal convolutions.** In a semiring, the _causal convolution_ of $u_0, u_1, \dots$ with the kernel $a_0, \dots, a_3$ is $\sum_{i < 4} a_i u_{t + i - 3}$ at position $t$, where $u_j = 0$ for $j < 0$. -/
abbrev causalConv {α : Type} [Semiring α] (a u : ℕ → α) (t : ℕ) : α :=
  total 4 fun i => a i * if 3 ≤ t + i then u (t + i - 3) else 0

/-! **Signed bytes.** For $n \in \mathbb{N}$, the set $\operatorname{bytes}(n)$ consists of the integers in $[-128 u, 127 u]$, where $u = (256^n - 1) / 255$. -/
def InBytes (n : ℕ) (x : ℤ) : Prop :=
  let u : ℤ := (256 ^ n - 1) / 255
  (-128) * u ≤ x ∧ x ≤ 127 * u

end KL.Eval
