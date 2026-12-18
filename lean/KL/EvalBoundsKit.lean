-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalBoundsKit.lean: bounds on roots of the width, on embedding and head, and on rotations. -/
import KL.EvalBoundsLines

namespace KL.Eval
open Finset

/-! **Bounds on roots of the width.** Integers $\omega$ and $\eta$ _bound the roots_ of a width $d$ if $\omega \in \mathrm{uint}(8)$, $\eta \in \mathrm{uint}(7)$ (`IsUnsigned`), $d \le \omega^2$ and $d < 4 (\eta + 1)^2$. -/
def RootsFit (width : ℕ) (ω η : ℤ) : Prop :=
  IsUnsigned 8 ω ∧ IsUnsigned 7 η ∧ width ≤ ω ^ 2 ∧ width < 4 * (η + 1) ^ 2

/-! **Bounds of embedding and head.** Let each token of a vocabulary have an embedding vector of $d$ integers (the width), a head vector of $n$ integers (the inputs), and a bit that says whether it is unused. With a scale $a$, these are _in bounds_ for $Q \in \mathbb{Z}$ if $1 \le d \le 8192$, $a \in \mathrm{uint}(7)$ (`IsUnsigned`), token $0$ is used, and some $K \in \mathrm{uint}(44)$ has the following properties.

- $a^2 K Q \le 4096 \cdot 2078277632^2$.
- The entries of embedding vectors lie in $[-4227200, 4226943]$, and those of head vectors in $\mathrm{int}(15)$ (`IsSigned`).
- The sum of the squared entries of a head vector is $0$ for an unused token, and at most $K$ otherwise. -/
def EndsFit (vocab width inputs : ℕ) (embedding head : ℕ → ℕ → ℤ)
    (unused : ℕ → Bool) (scale Q : ℤ) : Prop :=
  width ∈ Icc 1 8192 ∧ IsUnsigned 7 scale ∧ ¬unused 0 ∧
  ∃ K, IsUnsigned 44 K ∧ scale ^ 2 * K * Q ≤ 4096 * 2078277632 ^ 2 ∧
    ∀ v < vocab,
      (∀ c < width, embedding v c ∈ Set.Icc (-4227200) 4226943) ∧
      (∀ c < inputs, IsSigned 15 (head v c)) ∧
      ∑ c ∈ range inputs, head v c ^ 2 ≤ if unused v then 0 else K

/-! **Bounds of a rotation and an amplitude.** A rotation $z$ and an amplitude $a$ (`angles`) are _in bounds_ for $m$ positions if all of the following hold.

- $a \in \mathrm{uint}(46)$ (`IsUnsigned`).
- $z = 0$, or both $2^{40} \le a$ and $|z|^2 - 2^{92} \in \mathrm{int}(49)$ (`IsSigned`).
- At each position $t < m$, both entries of their rotation table lie in $\mathrm{int}(14)$. -/
def RotationFits (m : ℕ) (z : ℤ × ℤ) (a : ℤ) : Prop :=
  IsUnsigned 46 a ∧
  (z = 0 ∨ 2 ^ 40 ≤ a ∧
    let (re, im) := z; IsSigned 49 (re ^ 2 + im ^ 2 - 2 ^ 92)) ∧
  ∀ t < m,
    let (cos, sin) := angles m z a t
    IsSigned 14 cos ∧ IsSigned 14 sin

end KL.Eval
