-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Blake2b
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Decoded requests.** A _decoded request_ consists of the following natural numbers and tokens (`Token`):

- a score number (`KL.Eval.Score.number`);
- a seed and a temperature;
- the length of its prompt, in tokens;
- its _token sequence_, which is the prompt's tokens followed by the output. -/
structure DecodedRequest where
  (score seed temperature promptLength : ℕ)
  text : List Token

/-! **The decoded request of a prompt and an output.** A prompt $x$ is a list of numbers: the score number, eight digits of the seed in base $2^{32}$, the lowest first, the temperature, and then its tokens. With an output $y$ it gives the decoded request whose token sequence is the tokens of $x$ followed by $y$. A missing number counts as $0$. -/
def request (prompt output : List Token) : DecodedRequest :=
  { score := prompt.headD 0
    seed := Nat.ofDigits (2 ^ 32) (prompt.tail.take 8)
    temperature := prompt.getD 9 0
    promptLength := prompt.length - 10
    text := prompt.drop 10 ++ output }

/-! **The score parameters of a score number.** For an output of $m$ tokens, the _score parameters_ of the score number $c$ (`KL.Eval.Score.number`) are
$$G = \min(2816\, m,\, (m + 128)\, G_0), \qquad K = \min(m, K_0), \qquad \beta = \lfloor c / 21 \rfloor \bmod 2.$$
Here $G_0$ is $0, 4, 8, 16, 32, 64, 2816$ for $c \bmod 7 = 0, \dots, 6$, and $K_0$ is $0,\; 1 + \lfloor m / 1024 \rfloor,\; m$ for $\lfloor c / 7 \rfloor \bmod 3 = 0, 1, 2$. -/
def scoreNumbers (c m : ℕ) : ℕ × ℕ × ℕ :=
  (min (2816 * m) ((m + 128) * [0, 4, 8, 16, 32, 64].getD (c % 7) 2816),
    min m ([0, 1 + m / 1024].getD (c / 7 % 3) m), c / 21 % 2)

end Statements
