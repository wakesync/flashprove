-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.FinalStatements
import Proofs.Earlier.RenewalTheorems
import Proofs.Earlier.SmallDescriptions
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical
namespace Statements

/-! **Close outputs.** Take logits for $n$ tokens (`Logits`), a number $N(t, u)$ for each position $t$ and token $u$, a text, which is a list of tokens, and a number $g$. Let gaps (`gap`) be computed on the text followed by an output, with the noise of these numbers (`noiseOfNumber`) in place of that of a seed. An output of $m$ tokens below $n$ is _$g$-close_ after the text if the sum of $\min(\text{gap}, 2816)$ over the positions before its tokens is at most $2^{g + 1} (m + 128)$. -/
def closeOutputs (n : ℕ) (logits : Logits) (N : ℕ → ℕ → ℕ)
    (text : List Token) (m g : ℕ) : Set (List Token) :=
  let noisy : Logits := fun tokens u =>
    logits tokens u + noiseOfNumber (N (tokens.length - 1) u)
  {y | y.length = m ∧ (∀ a ∈ y, a < n) ∧
    -- at the temperature 0, a gap adds no noise of its own
    let r : DecodedRequest := ⟨0, 0, 0, text.length, text ++ y⟩
    ∑ i ∈ Finset.range m, min (gap n noisy r (text.length - 1 + i)) 2816
      ≤ 2 ^ (g + 1) * (m + 128)}

/-! **The bound on close outputs.** The _bound on close outputs_ is $B(m, g) = 2^{\lfloor a m / 1000 \rfloor + b}$, where $(a, b)$ is $(214, 14)$, $(286, 19)$, $(393, 26)$, $(557, 40)$, $(844, 72)$ for $g = 1, \dots, 5$. -/
def outputBound (m g : ℕ) : ℕ :=
  2 ^ ([214, 286, 393, 557, 844].getD (g - 1) 0 * m / 1000 +
    [14, 19, 26, 40, 72].getD (g - 1) 0)

/-! **The share of poor seeds.** Let $\Phi$ be parameters (`Parameters`) and $s \in \mathbb{N}$, and let each seed below $2^{256}$ give numbers $N(t, u)$. Fix weights and a text of $\Phi$'s tokens that isn't empty. A seed is _poor_ if at least $2^s B(m, g)$ outputs of $m$ tokens after the text are $g$-close (`closeOutputs`), for some $1 \le g \le 5$ and some $m$ whose sum with the length of the text is at most the greatest length of $\Phi$ plus $1$. The _share of poor seeds_ is their largest fraction, over all weights and texts. -/
def poorShare (Φ : Parameters) (s : ℕ)
    (N : (seed t u : ℕ) → ℕ) : ℝ≥0∞ :=
  ⨆ (w : Φ.weights.Secret) (text : List Token)
    (_ : text ≠ [] ∧ ∀ a ∈ text, a < Φ.tokens),
    ({seed : Fin (2 ^ 256) | ∃ g ∈ Set.Icc 1 5, ∃ m,
      text.length + m ≤ Φ.longest + 1 ∧ 2 ^ s * outputBound m g ≤
        (closeOutputs Φ.tokens (Φ.logits w) (N seed) text m g).ncard
      }.ncard : ℝ≥0∞) / 2 ^ 256

/-! **Tables of noise numbers.** A _table_ for $L$ positions and $n$ tokens gives a number $N(t, u) < 2^{32}$ for each position $t < L$ and token $u < n$. -/
abbrev NoiseTable (L n : ℕ) := Fin L → Fin n → Fin (2 ^ 32)

/-! **The numbers of a table.** Outside these ranges, $N(t, u) = 0$. -/
def NoiseTable.numbers {L n : ℕ} (N : NoiseTable L n) (t u : ℕ) : ℕ :=
  if h : t < L ∧ u < n then N ⟨t, h.1⟩ ⟨u, h.2⟩ else 0

end Statements
