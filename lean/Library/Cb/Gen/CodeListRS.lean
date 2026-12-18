-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. ArkLib (Copyright (c) 2024-2026 ArkLib Contributors; Apache-2.0) for a part.
Cb/Gen/CodeListRS.lean: Reed-Solomon codes below the Johnson radius: two definitions (`OnRS`,
`bchksM`) for one statement (Theorem 4.6 of the full version (ePrint 2025/2055) of a paper
published at STOC 2026; the theorem is not in the proceedings, which state the plain form (their
Theorem 1.5)).

Definitions only. Shortened copy: the file of this name in FlashProve 0.16.0 also has statements on
a record of codes, which nothing here uses.

The source. "BCHKS46" stands for Theorem 4.6 ("List correlated agreement, up to Johnson bound"),
at its parameter M = 1 (lines u0 + z u1), of
   E. Ben-Sasson, D. Carmon, U. Haböck, S. Kopparty, S. Saraf, "On Proximity Gaps for Reed-Solomon
   Codes", Cryptology ePrint Archive 2025/2055.
The text this file follows is the same paper's issue as ECCC Technical Report TR25-169.
What the theorem says there, at M = 1: for the Reed-Solomon code of the polynomials of degree at
most k on any n distinct points of any finite field, with rho = k / n (so 1 - rho is the relative
distance;
the dimension is k + 1), any radius gamma with 0 < gamma < 1 - sqrt(rho), and any two words u0, u1,
the number of z in the field for which there is a set A of at least (1 - gamma) n points on which
u0 + z u1 agrees with a codeword while u0 and u1 do not both, is at most
   (2 (m + 1/2)^5 + 3 (m + 1/2) gamma rho) / (3 rho^(3/2)) n + (m + 1/2) / sqrt(rho),
   with m = max (ceil (sqrt(rho) / (1 - sqrt(rho) - gamma)), 3).
The paper says that this notion is the one that others call strong, or mutual, correlated
agreement. Here gamma = e / n for a natural number e > 0.

Limits: how far the source carries. As printed, the proof of Theorem 4.6 is an outline of one
paragraph, which says how an earlier section's analysis is to be generalised. The paper credits a
proof of the property, up to the Johnson bound, to a note that it cites as a personal communication;
the count in the theorem is the paper's own ("We state the result with the improved bounds"), and
the outline is all that it gives for that count. The makers of this library have checked no full
proof of it. This file does not prove it.
This file says nothing on circle codes or other subcodes. It says nothing on combinations of more
than two tables (M > 1 in the theorem; powers or other generators). It says nothing at the radius
0. It says nothing on numerals: whether the count is small against a given field
is not looked at.
-/
/- Limits: `BCHKS46` is an assumed statement: a definition of a proposition, which this file does
not prove. Nothing in this library checks that it says what its source shows. -/
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.InformationTheory.Hamming
import Prob.Count
import Lean.Elab.Tactic
import Mathlib.Data.Nat.Bitwise
noncomputable section

set_option autoImplicit false

namespace Cb
open Prob Polynomial

/-- On the set A of positions the word u agrees with a polynomial of degree at most k, evaluated at
the points x. -/
def OnRS {K : Type} [Field K] {n : ℕ} (x : Fin n → K) (k : ℕ) (u : Fin n → K) (A : Finset (Fin n)) :
    Prop :=
  ∃ p : K[X], p.degree < ((k + 1 : ℕ) : WithBot ℕ) ∧ ∀ j ∈ A, u j = p.eval (x j)

/-- The number m of the theorem, at rho = k / n and gamma = e / n. -/
def bchksM (n k e : ℕ) : ℝ :=
  max ((⌈Real.sqrt ((k : ℝ) / n) / (1 - Real.sqrt ((k : ℝ) / n) - (e : ℝ) / n)⌉ : ℤ) : ℝ) 3

end Cb
