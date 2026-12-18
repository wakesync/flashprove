-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.BlackBoxes
import Statements.PublicNearness
import Proofs.Family.PublishedGamesNumbers
set_option autoImplicit false
noncomputable section
open Finset KL KL.Eval
open scoped Classical
namespace Statements

/-! **A passed test of public numbers bounds curves and lost softmax weight.** Let a parsed class definition pass the test of public numbers (`TestingTools`). Then each member (`KL.Eval.IsMember`) is a network in int_transformer, whose layers consist of an attention block and a feed-forward block with the following properties.
The attention block has bounded lost softmax weight at the context length of the network (`HasBoundedLostWeight`).
Take any output of the normalization at the end of the attention block, at the model width of the network (`KL.Eval.Int.RMSNorm.apply`), with activations $x$. The gate of the MLP is SiLU-faithful on the byte vector of this output (`FollowsSilu`).
Let there be routed experts (`KL.Eval.Int.FeedForward.apply`). Their table of sigmoids is a $k$-bit sigmoid approximation, where $k$ is its number of output bits (`IsNearSigmoid`). For every value $\chi$ of this table, the gate of each expert is SiLU-faithful on the byte vector that it reads for $\chi$ and $x$. -/
theorem publicNumbersBoundLosses (s : Dsl.Spec)
    (passes : testingTools.publicNumbersPass s = true)
    (M : Eval.LanguageModel) (member : IsMember s M) :
    ∃ N, M = .transformer N ∧ ∀ layer ∈ N.layers,
      ∃ A W B mlp router experts, layer =
        [.attention A W, .feedForward B mlp router experts] ∧
      HasBoundedLostWeight A N.ends.context ∧
      let d := N.ends.dModel
      ∀ V, let X := A.norm.apply d V
        FollowsSilu B.mlp mlp X.bytes ∧
        ∀ R ∈ B.routed, IsNearSigmoid R.gate.outBits R.gate.at ∧
          ∀ logit, ∀ e < R.experts,
            let scaled c :=
              round (R.gate.at logit * X.x c) (R.gate.outBits + 4) +
                2 ^ (X.code.bits - 1)
            FollowsSilu R.expert (experts e) (X.code.bytes d scaled) := by
  with_reducible_and_instances exact @Bridged.publicNumbersBoundLosses s passes M member

/-! **The scan of int_hybrid decays approximately exponentially.** Let the test of the fixed tables pass (`TestingTools`). For an integer $z$, let $E(z) = 2^{z / 2^{22}}$.
Each downscaling factor $S_i$ with $i < 48$ (`KL.Eval.Hybrid.downscale`) and its logarithm $\Lambda_i$ (`KL.Eval.Hybrid.downscale`) satisfy $|S_i E(\Lambda_i) / 2^{15} - 1| \le 2^{-7}$.
Take a scan mode (standard or extended scan), an integer $f \ge 0$ and, for each position $k$, integers $w_k$, $\delta_k$ and $\ell_k$. Let $M_k$ be the scan state after position $k$ (`KL.Eval.Hybrid.ScanState.next`), from the first scan state of `KL.Eval.Hybrid.Mamba2.gatedScan`. Take positions $j \le t$.

- Let $p$ be the coefficient of $M_j$ for $M_t$ (`KL.Eval.Hybrid.ScanState.next`), divided by $16$ if the scan is extended.
- Let $L = \lfloor \lambda / 16 \rfloor + \ell_t$, where $\lambda$ is the logarithmic decay of $M_t$.
Then $L \ge 2^{22} f$. Let $\Gamma$ be the value of the gain table at $L$ (`KL.Eval.Hybrid.exp2Decay`). If $L < 30 \cdot 2^{22}$, there is an integer $z$ with
$$\Big| z - \Big( w_j + \ell_t - \sum_{j < k \le t} \delta_k / 16 \Big) \Big| < 1,$$
$$\big| p\, \Gamma / 2^{12} - E(z) \big| \le E(z) / 31 + 5 E(L).$$ -/
theorem scanDecaysExponentially
    (passes : testingTools.fixedTablesPass () = true) :
    let E (z : ℤ) : ℝ := 2 ^ (z / 2 ^ 22 : ℝ)
    (∀ i < 48, |Hybrid.downscale i / 2 ^ 15 *
      E (Hybrid.downscaleLog i) - 1| ≤ 1 / 128) ∧
    ∀ (extended : Bool) (f : ℤ) (w δ ℓ : ℕ → ℤ) (j t : ℕ), 0 ≤ f → j ≤ t →
      let step (i : ℕ) (old : Hybrid.ScanState) :=
        old.next extended f (w i) (δ i) (ℓ i)
      let M (k : ℕ) : Hybrid.ScanState :=
        walk ⟨-2 ^ 29, 0, 0, 0, 0⟩ step (k + 1)
      let p : ℝ := (M j).coefficient (M t) / if extended then 16 else 1
      let level := (M t).logDecay / 16 + ℓ t
      f * 2 ^ 22 ≤ level ∧ (level < 30 * 2 ^ 22 → ∃ z : ℤ,
        |16 * z - (16 * (w j + ℓ t) - ∑ k ∈ Ioc j t, δ k)| < 16 ∧
        |p * (Hybrid.exp2Gain.value level / 2 ^ 12) - E z| ≤
          E z / 31 + 5 * E level) := by
  with_reducible_and_instances exact @Bridged.scanDecaysExponentially passes

/-! **The testing tools give only correct results, and two tests of membership are exact.** Let $s$ be a parsed class definition (`KL.Dsl.Spec`), and write $T_i(\cdots) = 1$ if test $i$ accepts. Write $M \in s$ for a member (`KL.Eval.IsMember`). $T_1(s, N) = 1$ if and only if the network $N$ is an instance of some model block of $s$ and meets the size requirements, as in the first two conditions on members.
For all models $M$ and auxiliary inputs $a$ (`ModelTest`), $T_3(s, M, a) = 1 \implies M \in s$.
For each constraint block $c$ and constraint set $B$, $T_2(s, c, B) = 1$ if and only if $B$ is a member of $c$ (`KL.Eval.ConstraintSet.IsMember`).
For all parsed class definitions $s'$ and unpadded models $M$ (`IsUnpadded`),
$$T_4(s, s') = 1 \wedge M \in s' \implies M \in s.$$
Let $M$ be a model, $R$ its evaluation under $s$ (`KL.Eval.eval`), and $\hat R$ what the reference implementation returns on $s$, $M$ and any list of token sequences. Then $\hat R \in \{R, \bot\}$, and $\hat R = R$ if $M$ has no computed table (`HasNoComputedTable`).
Let $x$ be what it returns on $R$, a constraint set $B$ and a request $r$. Let $V$ be the set of pairs $(\sigma, \beta)$ of a score and safeguard bits that make $r$ valid for $s$, $M$ and $B$ (`KL.Eval.IsValid`). If $x \ne \bot$, then $x$ is $r$ with some $(\sigma, \beta) \in V$. If $V \ne \emptyset$, then $x \ne \bot$. -/
theorem testingToolsAreCorrect :
    ∀ s : Dsl.Spec,
    (∀ S (N : Eval.Network S), let Any (_ : Dsl.Model) := True
      testingTools.allowsIgnoringBounds s N ↔ N.IsMemberWith s Any) ∧
    (∀ M helpers, testingTools.modelTest.accepts s M helpers →
      Eval.IsMember s M) ∧
    (∀ text B, testingTools.allowsConstraints s text B ↔ B.IsMember s text) ∧
    (∀ member, testingTools.allowsMembersOf s member → ∀ M, IsUnpadded M →
      Eval.IsMember member M → Eval.IsMember s M) ∧
    ∀ M, (∀ ahead, (∀ R ∈ testingTools.evaluate s M ahead, R = Eval.eval s M) ∧
      (HasNoComputedTable M → (testingTools.evaluate s M ahead).isSome)) ∧
    ∀ B r,
      let answer := testingTools.completeRequest (Eval.eval s M) B r
      let Valid score := Eval.IsValid s M B { r with score }
      (∀ x ∈ answer, ∃ score,
        x.toRequest = { r with score } ∧ Valid score x.bits) ∧
      ∀ score bits, Valid score bits → answer.isSome := by
  with_reducible_and_instances exact @Bridged.testingToolsAreCorrect

end Statements
