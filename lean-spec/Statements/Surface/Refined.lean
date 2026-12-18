-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Surface.Published

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Knowledge soundness with an unbounded extractor, for commit strings under any key.** Take an IOP $\Pi$ (`HolographicIOP`), an encoding $S$ (`Encoding`), meant to be one of its two, a set $X$ of values and an extractor $\mathcal E$, which maps a commitment $C$ (`Commitment`) and a trace $\mathsf{tr}$ (`Trace`) to a value or $\bot$. The commit strings are _knowledge sound under any key_ for $X$ with $\mathcal E$ and error $\varepsilon \colon \mathbb N^2 \to [0, \infty]$ if the following holds for all $t_{\mathcal C}, t_{\mathcal P} \in \mathbb N$ and adversaries $(\tilde{\mathcal C}, \tilde{\mathcal P})$ (`StatefulAdversary`), a $t_{\mathcal C}$-query cheating committer and a $t_{\mathcal P}$-query cheating prover (`Bounded`).
Run the indexer of $\Pi$ (`HolographicIOP.generateKeys`) and then the cheating committer on its keys (`afterIndexer`), with the joint trace $\mathsf{tr}$ and a commitment $C$ as output. The cheating prover, given the state, then returns a commit key $\mathsf{ck}$ and a commit string $\mathsf{cs}$. Commit strings pass as in `HolographicIOP.acceptsCommitString`, for $\Pi$ and $S$, and $\bot \notin X$. For a random oracle,
$$\Pr\big[(\mathsf{ck}, \mathsf{cs}) \text{ passes for } C \text{ and } \mathcal E(C, \mathsf{tr}) \notin X\big] \le \varepsilon(t_{\mathcal C}, t_{\mathcal P}).$$ -/
def HolographicIOP.StringsAreKnowledgeSound (P : HolographicIOP)
    {role Secret Value} (S : Encoding role Secret) (IsMember : Value → Prop)
    (extractor : Commitment → Trace → Option Value)
    (ε : (tC tP : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tC tP : ℕ) (adversary :
      StatefulAdversary P.Keys Commitment tC
        (Bounded tP (IndexKey × Bytes))),
    Pr (do
        let ((_, C, state), tr) ←
          (afterIndexer P.generateKeys adversary.firstStage).withTrace
        let sent ← (adversary.secondStage state).val
        let accepted ← P.acceptsCommitString S C sent
        pure (accepted = true ∧ ¬ ∃ x ∈ extractor C tr, IsMember x))
      ≤ ε tC tP

/-! **Interoperable extractors.** Take extractors $\mathcal E_\nu, \mathcal E'_\nu$ (`PublishedExtractors`) and a protocol (`PublishedProtocols`) for each name $\nu$ (`ProtocolName`). Write $\nu \sim \nu'$, or $\nu \sim' \nu'$, if names $\nu, \nu'$ share the weights, or the safeguard. Let $v_\nu$ be the number of the model variant that the class definition of its protocol names, or $\bot$ (`KL.Dsl.Spec`). For models $M, M'$ (`KL.Eval.LanguageModel`), write $M \to M'$ if both are in bf16 and $M'$ differs from $M$ at most in its context length and its softmax rule (`KL.Eval.Bf16.variant`). The extractors are _interoperable_ if the following holds for all names $\nu, \nu'$, commitments $C$ (`Commitment`), traces $\mathsf{tr}$ (`Trace`), models $M, M'$ and constraint sets $B, B'$ (`KL.Eval.ConstraintSet`).
$$\begin{array}{l} \nu \sim \nu' \wedge \mathcal E_\nu(C, \mathsf{tr}) = M \wedge \mathcal E_{\nu'}(C, \mathsf{tr}) = M' \\ \qquad \implies M = M' \vee \big(v_\nu \ne v_{\nu'} \wedge (M \to M' \vee M' \to M)\big). \end{array}$$
$$\nu \sim' \nu' \wedge \mathcal E'_\nu(C, \mathsf{tr}) = B \wedge \mathcal E'_{\nu'}(C, \mathsf{tr}) = B' \implies B = B'.$$ -/
def PublishedExtractors.AreInteroperable (X : PublishedExtractors)
    (S : PublishedProtocols) : Prop :=
  let HasVariant (M M' : KL.Eval.LanguageModel) :=
    ∃ N context softmax, M = .bf16 N ∧
      M' = .bf16 (KL.Eval.Bf16.variant N context softmax)
  let variant name := (S name).modelClass.definition.proves
  ∀ (name name' : ProtocolName) C tr,
    (name.Shares name' .weights →
      ∀ M ∈ X.model name C tr, ∀ M' ∈ X.model name' C tr,
        M = M' ∨ variant name ≠ variant name' ∧
          (HasVariant M M' ∨ HasVariant M' M)) ∧
    (name.Shares name' .safeguard →
      ∀ B ∈ X.constraints name C tr, ∀ B' ∈ X.constraints name' C tr, B = B')

/-! **Refined knowledge soundness of a protocol, with an unbounded extractor.** A protocol (`ExplicitProtocol`) with model class $s$ is _refined knowledge sound_ with extractors $\mathcal E$ of models and $\mathcal E'$ of constraint sets, which take a commitment and a trace (`Trace`) and may return $\bot$, if the following holds.

Its argument (`ExplicitProtocol.argument`) has model and constraint binding and is knowledge sound (`BatchArgument.IsBinding`, `BatchArgument.IsKnowledgeSound`) with $\mathcal E, \mathcal E'$, taken to ignore headers (`ignoringHeader`), and the knowledge error for one proof (`knowledgeError`).
The commit strings of weights and of safeguards are knowledge sound under any key (`HolographicIOP.StringsAreKnowledgeSound`) for the members of $s$ (`classRelation`), with $\mathcal E$ and $\mathcal E'$ and the knowledge error for one proof (`knowledgeError`).
The commitments to weights and to safeguards (`HolographicIOP.commit`) bind the committer to their models and constraint sets (`BindsToValues`), with $\mathcal E$ and $\mathcal E'$ and the binding error (`bindingError`).
For commitments $C$ and traces $\mathsf{tr}$, the map $(C, \mathsf{tr}) \mapsto (\mathcal E(C, \mathsf{tr}), \mathcal E'(C, \mathsf{tr}))$ is stable (`StableExtractor`) with the stability error. -/
def ExplicitProtocol.IsRefinedKnowledgeSound (P : ExplicitProtocol)
    (E : Commitment → Trace → Option KL.Eval.LanguageModel)
    (E' : Commitment → Trace → Option KL.Eval.ConstraintSet) : Prop :=
  let R := classRelation P.spec
  (P.argument.IsBinding (ignoringHeader E) (ignoringHeader E')
      knowledgeError ∧
    P.argument.IsKnowledgeSound (ignoringHeader E) (ignoringHeader E')
      knowledgeError) ∧
  (P.iop.StringsAreKnowledgeSound P.iop.weights R.IsModel E knowledgeError ∧
    P.iop.StringsAreKnowledgeSound P.iop.safeguard R.AreConstraints E'
      knowledgeError) ∧
  (BindsToValues (P.iop.commit P.iop.weights) P.model E bindingError ∧
    BindsToValues (P.iop.commit P.iop.safeguard) P.constraints E'
      bindingError) ∧
  let both C tr := (E C tr, E' C tr)
  StableExtractor both stabilityError

end Statements.Surface
