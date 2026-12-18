-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). Cf. VCV-io (Copyright (c) 2024, 2025 Devon Tuma; Apache-2.0) for a part.
import Statements.Surface.Adversaries

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Relations on committed secrets.** A _relation_ $\mathcal R$ says what is proved. It has sets of _models_ $M$ and _constraints_ $B$, which are committed, and of _requests_ $r$, with three predicates.

- $\mathsf{Mod}(M)$ and $\mathsf{Con}(B)$ say that $M$ and $B$ are _members_.
- $\mathsf{Val}(M, B, r)$ says that $r$ is _valid_ for $M$ and $B$.

A request $r$ _is satisfied_ for $M$ and $B$, written $\mathsf{Holds}(M, B, r)$, if $\mathsf{Mod}(M) \wedge \mathsf{Con}(B) \wedge \mathsf{Val}(M, B, r)$. -/
structure Relation where
  (Model Constraints Request : Type)
  IsModel : Model → Prop
  AreConstraints : Constraints → Prop
  IsValid : Model → Constraints → Request → Prop
def Relation.Holds (R : Relation)
    (M : R.Model) (B : R.Constraints) (r : R.Request) : Prop :=
  R.IsModel M ∧ R.AreConstraints B ∧ R.IsValid M B r

/-! **Key sets.** A _key set_ $K$ has commit keys (`CommitmentScheme`) $\mathsf{ck}$ for the model and $\mathsf{ck}'$ for the constraints, and for each _key name_ $p$ a _prover key_ $\mathsf{pk}_p$ and a _verifier key_ $\mathsf{vk}_p$:
$$K = \bigl(\mathsf{ck}, \mathsf{ck}', (\mathsf{pk}_p)_p, (\mathsf{vk}_p)_p\bigr).$$ -/
structure KeySet (KeyName CommitKey ProverKey VerifierKey : Type) where
  (modelKey constraintsKey : CommitKey)
  proverKey : KeyName → ProverKey
  verifierKey : KeyName → VerifierKey

/-! **Preprocessing arguments: indexer and verifiers.** We describe a _preprocessing argument_ for a relation (`Relation`) by its parts, which may call the hash function $H$. This card has the deterministic ones, and `BatchArgument.Prover` the committers and the prover.

Keys come from the _indexer_ $\mathcal I^H$. Its output is a key set $K$ (`KeySet`), which holds a commit key $\mathsf{ck}$ for the model and $\mathsf{ck}'$ for the constraints. The indexer is taken as honest, and its work can be repeated from public data. A _batch_ $\vec r = (r_0, \dots, r_{m-1})$ of length $m \in \mathbb N$ has a request or $\bot$, written $r_i$, in each _slot_ $i < m$. Each key name $p$ _supports_ a set $U_p$ of batches.
Commitment schemes (`CommitmentScheme`) $(\mathsf{Open}, \mathsf{CV}, \mathsf{LV})$ for models and $(\mathsf{Open}', \mathsf{CV}', \mathsf{LV}')$ for constraints, on the same sets of commit keys, commitments and proofs.
The _verifier_ $\mathcal V$ takes a key name $p$, a verifier key $\mathsf{vk}$ and commitments $C, C'$, and decides on one request $r$, with the _shared proof_ $\pi$ of a batch and the _private part_ $\sigma$ of its slot: $\mathcal V^H(p, \mathsf{vk}, C, C', r, \pi, \sigma) \in \{0, 1\}$. It reads no commit proof and no link proof.
The _keys_ are the key sets. A prover _publishes_ $\mathsf{pub} = ((C, \pi_{\mathsf c}), (C', \pi'_{\mathsf c}))$, both commitments with their commit proofs $\pi_{\mathsf c}, \pi'_{\mathsf c}$, and at a _renewal_ $\mathsf{ren} = ((D, \lambda), (D', \lambda'))$, new commitments $D, D'$ with link proofs $\lambda, \lambda'$. The check of a renewal is
$$\begin{aligned} &\mathsf{Link}^H(K, C, C', \mathsf{ren}) = \mathsf{LV}^H(\mathsf{ck}, C, D, \lambda) \\ &\qquad\qquad {}\wedge \mathsf{LV}'^H(\mathsf{ck}', C', D', \lambda'). \end{aligned}$$ -/
structure BatchArgument (R : Relation) where
  (KeyName CommitKey ProverKey VerifierKey : Type)
  index : DeterministicAlgorithm
    (KeySet KeyName CommitKey ProverKey VerifierKey)
  Supports : KeyName → (batch : List (Option R.Request)) → Prop
  (Commitment CommitProof : Type)
  model : CommitmentScheme R.Model CommitKey Commitment CommitProof
  constraints :
    CommitmentScheme R.Constraints CommitKey Commitment CommitProof
  (Proof Part : Type)
  verify : KeyName → VerifierKey → (C C' : Commitment) → R.Request →
    Proof → Part → DeterministicAlgorithm Bool
abbrev BatchArgument.Keys {R} (A : BatchArgument R) : Type :=
  KeySet A.KeyName A.CommitKey A.ProverKey A.VerifierKey
abbrev BatchArgument.Published {R} (A : BatchArgument R) : Type :=
  (A.Commitment × A.CommitProof) × A.Commitment × A.CommitProof
def BatchArgument.links {R} (A : BatchArgument R) (keys : A.Keys)
    (C C' : A.Commitment) : A.Published → DeterministicAlgorithm Bool
  | ((D, link), D', link') => do
    pure ((← A.model.links keys.modelKey C D link) &&
      (← A.constraints.links keys.constraintsKey C' D' link'))

/-! **The honest committer and prover.** The _honest committer and prover_ of an argument (`BatchArgument`), in short its _prover_, has sets of _secrets_ $w$ and $g$, which represent models $M_w$ and constraints $B_g$. Its _domain_ $\mathcal D$ is a set of pairs $(w, g)$.
It has four randomized oracle algorithms (`RandomizedAlgorithm`) $\mathcal C$, $\mathcal C'$, $\mathsf{Renew}$, $\mathcal P$, with access to the hash function $H$, and keeps a secret state: $\mathsf{st}$ after $\mathcal C$, then $\mathsf{st}'$, and $\mathsf{st}''$ after a step from $\mathsf{st}'$. Let $\mathsf{ck}, \mathsf{ck}'$ be commit keys, $p$ a key name, $\mathsf{pk}$ a prover key (`KeySet`) and $\vec r$ a batch.

- The committers output a commitment $C$ or $C'$ and a commit proof $\pi_{\mathsf c}$ or $\pi'_{\mathsf c}$, which are published, and a state, which is kept: $\mathcal C^H(\mathsf{ck}, w) \to (C, \pi_{\mathsf c}, \mathsf{st})$ and $\mathcal C'^H(\mathsf{ck}', \mathsf{st}, g) \to (C', \pi'_{\mathsf c}, \mathsf{st}')$.
- $\mathsf{Renew}$ renews both commitments by a renewal $\mathsf{ren}$: $\mathsf{Renew}^H(\mathsf{st}') \to (\mathsf{ren}, \mathsf{st}'')$.
- $\mathcal P$ outputs a shared proof $\pi$ and a private part $\sigma_i$ for each slot $i$: $\mathcal P^H(p, \mathsf{pk}, \mathsf{st}', \vec r) \to (\pi, (\sigma_i)_{i \in \mathbb N}, \mathsf{st}'')$.

Functions $o(\mathsf{st})$ and $o'(\mathsf{st}')$ give openings for the two schemes. -/
structure BatchArgument.Prover {R} (A : BatchArgument R) where
  (Model Constraints : Type)
  model : Model → R.Model
  constraints : Constraints → R.Constraints
  InDomain : Model → Constraints → Prop
  (ModelState State : Type)
  commitModel : A.CommitKey → Model →
    RandomizedAlgorithm ((A.Commitment × A.CommitProof) × ModelState)
  commitConstraints : A.CommitKey → ModelState → Constraints →
    RandomizedAlgorithm ((A.Commitment × A.CommitProof) × State)
  modelOpening : ModelState → A.model.Opening
  constraintsOpening : State → A.constraints.Opening
  renew : State → RandomizedAlgorithm (A.Published × State)
  prove : A.KeyName → A.ProverKey → State →
    (batch : List (Option R.Request)) →
    RandomizedAlgorithm ((A.Proof × ((slot : ℕ) → A.Part)) × State)

/-! **The query bound of a prover.** The prover (`BatchArgument.Prover`) has the _query bound_ $t \in \mathbb N$ if each of its four algorithms makes at most $t$ queries on any input. -/
def BatchArgument.Prover.QueryBound {R}
    {A : BatchArgument R} (prover : A.Prover) (t : ℕ) : Prop :=
  (∀ key w, (prover.commitModel key w).QueryBound t) ∧
  (∀ key state g,
    (prover.commitConstraints key state g).QueryBound t) ∧
  (∀ state, (prover.renew state).QueryBound t) ∧
  ∀ name key state batch, (prover.prove name key state batch).QueryBound t

/-! **Proof bounds.** A _proof bound_ is a pair $\mathsf b = (\mathsf b_{\mathsf{bat}}, \mathsf b_{\mathsf{link}}) \in \mathbb{N}^2$: a number of batches between two renewals, and a number of renewals. It _dominates_ a proof bound $\mathsf b' = (\mathsf b'_{\mathsf{bat}}, \mathsf b'_{\mathsf{link}})$ if $\mathsf b'_{\mathsf{link}} \le \mathsf b_{\mathsf{link}}$ and $\mathsf b'_{\mathsf{bat}} \le \mathsf b_{\mathsf{bat}}$.

Among earlier proving steps (`ProvingStep`), let $n$ be the number of renewal steps, and $n'$ that of batch steps since the last renewal step, or since the start. Then $\mathsf b$ _admits_ the next step $y$ if
$$\begin{cases} n < \mathsf b_{\mathsf{link}} & y \text{ is a renewal step,} \\ n' < \mathsf b_{\mathsf{bat}} & y \text{ is a batch step.} \end{cases}$$ -/
structure ProofBound where
  (batches links : ℕ)
def ProofBound.Covers (bound smaller : ProofBound) : Prop :=
  smaller.links ≤ bound.links ∧ smaller.batches ≤ bound.batches
def ProofBound.Admits {α : Type} (bound : ProofBound)
    (earlier : List (Option α)) : Option α → Prop
  | none => earlier.countP Option.isNone < bound.links
  | some _ => (earlier.rtakeWhile Option.isSome).length < bound.batches

/-! **Proving steps and their responses.** A _proving step_ is a _renewal step_, or a _batch step_ $(p, L)$ with a key name $p$ (`KeySet`) and a list $L$ of _disclosed requests_ with their slots. A _response_ is a renewal (`BatchArgument`), or a shared proof with a list of private parts. The _latest commitments_ after a list of steps with responses are those of its last renewal, or the first ones if there is none. -/
abbrev ProvingStep (KeyName Request : Type) : Type :=
  Option (KeyName × List (ℕ × Request))
@[match_pattern] abbrev ProvingStep.renew {N R} : ProvingStep N R := none
@[match_pattern] abbrev ProvingStep.prove {N R} (name : N)
    (disclosed : List (ℕ × R)) : ProvingStep N R :=
  some (name, disclosed)
abbrev BatchArgument.Response {R} (A : BatchArgument R) : Type :=
  A.Published ⊕ A.Proof × List A.Part
def BatchArgument.latest {R} (A : BatchArgument R) (first : A.Published) :
    List (ProvingStep A.KeyName R.Request × A.Response) → A.Published
  | [] => first
  | (_, .inl renewed) :: later => A.latest renewed later
  | (_, .inr _) :: later => A.latest first later

/-! **The prover of an argument as a prover with a state.** Take an argument (`BatchArgument`) for a relation with validity predicate $\mathsf{Val}$, with supported batches $U_p$ for each key name $p$; its prover (`BatchArgument.Prover`), with algorithms $\mathcal C, \mathcal C', \mathsf{Renew}, \mathcal P$, domain $\mathcal D$ and secrets $w, g$ for a model $M_w$ and constraints $B_g$; and a proof bound $\mathsf b$ (`ProofBound`). In the prover with a state (`StatefulProver`), the secrets are the pairs $(w, g) \in \mathcal D$, and its first algorithm runs $\mathcal C$ on $w$, then $\mathcal C'$ on $g$. An instance $y$ is a proving step (`ProvingStep`), and the witness is a batch $\vec r = (r_0, \dots, r_{m-1})$ of any length $m$.

- A renewal step runs $\mathsf{Renew}$ and returns the renewal.
- A batch step $(p, L)$, with $L$ a list of pairs $(i, r)$ of slot and request, runs $\mathcal P$ on $\vec r$ under $p$ and its prover key, and returns the shared proof $\pi$ and the private parts $\sigma_i$ for $(i, r) \in L$, in order.

$(y, \vec r)$ is admitted if $\mathsf b$ admits $y$ after the earlier steps and, at a batch step, $\vec r \in U_p$, each $r_i \ne \bot$ with $i < m$ has $\mathsf{Val}(M_w, B_g, r_i)$, and each $(i, r) \in L$ has $i < m$ and $r_i = r$. -/
def BatchArgument.Prover.stateful {R}
    {A : BatchArgument R} (prover : A.Prover) (bound : ProofBound) :
    StatefulProver A.Keys A.Published (ProvingStep A.KeyName R.Request)
      A.Response where
  Secrets := {x : prover.Model × prover.Constraints //
    let (w, g) := x; prover.InDomain w g}
  Witness := List (Option R.Request)
  State := prover.State
  start
    | keys, ⟨(w, g), _⟩ => do
      let (first, state) ← prover.commitModel keys.modelKey w
      let (second, state) ←
        prover.commitConstraints keys.constraintsKey state g
      pure ((first, second), state)
  prove
    | _, state, .renew, _ => do
      let (renewed, state) ← prover.renew state
      pure (.inl renewed, state)
    | keys, state, .prove name disclosed, batch => do
      let ((proof, part), state) ←
        prover.prove name (keys.proverKey name) state batch
      let (slots, _) := disclosed.unzip
      pure (.inr (proof, slots.map part), state)
  Admits
    | ⟨(w, g), _⟩, earlier, step, batch =>
      bound.Admits earlier step ∧
      ∀ name disclosed, step = .prove name disclosed →
        A.Supports name batch ∧
        (∀ r, some r ∈ batch →
          R.IsValid (prover.model w) (prover.constraints g) r) ∧
        ∀ slot r, (slot, r) ∈ disclosed → batch[slot]? = some (some r)

/-! **Completeness.** Take an argument (`BatchArgument`) with indexer $\mathcal I$, verifier $\mathcal V$, check $\mathsf{Link}$ of renewals and opening checks and commit verifiers $\mathsf{Open}, \mathsf{CV}$ for models and $\mathsf{Open}', \mathsf{CV}'$ for constraints, and its prover (`BatchArgument.Prover`) with committers $\mathcal C, \mathcal C'$, domain $\mathcal D$ and opening functions $o, o'$. The prover is _complete_ for a proof bound $\mathsf b$ (`ProofBound`) if the following holds for all draws and all hash functions $H$. Let $K = \mathcal I^H$ be the key set, of commit keys $\mathsf{ck}, \mathsf{ck}'$ and verifier keys $\mathsf{vk}_p$ for key names $p$ (`KeySet`).
Take secrets $(w, g) \in \mathcal D$, which represent the model $M_w$ and the constraints $B_g$. After $(C, \pi_{\mathsf c}, \mathsf{st}) \gets \mathcal C^H(\mathsf{ck}, w)$ and $(C', \pi'_{\mathsf c}, \mathsf{st}') \gets \mathcal C'^H(\mathsf{ck}', \mathsf{st}, g)$, these are $1$:
$$\begin{array}{ll} \mathsf{Open}^H(\mathsf{ck}, C, M_w, o(\mathsf{st})), & \mathsf{CV}^H(\mathsf{ck}, C, \pi_{\mathsf c}), \\ \mathsf{Open}'^H(\mathsf{ck}', C', B_g, o'(\mathsf{st}')), & \mathsf{CV}'^H(\mathsf{ck}', C', \pi'_{\mathsf c}). \end{array}$$
Take a possible execution under $H$ and $K$ (`StatefulProver.possibleRuns`) of the prover with a state for $\mathsf b$ (`BatchArgument.Prover.stateful`), for any secrets, with at least one step. Now let $C, C'$ be its first commitments, and $D, D'$ the latest ones before its last step (`ProvingStep`). If this is a renewal step, its response is a renewal $\mathsf{ren}$ with $\mathsf{Link}^H(K, C, C', \mathsf{ren}) = 1$. If it is a batch step $(p, L)$, with $L$ the list of disclosed requests, its response is a shared proof $\pi$ and one private part $\sigma$ for each slot and request $(i, r) \in L$, with $\mathcal V^H(p, \mathsf{vk}_p, D, D', r, \pi, \sigma) = 1$. -/
def BatchArgument.Prover.IsComplete {R} {A : BatchArgument R}
    (prover : A.Prover) (bound : ProofBound) : Prop :=
  ∀ hash : Hash, let keys := A.index.evaluate hash
    (∀ w g, prover.InDomain w g →
      ∀ C π state, ((C, π), state) ∈
        ((prover.commitModel keys.modelKey w).run hash).support →
      ∀ C' π' state', ((C', π'), state') ∈
        ((prover.commitConstraints keys.constraintsKey state g).run
          hash).support →
      ∀ check ∈ [
          A.model.opens keys.modelKey C (prover.model w)
            (prover.modelOpening state),
          A.constraints.opens keys.constraintsKey C' (prover.constraints g)
            (prover.constraintsOpening state'),
          A.model.verify keys.modelKey C π,
          A.constraints.verify keys.constraintsKey C' π'],
        check.evaluate hash = true) ∧
    ∀ secrets first earlier step response,
      (first, earlier ++ [(step, response)]) ∈
        (prover.stateful bound).possibleRuns hash keys secrets →
      let ((C, _), C', _) := first
      let ((D, _), D', _) := A.latest first earlier
      match step, response with
      | .renew, .inl renewed => (A.links keys C C' renewed).evaluate hash = true
      | .prove name disclosed, .inr (proof, parts) =>
        disclosed.length = parts.length ∧
        ∀ slot request part, ((slot, request), part) ∈ disclosed.zip parts →
          (A.verify name (keys.verifierKey name) D D' request proof
            part).evaluate hash = true
      | _, _ => False

/-! **Model and constraint binding.** Take a preprocessing argument (`BatchArgument`) for a relation (`Relation`) with membership predicates $\mathsf{Mod}$ and $\mathsf{Con}$, and extractors $\mathcal E$ for models and $\mathcal E'$ for constraints, which map a commitment and a trace (`Trace`) to a model, or constraints, or $\bot$. They are straightline: they make no queries, and aren't told the key name or the request of a later proof. The argument has _model and constraint binding_ with $\mathcal E, \mathcal E'$ and error $\varepsilon : \mathbb N^2 \to [0, \infty]$ if the following holds under its indexer, with this error.
Both commitment schemes bind the committer to one secret (`CommitmentScheme.IsBinding`), under the commit key $\mathsf{ck}$ for the model (`KeySet`) with $\mathcal E$, and under $\mathsf{ck}'$ for the constraints with $\mathcal E'$.
Their commit proofs are knowledge sound (`CommitmentScheme.HasKnowledgeSoundProofs`) for the sets $\{M : \mathsf{Mod}(M)\}$ of models and $\{B : \mathsf{Con}(B)\}$ of constraints. -/
def BatchArgument.IsBinding {R} (A : BatchArgument R)
    (E : A.Commitment → Trace → Option R.Model)
    (E' : A.Commitment → Trace → Option R.Constraints)
    (ε : (tC tP : ℕ) → ℝ≥0∞) : Prop :=
  (A.model.IsBinding A.index KeySet.modelKey E ε ∧
    A.constraints.IsBinding A.index KeySet.constraintsKey E' ε) ∧
  A.model.HasKnowledgeSoundProofs A.index KeySet.modelKey R.IsModel E ε ∧
  A.constraints.HasKnowledgeSoundProofs A.index KeySet.constraintsKey
    R.AreConstraints E' ε

/-! **Knowledge soundness with an unbounded extractor.** Take a preprocessing argument (`BatchArgument`) for a relation (`Relation`), with indexer $\mathcal I$, commit verifiers $\mathsf{CV}, \mathsf{CV}'$, check $\mathsf{Link}$ of renewals and verifier $\mathcal V$. It is _knowledge sound_ with extractors $\mathcal E$ for models and $\mathcal E'$ for constraints (`BatchArgument.IsBinding`) and error $\varepsilon : \mathbb N^2 \to [0, \infty]$ if the following holds for all $t_{\mathcal C}, t_{\mathcal P} \in \mathbb N$ and adversaries $(\tilde{\mathcal C}, \tilde{\mathcal P})$ (`StatefulAdversary`) with these query bounds.
All algorithms query a hash function $H$.

1. $\mathcal I$ makes a key set $K$ (`KeySet`), with commit keys $\mathsf{ck}, \mathsf{ck}'$ and a verifier key $\mathsf{vk}_p$ for each key name $p$.
2. The trace $\mathsf{tr}$ records the queries and answers of steps 1 and 2 (`afterIndexer`). In step 2, $\tilde{\mathcal C}$ starts from $K$, names commitments $C, C'$, and hands a state $\mathsf{st}$ on.
3. $\tilde{\mathcal P}$, given $\mathsf{st}$, returns commit proofs $\pi_{\mathsf c}, \pi'_{\mathsf c}$, a renewal or $\bot$, written $\mathsf{ren}$, a key name $p$, a request $r$, a shared proof $\pi$ and a private part $\sigma$.

If $\mathsf{ren} = \bot$, put $\mathsf{Link} = 1$ and $(D, D') = (C, C')$. Otherwise let $D, D'$ be the commitments in $\mathsf{ren}$. The verifiers _accept_ if
$$\begin{aligned} &\mathsf{CV}^H(\mathsf{ck}, C, \pi_{\mathsf c}) = \mathsf{CV}'^H(\mathsf{ck}', C', \pi'_{\mathsf c}) = 1, \\ &\mathsf{Link}^H(K, C, C', \mathsf{ren}) = 1, \\ &\mathcal V^H(p, \mathsf{vk}_p, D, D', r, \pi, \sigma) = 1. \end{aligned}$$
Let $M = \mathcal E(C, \mathsf{tr})$ and $B = \mathcal E'(C', \mathsf{tr})$ be the extracted model and constraints, and let $\mathsf{Holds}$, the predicate of satisfied requests, be false if $M = \bot$ or $B = \bot$. The adversary _wins_ if the verifiers accept and $\mathsf{Holds}(M, B, r)$ is false. For a random oracle $H$ it wins with probability at most $\varepsilon(t_{\mathcal C}, t_{\mathcal P})$ (`Pr`). -/
def BatchArgument.IsKnowledgeSound {R} (A : BatchArgument R)
    (E : A.Commitment → Trace → Option R.Model)
    (E' : A.Commitment → Trace → Option R.Constraints)
    (ε : (tC tP : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tC tP : ℕ) (adversary :
      StatefulAdversary A.Keys (A.Commitment × A.Commitment) tC
        (Bounded tP (A.CommitProof × A.CommitProof × Option A.Published ×
          A.KeyName × R.Request × A.Proof × A.Part))),
    Pr (do
        let ((keys, (C, C'), state), tr) ←
          (afterIndexer A.index adversary.firstStage).withTrace
        let (π, π', renewal, name, request, proof, part) ←
          (adversary.secondStage state).val
        let ((D, _), D', _) := renewal.getD ((C, π), C', π')
        let committed ← A.model.verify keys.modelKey C π
        let committed' ←
          A.constraints.verify keys.constraintsKey C' π'
        let checkLinks := renewal.elim (pure true) (A.links keys C C')
        let linked ← checkLinks
        let accepted ← A.verify name (keys.verifierKey name) D D' request
          proof part
        pure (committed = true ∧ committed' = true ∧ linked = true ∧
          accepted = true ∧
          ¬ ∃ M ∈ E C tr, ∃ B ∈ E' C' tr, R.Holds M B request))
      ≤ ε tC tP

end Statements.Surface
