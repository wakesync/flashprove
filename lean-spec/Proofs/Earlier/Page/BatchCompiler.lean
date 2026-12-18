-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Proofs.Earlier.Page.BatchNotion
import Statements.Code.Earlier.Twins
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The compiler: key generator (indexer) and verifiers.** Let $\Pi$ be an IOP (`HolographicProtocol`) and $s$ a model class of an indexed relation. Let $w \mapsto M_w$, $g \mapsto B_g$ and $\phi$ map weights to models, safeguards to constraints, and requests to requests to prove (`ProofRequest`). The _compiler_ gives the following preprocessing argument for $s$ (`BatchArgument`).

The indexer is `HolographicProtocol.generateKeys`, and the key names are the batch layouts $p$. Let $\phi(r) = (x, y, c, b)$, and write $c \| x$ for $x$ with $c$ in front. The key of $p$ supports $\vec r$ if $(0 \| x, y)$ is well formed for $\Pi$ at each $r_i \ne \bot$, and the client requests $(x, y, 0)$ can form a batch at $p$, where $x, y$ are empty at $r_i = \bot$.
The commitment schemes are those of the encodings $S, S'$ (`Encoding.scheme`), along $w \mapsto M_w$ and $g \mapsto B_g$ (`CommitmentScheme.onTensors`). All parties know $\Pi$ and draw $\Sigma$ themselves (`HolographicProtocol.drawString`). A commit proof records an execution of the commit IOP. With the header in front it is a commit string (`Encoding.readProof`). A link verifier accepts if both commitments have one digest and the verifier for link proofs accepts the renewed one (`Encoding.verify`).
$\mathsf V^H((p, \mathsf{ik}), \hat C, \hat C', r, \pi, \sigma) = \mathsf{V}_\Pi^H(p, \mathsf{ik}, \hat C, \hat C', \phi(r), (\pi, \sigma))$, for an index key $\mathsf{ik}$ and commitments with header $\hat C, \hat C'$ (`HolographicProtocol.verifyRequest`). Both working-copy strings and the batch string are shared, and client string and opening are private (`RequestProof`). -/
def HolographicProtocol.compileBatches (P : HolographicProtocol)
    {R : IndexedRelation} (spec : R.Spec) (model : P.Weights → R.Model)
    (constraints : P.Safeguard → R.Constraints)
    (request : R.Request → ProofRequest) : BatchArgument R :=
  let links {Secret} (S : Encoding Secret) ofSafeguard key
      (first renewed : Commitment × Bytes) proof := do
    let ((C, _), (D, _)) := (first, renewed)
    pure (C = D && (← S.verify ofSafeguard (linking := true) P.drawString key
      renewed proof))
  { spec
    KeyName := P.BatchLayout, CommitKey := IndexKey
    ProverKey := P.BatchLayout × CommittedIndex
    VerifierKey := P.BatchLayout × IndexKey
    index := P.generateKeys
    Serves p batch :=
      (∀ r, some r ∈ batch →
        P.WellFormed (0 :: (request r).prompt) (request r).output) ∧
      P.Admitted p (batch.map fun slot => slot.elim ⟨[], [], 0⟩ fun r =>
        ⟨(request r).prompt, (request r).output, 0⟩)
    Commitment := Commitment × Bytes
    CommitProof := Bytes
    model := (P.weights.scheme (ofSafeguard := false) P.drawString).onTensors
      model
    constraints :=
      (P.safeguard.scheme (ofSafeguard := true) P.drawString).onTensors
        constraints
    linksModel := links P.weights (ofSafeguard := false)
    linksConstraints := links P.safeguard (ofSafeguard := true)
    Proof := Bytes × Bytes × Bytes
    Part := Bytes × Bytes
    verify := fun (p, key) cm cm' r (copy, copy', batch) (slotString, opening) =>
      P.verifyRequest p key cm cm' (request r)
        ⟨copy, copy', batch, slotString, opening⟩ }

/-! **The compiler: the provider.** Let honest provers (`HonestProvers`) and a map $\mathsf{join} \colon \mathcal T^2 \to \mathcal T$ be given. This provider (`BatchArgument.Provider`) has all pairs $(w, g)$ in its domain. It computes commit outputs and proofs with $\bar H$ (`decides`).

It draws $\rho_1 \in \mathcal T$ and a table of salts $T$ (`drawSalts`, $l = 32$). With $\mathsf{EP}(w, \rho_1, \bot)$, and $T$ for both tables, it computes the _commit output_ of $w$ (`Encoding.commitOutput`), making the index of the commit proof again. It publishes the split commit string (`Encoding.split`).
It draws $\rho_2, T_2$ likewise and puts $\rho = \mathsf{join}(\rho_1, \rho_2)$ and $T'(i, j, j') = T_2(4 + i, j, j')$. It does the same for $g$, with $\mathsf{EP}'(w, g, \rho, \bot)$ and $T'$. It keeps $w, g, \rho$, both commit outputs, and the table $T^*$ that is $T$ at $i < 4$ and $T_2$ at $i \ge 4$.
The openings are $(w, (\omega, T))$ and $(g, (\omega', T'))$, with $\omega, \omega'$ from these encoding provers.
It draws $\rho' \in \mathcal T'$ and new salts $T_3$ ($l = 32$), computes the commit outputs for $w, g, \rho, \rho', T^*, T_3$ (`HonestProvers.commitOutputs`), which replace the kept ones, and publishes the split link proofs. Before the first renewal, $\rho' = \bot$.
Let $\mathsf{pk} = (p, \mathsf{ci})$. For $\phi(r_i) = (x, y, c, b)$ (`HolographicProtocol.compileBatches`) let $m_i = (c \| x, y)$, and $m_i = ((0), ())$ at $r_i = \bot$. It draws $\tau$ for $p$ and new salts ($l = 40$), and proves $\vec m$ with $\mathsf{OP}_p(w, g, \rho, \rho', \tau, \vec m)$ (`HolographicProtocol.proveBatch`), from the kept commit outputs. Their working-copy strings go into the shared proof. It refuses no request and doesn't count proving steps, which an implemented provider has to do. -/
def HolographicProtocol.batchProvider (P : HolographicProtocol)
    {R : IndexedRelation} {spec : R.Spec} {model constraints request}
    (H : HonestProvers P) (join : H.Tape → H.Tape → H.Tape) :
    (P.compileBatches spec model constraints request).Provider :=
  let later (salts : Salts) : Salts :=
    fun (group, index) => salts (4 + group, index)
  { Model := P.Weights, Constraints := P.Safeguard
    model, constraints, Holds _ _ := True
    ModelState := P.Weights × H.Tape × Salts × CommitOutput
    commitModel _ w := do
      let ρ ← H.sampleTape
      let salts ← drawSalts 32
      let made ← withWorkFallback do
        P.weights.commitOutput (ofSafeguard := false)
          (linking := false) (← P.drawString) w
          (H.modelCommitter w ρ none) salts salts
      pure (P.weights.split made.commitment made.proof, w, ρ, salts, made)
    State := P.Secrets × (H.Tape × Salts) × Option H.LinkTape ×
      ForBoth CommitOutput
    commitConstraints := fun _ (w, first, old, made) g => do
      let ρ := join first (← H.sampleTape)
      let new ← drawSalts 32
      let made' ← withWorkFallback do
        P.safeguard.commitOutput (ofSafeguard := true)
          (linking := false) (← P.drawString) g
          (H.safeguardCommitter (w, g) ρ none) (later new) (later new)
      let salts : Salts := fun (group, index) =>
        (if group < 4 then old else new) (group, index)
      pure (P.safeguard.split made'.commitment made'.proof,
        (w, g), (ρ, salts), none, made, made')
    modelOpening := fun (w, ρ, salts, _) =>
      (w, (H.modelCommitter w ρ none).randomness, salts)
    constraintsOpening := fun (x, (ρ, salts), _) =>
      (x.safeguard, (H.safeguardCommitter x ρ none).randomness, later salts)
    renew := fun (x, (ρ, salts), _) => do
      let ρ' := some (← H.sampleLinkTape)
      let (made, made') ← withWorkFallback
        (H.commitOutputs x ρ ρ' salts (← drawSalts 32))
      pure ((P.weights.split made.commitment made.proof,
          P.safeguard.split made'.commitment made'.proof),
        x, (ρ, salts), ρ', made, made')
    prove := fun (p, index) (x, (ρ, salts), ρ', made) batch => do
      let messages := batch.map fun slot => slot.elim ([0], []) fun r =>
        let r := request r; (r.score :: r.prompt, r.output)
      let τ ← H.sampleBatchTape p
      let (string, parts) ← withWorkFallback
        (P.proveBatch p index made messages
          (H.onlineProver p x ρ ρ' τ messages) (← drawSalts 40))
      pure (((made.weights.copy, made.safeguard.copy, string), parts),
        x, (ρ, salts), ρ', made) }

variable {claim : ProtocolClaim}

/-! **The argument of a protocol.** Let $P = (\Pi, \mu, \mu', \mathcal P)$ be a protocol whose claim has the model class $s$. Its _argument_ is the compiled IOP (`HolographicProtocol.compileBatches`)
$$\operatorname{Arg}(P) = \operatorname{Compile}(\Pi, s, \mu, \mu', \mathsf{enc}_s)$$
in the relation of model classes (`classRelation`), with the encoding $\mathsf{enc}_s$ of requests (`encode`). -/
def ExplicitProtocol.batchArgument (P : ExplicitProtocol claim) :
    BatchArgument classRelation :=
  P.iop.compileBatches claim.spec P.model P.constraints (encode claim.spec)

/-! **Specified providers.** The _specified providers_ of $P = (\Pi, \mu, \mu', \mathcal P)$ form the set $\{\operatorname{Prov}_\Pi(\Phi, \mathsf{join}) : (\Phi, \mathsf{join}) \in \mathcal P\}$ of providers (`HolographicProtocol.batchProvider`) for $\operatorname{Arg}(P)$. -/
def ExplicitProtocol.batchProviders (P : ExplicitProtocol claim) :
    Set P.batchArgument.Provider :=
  {provider | ∃ x ∈ P.provers, provider = P.iop.batchProvider x.provers x.join}

/-! **Extractors on digests.** For digests $C, C'$ and query logs $Q$, let $\mathcal E(C, Q)$ be a model or $\bot$, and $\mathcal E'(C', Q)$ a constraint set or $\bot$. A commitment of $\operatorname{Arg}(P)$ (`ExplicitProtocol.batchArgument`) is a digest with a header. The _extractors on digests_ (`BatchArgument.Extractor`) are
$$((C, \mathsf{hd}), Q) \mapsto \mathcal E(C, Q), \qquad ((C', \mathsf{hd}'), Q) \mapsto \mathcal E'(C', Q).$$ -/
def ExplicitProtocol.batchExtractor {claim} (P : ExplicitProtocol claim)
    (E : Commitment → Trace → Option KL.Eval.LanguageModel)
    (E' : Commitment → Trace → Option KL.Eval.ConstraintSet) :
    P.batchArgument.Extractor :=
  ⟨fun (C, _) => E C, fun (C', _) => E' C'⟩

/-! **Binding and soundness of published protocols.** For each name $\nu$, with model class $s_\nu$, let $\mathcal E_\nu$ map a digest and a query log to a model or $\bot$, and $\mathcal E'_\nu$ to a constraint set or $\bot$. The protocols _bind and are sound_ with these functions if the following holds, where $\varepsilon$ is the soundness error for one proof (`soundnessErrorForOne`) and $\delta$ the binding error (`fixedBindingError`).
The argument of each protocol (`ExplicitProtocol.batchArgument`) is binding and sound (`BatchArgument.Extractor.Binding`, `BatchArgument.Extractor.Sound`) with the extractors on digests (`ExplicitProtocol.batchExtractor`) and error $\varepsilon$. These are also rarely fooled (`BatchArgument.Extractor.RarelyFooled`) by commit strings $u$ under any commit key (`Encoding.passes`): for $\mathcal A, \mathcal A'$ with at most $n, n'$ queries,
a commit string passes for $C$, and no member is extracted, with probability at most the error for one proof,
where $C, C'$ are the digests and $\mathsf{Mod}(s, \bot)$ is false, and likewise for the safeguard with $C'$, $\mathsf{Con}$ and $\mathcal E'_\nu$.
The commitments to weights and to safeguards (`HolographicProtocol.commit`, `HolographicProtocol.commitSafeguard`) are binding to their models and constraint sets (`BindsTo`), with $\mathcal E_\nu$, $\mathcal E'_\nu$ and error $\delta$.
These functions are sound for many proofs (`PublishedProtocols.SoundForManyProofs`), with the error for several commitments (`errorForManyCommitments`).
Each map $(C, Q) \mapsto (\mathcal E_\nu(C, Q), \mathcal E'_\nu(C, Q))$ is stable (`IsStable`) with error $\delta$.
Let $c_\nu, c'_\nu$ be the commitment numbers (`ProtocolClaim`), and $v_\nu$ the number of the model variant that the class definition names, or $\bot$ (`KL.Dsl.Model`). Write $M \sim M'$ if both are in bf16 and one is a model variant of the other (`KL.Eval.Bf16.variant`). For all $\nu, \nu', C, Q$, models $M, M'$ and constraint sets $B, B'$,
$$\begin{array}{l}c_\nu=c_{\nu'}\wedge\mathcal E_\nu(C,Q)=M\wedge\mathcal E_{\nu'}(C,Q)=M'\\ \qquad\implies M=M'\vee(v_\nu\ne v_{\nu'}\wedge M\sim M'),\\ c'_\nu=c'_{\nu'}\wedge\mathcal E'_\nu(C,Q)=B\wedge\mathcal E'_{\nu'}(C,Q)=B'\implies B=B'.\end{array}$$ -/
def PublishedProtocols.AreBindingAndSound (S : PublishedProtocols)
    (E : Published → Commitment → Trace → Option KL.Eval.LanguageModel)
    (E' : Published → Commitment → Trace → Option KL.Eval.ConstraintSet) :
    Prop :=
  (∀ name, let P := S.protocol name
    let X := P.batchExtractor (E name) (E' name)
    let (s, ε) := (name.claim.spec, soundnessErrorForOne)
    (X.Binding ε ∧ X.Sound ε ∧
    X.RarelyFooled ε (fun _ (C, _) _ => P.iop.weights.passes
        (ofSafeguard := false) P.iop.drawString C)
      (fun model _ _ => ¬ ∃ M ∈ model, KL.Eval.IsMember s M) ∧
    X.RarelyFooled ε (fun _ _ (C', _) => P.iop.safeguard.passes
        (ofSafeguard := true) P.iop.drawString C')
      fun _ constraints _ =>
        ¬ ∃ B ∈ constraints, classRelation.AreConstraints s B) ∧
    BindsTo P.iop.commit P.model (E name) fixedBindingError ∧
    BindsTo P.iop.commitSafeguard P.constraints (E' name)
      fixedBindingError) ∧
  S.SoundForManyProofs E E' errorForManyCommitments ∧
  (∀ name,
    IsStable (fun C Q => (E name C Q, E' name C Q)) fixedBindingError) ∧
  ∀ name name' C Q,
    let (c, c') := (name.claim, name'.claim)
    let Varies (M M' : KL.Eval.LanguageModel) :=
      ∃ N context softmax, M = .bf16 N ∧
        M' = .bf16 (KL.Eval.Bf16.variant N context softmax)
    (c.commitments.weights = c'.commitments.weights →
      ∀ M ∈ E name C Q, ∀ M' ∈ E name' C Q,
        M = M' ∨ c.definition.proves ≠ c'.definition.proves ∧
          (Varies M M' ∨ Varies M' M)) ∧
    (c.commitments.safeguard = c'.commitments.safeguard →
      ∀ B ∈ E' name C Q, ∀ B' ∈ E' name' C Q, B = B')

/-! **The argument of a same-weights protocol.** The _argument_ of $T$ is $\Pi$ compiled (`HolographicProtocol.compileBatches`) for the relation of equal models (`equalModels`) with $\mu$ and $\mu'$, except that each key supports one batch, which has the empty request alone (`emptyRequest`). -/
def ExplicitSameWeights.batchArgument (T : ExplicitSameWeights) :
    BatchArgument equalModels :=
  { T.iop.compileBatches (R := equalModels) () T.model T.reference id with
    Serves _ batch := batch = [some emptyRequest] }

/-! **Specified providers of same-weights proofs.** The _specified providers_ are the providers (`HolographicProtocol.batchProvider`) of the honest provers of the protocol, on its domain. They don't renew: $\mathsf{Renew}$ returns zero digests and empty strings. -/
def ExplicitSameWeights.batchProviders (T : ExplicitSameWeights) :
    Set T.batchArgument.Provider :=
  {provider | ∃ x ∈ T.provers, provider =
    { T.iop.batchProvider (R := equalModels) (spec := ()) (model := T.model)
        (constraints := T.reference) (request := id) x.provers x.join with
      Holds w m := (w, m) ∈ T.domain
      renew state := let empty := ((0, []), []); pure ((empty, empty), state) }}

end Statements
