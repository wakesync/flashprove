-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
  KL/KeyedNotion.lean -- a preprocessing commit-and-prove argument with zero knowledge, in the random oracle model.

  Public inputs fix the computation, and an honest indexer makes keys for it. A provider commits to two secrets, model and safeguards,
  proves once that each is well formed, and then proves requests one by one. Links are an extension on top.
  The notion and the syntax of its steps are taken from a proposal by the authors named in CREDITS.md, "Further work". Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
  Definitions only. Oracle, algorithms, traces, views and distance are those of ZKCP/Definitions.lean.

  Limits. No running time and no size is stated, and an error of 1 or more makes its inequality empty.
  The scheme picks the public parameters, and with them the relation; that it is the spec's needs a theorem of its own. Every step may read them in full, so keys may be bare names.
  Inputs, parameters and an honest provider's secrets are fixed before the oracle. Where the indexer refuses, the games say nothing.
  All keys are public, but nothing forbids the indexer to drop a trapdoor, and the simulator makes the keys. Only the keys of one run of the indexer share a commitment.
  All properties speak of one pair of commitments with one count: no change of safeguards, no second commitment, no commitments or proofs of others.
  The secrets are fixed once both commitments are named; nothing compares extractions at two times, and no opening is extracted.
  There is no witness: key and request are read in full. The prover keeps state and can't refuse; only right requests within the budget are asked, in one run.
  Extractor and simulator may depend on the argument. A game on a cheating provider has one proof. Nothing asks that secrets, right or wrong requests, or links exist.
-/
import ZKCP.Definitions
noncomputable section
set_option autoImplicit false
open scoped ENNReal

namespace CommitAndProve.Preprocessing

/-! ## Relation and syntax, at fixed public parameters -/

/-- Model and Safeguards are the well-formed secrets under the inputs. One run of the indexer makes a pair of keys for each name in Key.
The name of the key in use is never hidden. The properties below say no more than the relation does, so a reader has to check it. -/
structure Relation (Key Model Safeguards Request Shown : Type) where
  /-- The request is right for this model and these safeguards, under this key. -/
  holds : Key → Model → Safeguards → Request → Prop
  /-- The key has room for the request. The honest provider is asked for no other; soundness doesn't read this. -/
  takes : Key → Request → Prop
  /-- What a proof may show beyond its request. The notion proper has Shown := Unit; anything else weakens zero knowledge by this value. -/
  shown : Key → Model → Safeguards → Request → Shown

structure Argument (lam : ℕ) (Key Model Safeguards Request : Type) where
  (ModelKey SafeguardsKey ProverKey VerifierKey : Type)
  (Commitment CommitProof Proof : Type)
  /-- The provider's state after the first commitment, and after both. -/
  (ModelState State : Type)
  /-- The randomness that opens a commitment. -/
  (ModelCoins SafeguardsCoins : Type)
  /-- Step 3. The indexer is honest. It may refuse its inputs; then there are no keys, and nothing is committed or accepted. -/
  index : OracleAlgorithm lam (Option ((ModelKey × SafeguardsKey) × (Key → ProverKey × VerifierKey)))
  /-- Step 4. The model is committed without sight of the safeguards. The second call may read the state of the first. -/
  commitModel : ModelKey → Model → OracleAlgorithm lam (Commitment × CommitProof × ModelState)
  commitSafeguards : SafeguardsKey → ModelState → Safeguards → OracleAlgorithm lam (Commitment × CommitProof × State)
  /-- What it means to open a commitment, and the openings that the provider holds. No step of the protocol runs these. -/
  opensModel : ModelKey → Commitment → Model → ModelCoins → OracleAlgorithm lam Bool
  opensSafeguards : SafeguardsKey → Commitment → Safeguards → SafeguardsCoins → OracleAlgorithm lam Bool
  modelCoins : ModelState → ModelCoins
  safeguardsCoins : State → SafeguardsCoins
  /-- Step 5. It takes no name of a key, so one check serves all keys of this run. -/
  verifyModel : ModelKey → Commitment → CommitProof → OracleAlgorithm lam Bool
  verifySafeguards : SafeguardsKey → Commitment → CommitProof → OracleAlgorithm lam Bool
  /-- Step 6. -/
  prove : ProverKey → State → Request → OracleAlgorithm lam (Proof × State)
  /-- Step 7. It reads both commitments, and no commit proof. -/
  verify : VerifierKey → Commitment → Commitment → Request → Proof → OracleAlgorithm lam Bool

/-- Which request the commitments still serve, after those that they have served. The experiments ask for no others; what the provider does then isn't stated. -/
abbrev Budget (Key Request : Type) : Type := List (Key × Request) → Key × Request → Prop

/-- N requests in all, whatever their keys. -/
def upTo {Key Request : Type} (N : ℕ) : Budget Key Request := fun served _ => served.length < N

variable {lam : ℕ} {Key Model Safeguards Request Shown : Type}
variable (R : Relation Key Model Safeguards Request Shown) (A : Argument lam Key Model Safeguards Request) (budget : Budget Key Request)

abbrev Argument.Keys : Type := (A.ModelKey × A.SafeguardsKey) × (Key → A.ProverKey × A.VerifierKey)
/-- Both commitments with their commit proofs, the model's first. -/
abbrev Argument.Published : Type := (A.Commitment × A.CommitProof) × (A.Commitment × A.CommitProof)

/-- Helper. Run the indexer, and go on if it gives keys. -/
def Argument.withKeys {α : Type} (rest : A.Keys → OracleAlgorithm lam α) : OracleAlgorithm lam (Option α) :=
  A.index.bind fun
    | none => .pure none
    | some keys => (rest keys).bind fun out => .pure (some out)

/-- Helper. The same, with the indexer's trace. -/
def Argument.withKeysAndTrace {α : Type} (rest : A.Keys → Trace lam → OracleAlgorithm lam α) : OracleAlgorithm lam (Option α) :=
  A.index.withTrace.bind fun
    | (none, _) => .pure none
    | (some keys, trace) => (rest keys trace).bind fun out => .pure (some out)

/-- The indexer takes these inputs. Without this the properties below say nothing. -/
def Argument.GivesKeys : Prop := ∀ f, PrCoins f A.index {none} = 0

/-! ## Binding and soundness -/

/-- It reads a commit key, the commitment and a trace, and takes no name of a key. The trace is the indexer's, followed by that of the stage that names both commitments. -/
structure Extractor where
  model : A.ModelKey → A.Commitment → Trace lam → Option Model
  safeguards : A.SafeguardsKey → A.Commitment → Trace lam → Option Safeguards

/-- Helper. A cheating provider names both commitments with tC queries, and then gives an answer with tP queries. With chance at most ε tC tP
the judge says yes to an answer that is wrong for the extracted values. -/
def CheatsAtMost (E : Extractor A) {Answer : Type}
    (judge : A.Keys → A.Commitment → A.Commitment → Answer → OracleAlgorithm lam Bool)
    (Wrong : Option Model → Option Safeguards → Answer → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (tC tP : ℕ) (St : Type) (committer : A.Keys → OracleAlgorithm lam (A.Commitment × A.Commitment × St))
    (prover : St → OracleAlgorithm lam Answer),
    (∀ keys, (committer keys).QueryBound tC) → (∀ st, (prover st).QueryBound tP) →
      Pr (A.withKeysAndTrace fun keys first => do
          let ((cm, cm', st), trace) ← (committer keys).withTrace
          let answer ← prover st
          let yes ← judge keys cm cm' answer
          pure (yes, E.model keys.1.1 cm (first ++ trace), E.safeguards keys.1.2 cm' (first ++ trace), answer))
        (fun _ => {out | ∃ o ∈ out, o.1 = true ∧ Wrong o.2.1 o.2.2.1 o.2.2.2}) ≤ ε tC tP

/-- **Binding.** If a commit proof passes, a well-formed secret is extracted; and any opening to a well-formed secret, with or without a commit proof, is to the extracted one.
The first two clauses have content only for the named extractor: one that never fails meets them. -/
structure Binding (E : Extractor A) (ε : ℕ → ℕ → ℝ≥0∞) : Prop where
  modelIsMember : CheatsAtMost A E (fun keys cm _ (π : A.CommitProof) => A.verifyModel keys.1.1 cm π) (fun model _ _ => model = none) ε
  safeguardsAreMember : CheatsAtMost A E (fun keys _ cm' (π : A.CommitProof) => A.verifySafeguards keys.1.2 cm' π) (fun _ safeguards _ => safeguards = none) ε
  oneModel : CheatsAtMost A E (fun keys cm _ (x : Model × A.ModelCoins) => A.opensModel keys.1.1 cm x.1 x.2) (fun model _ x => model ≠ some x.1) ε
  oneSafeguards : CheatsAtMost A E (fun keys _ cm' (x : Safeguards × A.SafeguardsCoins) => A.opensSafeguards keys.1.2 cm' x.1 x.2) (fun _ safeguards x => safeguards ≠ some x.1) ε

/-- Helper. Steps 5 and 7. -/
def Argument.acceptsAll (keys : A.Keys) (cm cm' : A.Commitment) (x : Key × (A.CommitProof × A.CommitProof) × Request × A.Proof) : OracleAlgorithm lam Bool := do
  let a ← A.verifyModel keys.1.1 cm x.2.1.1
  let b ← A.verifySafeguards keys.1.2 cm' x.2.1.2
  let c ← A.verify (keys.2 x.1).2 cm cm' x.2.2.1 x.2.2.2
  pure (a && b && c)

/-- **Soundness.** If both commit proofs and the proof pass, the request is right for the extracted model and safeguards. The prover picks the key, and only that key's claim follows. -/
def Soundness (E : Extractor A) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  CheatsAtMost A E A.acceptsAll (fun model safeguards x => ¬∃ m ∈ model, ∃ s ∈ safeguards, R.holds x.1 m s x.2.2.1) ε

/-! ## The honest provider and the verifier that watches it -/

/-- Keys, commitments with their proofs, the requests with their keys and proofs, the verifier's trace and coins. -/
abbrev Argument.View : Type := CommitAndProve.View lam (A.Keys × A.Published) (Key × Request) A.Proof
abbrev Argument.Watcher : Type := A.Keys × A.Published → AdvVerifier lam (Key × Request) A.Proof
/-- It picks key and request from the whole view, or ends the experiment. It is chosen after model and safeguards, and has no coins. -/
abbrev Argument.Environment : Type := A.View → Option (Key × Request)

/-- It asks only for right requests, under keys that take them, within the budget. -/
def Fair (model : Model) (safeguards : Safeguards) (Z : A.Environment) : Prop :=
  ∀ view x, Z view = some x → R.holds x.1 model safeguards x.2 ∧ R.takes x.1 x.2 ∧ budget (view.sessions.map (·.1)) x

def realLoop (Z : A.Environment) : AdvVerifier lam (Key × Request) A.Proof → A.View → A.State → OracleAlgorithm lam A.View
  | .halt, v, _ => pure v
  | .query q k, v, st => .query q fun r => realLoop Z (k r) { v with trace := v.trace ++ [(q, r)] } st
  | .sample m k, v, st => .sample m fun r => realLoop Z (k r) { v with coins := v.coins ++ [r.val] } st
  | .request k, v, st =>
      match Z v with
      | none => pure v
      | some x => (A.prove (v.ivk.1.2 x.1).1 st x.2).bind fun out =>
          realLoop Z (k x out.1) { v with sessions := v.sessions ++ [(x, out.1)] } out.2

def realExp (model : Model) (safeguards : Safeguards) (V : A.Watcher) (Z : A.Environment) : OracleAlgorithm lam (Option A.View) :=
  A.withKeys fun keys => do
    let (cm, π, st) ← A.commitModel keys.1.1 model
    let (cm', π', st) ← A.commitSafeguards keys.1.2 st safeguards
    let start := (keys, (cm, π), (cm', π'))
    realLoop A Z (V start) ⟨start, [], [], []⟩ st

/-- Helper. With this oracle the check says yes, whatever its coins. -/
def Passes (f : Oracle lam) (check : OracleAlgorithm lam Bool) : Prop := PrCoins f check {false} = 0

/-- Both commit proofs pass, and every proof passes under its key. -/
def Served (f : Oracle lam) (v : A.View) : Prop :=
  let (keys, (cm, π), (cm', π')) := v.ivk
  (Passes f (A.verifyModel keys.1.1 cm π) ∧ Passes f (A.verifySafeguards keys.1.2 cm' π')) ∧
  ∀ session ∈ v.sessions, Passes f (A.verify (keys.2 session.1.1).2 cm cm' session.1.2 session.2)

/-- The provider commits, and opens both commitments to its secrets with the coins that it holds. -/
def openExp (model : Model) (safeguards : Safeguards) : OracleAlgorithm lam (Option Bool) :=
  A.withKeys fun keys => do
    let (cm, _, st) ← A.commitModel keys.1.1 model
    let (cm', _, st') ← A.commitSafeguards keys.1.2 st safeguards
    let a ← A.opensModel keys.1.1 cm model (A.modelCoins st)
    let b ← A.opensSafeguards keys.1.2 cm' safeguards (A.safeguardsCoins st')
    pure (a && b)

/-- **Completeness.** Honest commitments open to the provider's secrets, which binding then makes the extracted ones; and all requests that the commitments serve are proved, with each oracle. -/
structure Completeness (α : ℝ≥0∞) : Prop where
  opens : ∀ model safeguards, Pr (openExp A model safeguards) (fun _ => {some false}) ≤ α
  serves : ∀ model safeguards (V : A.Watcher) Z, Fair R A budget model safeguards Z →
    ∀ f, PrCoins f (realExp A model safeguards V Z) {out | ∃ v ∈ out, ¬Served A f v} ≤ α

/-- It gets neither model nor safeguards. It makes keys and commitments, answers the oracle, and makes each proof from key, request and the shown value. -/
structure Simulator (Shown : Type) where
  State : Type
  start : PMF (Option ((A.Keys × A.Published) × State))
  answer : State → RandomOracleDomain → PMF (Digest lam × State)
  prove : State → Key × Request → Shown → PMF (A.Proof × State)

def idealLoop (S : Simulator A Shown) (shown : Key × Request → Shown) (Z : A.Environment) :
    AdvVerifier lam (Key × Request) A.Proof → A.View → S.State → PMF A.View
  | .halt, v, _ => PMF.pure v
  | .query q k, v, st => (S.answer st q).bind fun out => idealLoop S shown Z (k out.1) { v with trace := v.trace ++ [(q, out.1)] } out.2
  | .sample m k, v, st => (PMF.uniformOfFintype (Fin (m + 1))).bind fun r => idealLoop S shown Z (k r) { v with coins := v.coins ++ [r.val] } st
  | .request k, v, st =>
      match Z v with
      | none => PMF.pure v
      | some x => (S.prove st x (shown x)).bind fun out =>
          idealLoop S shown Z (k x out.1) { v with sessions := v.sessions ++ [(x, out.1)] } out.2

def idealExp (S : Simulator A Shown) (model : Model) (safeguards : Safeguards) (V : A.Watcher) (Z : A.Environment) : PMF (Option A.View) :=
  S.start.bind fun
    | none => PMF.pure none
    | some (start, st) => (idealLoop A S (fun x => R.shown x.1 model safeguards x.2) Z (V start) ⟨start, [], [], []⟩ st).map some

/-- **Zero knowledge**, against a verifier with t queries, over all requests that a pair of commitments serves. The simulator answers each query one way. -/
def ZeroKnowledge (S : Simulator A Shown) (ζ : ℕ → ℝ≥0∞) : Prop :=
  ∀ model safeguards (t : ℕ) (V : A.Watcher) Z, Fair R A budget model safeguards Z → (∀ start, (V start).QueryBound t) →
    SD (fun T => Pr (realExp A model safeguards V Z) fun _ => T) (fun T => prob (idealExp R A S model safeguards V Z) T) ≤ ζ t ∧
    prob (idealExp R A S model safeguards V Z) {out | ∃ v ∈ out, ¬v.trace.Consistent} = 0

/-- **The primitive** at fixed public parameters, with extractor and simulator named. -/
structure IsArgument (E : Extractor A) (S : Simulator A Shown) (α : ℝ≥0∞) (β ε : ℕ → ℕ → ℝ≥0∞) (ζ : ℕ → ℝ≥0∞) : Prop where
  completeness : Completeness R A budget α
  binding : Binding A E β
  soundness : Soundness R A E ε
  zeroKnowledge : ZeroKnowledge R A budget S ζ

/-! ## Extension: linking -/

/-- A link is meant to be a fresh working copy of both commitments, with a proof that it holds the same secrets, so that more requests can be served. -/
structure Linking where
  (Link LinkProof : Type)
  renew : A.ModelKey × A.SafeguardsKey → A.State → OracleAlgorithm lam (Link × LinkProof × A.State)
  /-- It takes no name of a key, so one check serves all keys of this run. -/
  verifyLink : A.ModelKey × A.SafeguardsKey → A.Commitment → A.Commitment → Link → LinkProof → OracleAlgorithm lam Bool
  /-- Step 7 on a link. -/
  verifyOn : A.VerifierKey → A.Commitment → A.Commitment → Link → Request → A.Proof → OracleAlgorithm lam Bool

variable {A} in
def Argument.Keys.withCommitKeys (keys : A.Keys) : (A.ModelKey × A.SafeguardsKey) × (Key → ((A.ModelKey × A.SafeguardsKey) × A.ProverKey) × (A.ModelKey × A.SafeguardsKey) × A.VerifierKey) :=
  (keys.1, fun key => ((keys.1, (keys.2 key).1), keys.1, (keys.2 key).2))

variable {A} in
/-- The same steps with one more kind of request: none asks for a link. A proof comes with the latest link, if there is one. All keys also hold the commit keys. -/
def Linking.argument (L : Linking A) : Argument lam Key Model Safeguards (Option Request) :=
  { A with
    ProverKey := (A.ModelKey × A.SafeguardsKey) × A.ProverKey
    VerifierKey := (A.ModelKey × A.SafeguardsKey) × A.VerifierKey
    Proof := (L.Link × L.LinkProof) ⊕ (Option (L.Link × L.LinkProof) × A.Proof)
    State := Option (L.Link × L.LinkProof) × A.State
    index := A.index.bind fun keys => .pure (keys.map Argument.Keys.withCommitKeys)
    commitSafeguards := fun ck st safeguards => (A.commitSafeguards ck st safeguards).bind fun out => .pure (out.1, out.2.1, none, out.2.2)
    safeguardsCoins := fun st => A.safeguardsCoins st.2
    prove := fun pk st => fun
      | none => (L.renew pk.1 st.2).bind fun out => .pure (.inl (out.1, out.2.1), some (out.1, out.2.1), out.2.2)
      | some request => (A.prove pk.2 st.2 request).bind fun out => .pure (.inr (st.1, out.1), st.1, out.2)
    verify := fun vk cm cm' => fun
      | none, .inl link => L.verifyLink vk.1 cm cm' link.1 link.2
      | some request, .inr (none, π) => A.verify vk.2 cm cm' request π
      | some request, .inr (some link, π) => (L.verifyLink vk.1 cm cm' link.1 link.2).bind fun a =>
          (L.verifyOn vk.2 cm cm' link.1 request π).bind fun b => .pure (a && b)
      | _, _ => .pure false }

variable {A} in
/-- The same extractor: it reads the first commitments alone. -/
def Linking.extractor (L : Linking A) (E : Extractor A) : Extractor L.argument := ⟨E.model, E.safeguards⟩

variable {A} in
/-- A simulator with one more move: it makes a link, and is told nothing for it. -/
structure Linking.Simulator (L : Linking A) (Shown : Type) extends Preprocessing.Simulator A Shown where
  renew : State → PMF ((L.Link × L.LinkProof) × State)

variable {A} in
def Linking.Simulator.linked {L : Linking A} (S : L.Simulator Shown) : Preprocessing.Simulator L.argument (Option Shown) where
  State := Option (L.Link × L.LinkProof) × S.State
  start := S.start.map (Option.map fun started => ((started.1.1.withCommitKeys, started.1.2), none, started.2))
  answer st q := (S.answer st.2 q).map fun out => (out.1, st.1, out.2)
  prove st := fun
    | (key, some request), some shown => (S.prove st.2 (key, request) shown).map fun out => (.inr (st.1, out.1), st.1, out.2)
    | _, _ => (S.renew st.2).map fun out => (.inl out.1, some out.1, out.2)

/-- A link claims nothing of its own and shows nothing. Its worth is that later requests are right for the model and safeguards of the first commitments. -/
def Relation.withLinks : Relation Key Model Safeguards (Option Request) (Option Shown) where
  holds key model safeguards request := ∀ r ∈ request, R.holds key model safeguards r
  takes key request := ∀ r ∈ request, R.takes key r
  shown key model safeguards request := request.map (R.shown key model safeguards)

/-- At most `links` links, N requests before the first and after each, and `turns` requests and links in all. -/
def renewing (links N turns : ℕ) : Budget Key (Option Request) := fun served x =>
  served.length < turns ∧ match x.2 with
    | none => served.countP (·.2.isNone) < links
    | some _ => (served.reverse.takeWhile (·.2.isSome)).length < N

/-- **The primitive with links**: the seven steps up to N requests, and with links up to N requests between them. -/
structure IsArgumentWithLinks (L : Linking A) (N links turns : ℕ) (E : Extractor A) (S : L.Simulator Shown) (α : ℝ≥0∞) (β ε : ℕ → ℕ → ℝ≥0∞) (ζ : ℕ → ℝ≥0∞) : Prop where
  core : IsArgument R A (upTo N) E S.toSimulator α β ε ζ
  linked : IsArgument R.withLinks L.argument (renewing links N turns) (L.extractor E) S.linked α β ε ζ

/-! ## Steps 1 and 2 -/

/-- What is to be proved: two public inputs, and a relation at each value of the public parameters. -/
structure Claims where
  (Spec Par PublicParameters : Type)
  (Key Model Safeguards Request Shown : PublicParameters → Type)
  relation : ∀ pp, Relation (Key pp) (Model pp) (Safeguards pp) (Request pp) (Shown pp)

/-- A deterministic step from the inputs to the public parameters, an argument at each of them, and the number N. -/
structure Scheme (lam : ℕ) (C : Claims) where
  derive : C.Spec → C.Par → C.PublicParameters
  argument : ∀ pp, Argument lam (C.Key pp) (C.Model pp) (C.Safeguards pp) (C.Request pp)
  requests : C.Par → ℕ

structure Scheme.WithLinks (lam : ℕ) (C : Claims) extends Scheme lam C where
  linking : ∀ pp, Linking (argument pp)
  (links turns : C.Par → ℕ)

variable {C : Claims}

/-- **For all inputs** the properties hold, and for the admitted ones there are keys. A theorem of this form is worth as much as its set of admitted inputs. -/
def Scheme.IsSecure (X : Scheme lam C) (Admits : C.Spec → C.Par → Prop) (E : ∀ pp, Extractor (X.argument pp)) (S : ∀ pp, Simulator (X.argument pp) (C.Shown pp))
    (α : ℝ≥0∞) (β ε : ℕ → ℕ → ℝ≥0∞) (ζ : ℕ → ℝ≥0∞) : Prop :=
  ∀ spec par, let pp := X.derive spec par
    IsArgument (C.relation pp) (X.argument pp) (upTo (X.requests par)) (E pp) (S pp) α β ε ζ ∧
    (Admits spec par → (X.argument pp).GivesKeys ∧ Nonempty (C.Key pp) ∧ 0 < X.requests par)

/-- The same, and with links. -/
def Scheme.WithLinks.IsSecure (X : Scheme.WithLinks lam C) (Admits : C.Spec → C.Par → Prop) (E : ∀ pp, Extractor (X.argument pp)) (S : ∀ pp, (X.linking pp).Simulator (C.Shown pp))
    (α : ℝ≥0∞) (β ε : ℕ → ℕ → ℝ≥0∞) (ζ : ℕ → ℝ≥0∞) : Prop :=
  X.toScheme.IsSecure Admits E (fun pp => (S pp).toSimulator) α β ε ζ ∧ ∀ spec par, let pp := X.derive spec par; let L := X.linking pp
    IsArgument (C.relation pp).withLinks L.argument (renewing (X.links par) (X.requests par) (X.turns par)) (L.extractor (E pp)) (S pp).linked α β ε ζ

end CommitAndProve.Preprocessing
