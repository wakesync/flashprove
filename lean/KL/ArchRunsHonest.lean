-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. KL/ArchRunsHonest.lean: an honest provider over several runs of the indexer, with one commitment to its model and one count. Definitions only, beside KL/ArchRuns.
The environment begins runs when it likes, and asks for proofs under the keys of any run that was begun. The verifier sees keys, commitments and proofs as they come.
Limits. Those of KL/ArchRuns. The inputs that may be run, the model and the constraints of every run are fixed before the oracle. The provider gets all its data at the start, so it may commit ahead and show later; that a block is committed only when its run begins isn't asked.
The provider is one of its own, with one unbroken state; keys and checks are those of the runs. Openings are stated for a run that begins first. A run that is begun twice shows the same or other commitments to its blocks, as the provider likes.
Nothing is said if the runs have no model in common. Shares isn't read: blocks that share may hold other data under other commitments. -/
import KL.ArchRuns
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Architecture.Runs
variable {lam : ℕ} {I D : Type} (X : Runs lam I D)
/-- One model, and the constraints of each run. -/
def Secrets : Type := {data : ∀ i part, X.Data i part // ∀ i j, data i none ≍ data j none}
/-- A request under a key of a run. -/
abbrev Ask : Type := Σ i, X.Key i × X.Request i
/-- Begin a run, or ask. -/
abbrev Turn : Type := I ⊕ X.Ask
/-- A run's keys, with the commitments and commit proofs that it serves. -/
abbrev Opened : Type := Σ i, (X.argument i).Keys × (X.argument i).Published
/-- What a turn shows. None: the indexer refuses, or the provider declines. -/
abbrev Reply : Type := Option (X.Opened ⊕ Σ i, (X.argument i).Proof)
abbrev View : Type := CommitAndProve.View lam Unit X.Turn X.Reply
abbrev Watcher : Type := AdvVerifier lam X.Turn X.Reply
abbrev Environment : Type := X.View → Option X.Turn
structure Provider where
  State : Type
  start : X.Secrets → OracleAlgorithm lam State
  join : ∀ i, (X.argument i).Keys → State → OracleAlgorithm lam (Option (X.argument i).Published × State)
  prove : State → X.Ask → OracleAlgorithm lam (Option (Σ i, (X.argument i).Proof) × State)
  /-- The coins that open a run's commitments. No step shows them. -/
  coins : ∀ i, State → Option (∀ part, (X.argument i).Coins part)
/-- It gets no data. It makes the keys and commitments of each run when it begins, answers the oracle, and makes each proof from key, request and the declared value. -/
structure Simulator where
  State : Type
  /-- It may fail here, which counts as distance. -/
  start : PMF (Option State)
  answer : State → RandomOracleDomain → PMF (Digest lam × State)
  join : ∀ i, State → PMF (Option ((X.argument i).Keys × (X.argument i).Published) × State)
  prove : State → ∀ x : X.Ask, X.Shown x.1 → PMF (Option (Σ i, (X.argument i).Proof) × State)
variable {X}
/-- The runs that were begun, and the requests that got a proof. -/
def opened (sessions : List (X.Turn × X.Reply)) : List X.Opened := sessions.filterMap (·.2.bind Sum.getLeft?)
def proved (sessions : List (X.Turn × X.Reply)) : List X.Ask := (sessions.filter (·.2.isSome)).filterMap (·.1.getRight?)
/-- It asks under runs that were begun, for any number of requests, each of which holds and is taken by its key. -/
def Fair (data : X.Secrets) (Z : X.Environment) : Prop := ∀ view x, Z view = some (.inr x) →
  (∃ run ∈ opened view.sessions, run.1 = x.1) ∧ (X.relation x.1).holds x.2.1 (data.1 x.1) x.2.2 ∧ (X.relation x.1).takes x.2.1 x.2.2
def Provider.turn (P : X.Provider) (st : P.State) : X.Turn → OracleAlgorithm lam (X.Reply × P.State)
  | .inl i => (X.argument i).index.bind fun
      | none => .pure (none, st)
      | some keys => (P.join i keys st).bind fun out => .pure (out.1.map (.inl ⟨i, keys, ·⟩), out.2)
  | .inr x => (P.prove st x).bind fun out => .pure (out.1.map .inr, out.2)
def Simulator.turn (S : X.Simulator) (data : X.Secrets) (st : S.State) : X.Turn → PMF (X.Reply × S.State)
  | .inl i => (S.join i st).map fun out => (out.1.map (.inl ⟨i, ·⟩), out.2)
  | .inr x => (S.prove st x ((X.relation x.1).shown x.2.1 (data.1 x.1) x.2.2)).map fun out => (out.1.map .inr, out.2)
def realLoop (P : X.Provider) (Z : X.Environment) : X.Watcher → X.View → P.State → OracleAlgorithm lam X.View
  | .halt, v, _ => pure v
  | .query q k, v, st => .query q fun r => realLoop P Z (k r) { v with trace := v.trace ++ [(q, r)] } st
  | .sample m k, v, st => .sample m fun r => realLoop P Z (k r) { v with coins := v.coins ++ [r.val] } st
  | .request k, v, st =>
      match Z v with
      | none => pure v
      | some x => (P.turn st x).bind fun out => realLoop P Z (k x out.1) { v with sessions := v.sessions ++ [(x, out.1)] } out.2
def idealLoop (S : X.Simulator) (data : X.Secrets) (Z : X.Environment) : X.Watcher → X.View → S.State → PMF X.View
  | .halt, v, _ => PMF.pure v
  | .query q k, v, st => (S.answer st q).bind fun out => idealLoop S data Z (k out.1) { v with trace := v.trace ++ [(q, out.1)] } out.2
  | .sample m k, v, st => (PMF.uniformOfFintype (Fin (m + 1))).bind fun r => idealLoop S data Z (k r) { v with coins := v.coins ++ [r.val] } st
  | .request k, v, st =>
      match Z v with
      | none => PMF.pure v
      | some x => (S.turn data st x).bind fun out => idealLoop S data Z (k x out.1) { v with sessions := v.sessions ++ [(x, out.1)] } out.2
def realExp (P : X.Provider) (data : X.Secrets) (V : X.Watcher) (Z : X.Environment) : OracleAlgorithm lam X.View := (P.start data).bind (realLoop P Z V ⟨(), [], [], []⟩)
def idealExp (S : X.Simulator) (data : X.Secrets) (V : X.Watcher) (Z : X.Environment) : PMF (Option X.View) :=
  S.start.bind fun start => start.elim (.pure none) fun st => (idealLoop S data Z V ⟨(), [], [], []⟩ st).map some
/-- The provider starts, joins run i, and opens what it shows there to its data. -/
def openExp (P : X.Provider) (data : X.Secrets) (i : I) : OracleAlgorithm lam Bool := let A := X.argument i
  (P.start data).bind fun st => A.index.bind fun keys => keys.elim (.pure false) fun keys => (P.join i keys st).bind fun out => out.1.elim (.pure false) fun published => (P.coins i out.2).elim (.pure false) fun coins =>
    allParts fun part => A.opens part (keys.1 part) (published part).1 (data.1 i part) (coins part)
variable (budget : List X.Ask → X.Ask → Prop)
/-- Each run that is asked for begins. All runs show one commitment to the model with one commit proof, and all commit proofs pass. A request that the budget allows after those served under all keys gets a proof that passes under its run's key; any other is declined. -/
def Served (f : Oracle lam) (v : X.View) : Prop :=
  (∀ i reply, (.inl i, reply) ∈ v.sessions → ∃ keys published, reply = some (.inl ⟨i, keys, published⟩)) ∧
  (∀ run ∈ opened v.sessions, (∀ other ∈ opened v.sessions, run.2.2 none ≍ other.2.2 none) ∧
    ∀ part, let A := X.argument run.1; Passes f (A.verifyCommit part (A.name part (run.2.1.1 part)) (run.2.2 part).1 (run.2.2 part).2)) ∧
  ∀ earlier x reply, earlier ++ [(.inr x, reply)] <+: v.sessions →
    if budget (proved earlier) x then ∃ proof, reply = some (.inr ⟨x.1, proof⟩) ∧ ∀ keys published, ⟨x.1, keys, published⟩ ∈ opened earlier → Passes f ((X.argument x.1).verify (keys.2 x.2.1).2 (fun part => (published part).1) x.2.2 proof)
    else reply = none
/-- **Completeness and zero knowledge over runs**, with one count over all keys. The verifier has t queries, and the simulator answers each query one way. -/
structure Serves (P : X.Provider) (S : X.Simulator) (α : ℝ≥0∞) (ζ : ℕ → ℝ≥0∞) : Prop where
  opens : ∀ data i, Pr (openExp P data i) (fun _ => {false}) ≤ α
  completeness : ∀ data V Z, Fair data Z → ∀ f, PrCoins f (realExp P data V Z) {v | ¬Served budget f v} ≤ α
  zeroKnowledge : ∀ data (t : ℕ) (V : X.Watcher) Z, Fair data Z → V.QueryBound t →
    SD (fun T => Pr (realExp P data V Z) fun _ => some ⁻¹' T) (fun T => prob (idealExp S data V Z) T) ≤ ζ t ∧ prob (idealExp S data V Z) {out | ∃ v ∈ out, ¬v.trace.Consistent} = 0
end CommitAndProve.Architecture.Runs
