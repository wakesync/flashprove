-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. Cf. VCV-io and Mathlib (Copyright (c) 2018 Mario Carneiro; Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. KL/ArchNotion.lean: a preprocessing commit-and-prove argument with zero knowledge, in seven steps, in the random oracle model. Definitions only. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
Spec and parameters are public and fix what every step reads. An honest indexer makes the keys. The provider hides a model and blocks of constraints behind one commitment each, with one proof of its format,
and then answers single requests up to a count that it keeps. What a request reveals stands in the request. Links are an extension on top.
The notion and the syntax of its steps are taken from a proposal by the authors named in CREDITS.md, "Further work". Oracle, algorithms, traces, views and distance are those of ZKCP/Definitions.lean.

Limits. No running time and no size is stated, and an error of 1 or more makes its inequality empty.
The scheme picks the public parameters, and with them the relation, which may follow the key; that it is the spec's needs a theorem of its own. Every step may read them in full.
Inputs and an honest provider's data are fixed before the oracle. Where the indexer refuses, the games say nothing. All keys are public, but nothing forbids the indexer to drop a trapdoor, and the simulator makes the keys.
The games have one run of the indexer and one commitment to each part, all made together; for several runs see KL/ArchRuns. A block's commitment may read the state of the earlier ones, so nothing is said of a block that is changed later.
The provider keeps one unbroken state, and is asked only for requests that hold and that their key takes. The verifier counts nothing. A game on a cheating provider has one proof, and no opening is extracted.
Extractor and simulator may depend on the argument. Nothing asks that data, right or wrong requests, or links exist. -/
import ZKCP.Definitions
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Architecture

/-! ## Relation and syntax, at fixed public parameters -/

/-- What is committed apart: none is the model, some b is block b of the constraints. A block without private fields isn't among them, and there may be none. -/
abbrev Part (blocks : ℕ) : Type := Option (Fin blocks)

/-- Data part holds the well-formed values of that part: the members of the class, or the private fields of the block. A request holds prompt, reply, sampling and all revealed values.
Key names the verifier keys that the protocol parameters list. The properties below say no more than the relation does. -/
structure Relation (Key : Type) {blocks : ℕ} (Data : Part blocks → Type) (Request Shown : Type) where
  /-- The request holds for this model and these constraints. -/
  holds : Key → (∀ part, Data part) → Request → Prop
  /-- The key serves requests of this size. The honest provider is asked for no other; soundness doesn't read this. -/
  takes : Key → Request → Prop
  /-- What a proof is declared to show beyond key and request. Shown := Unit declares nothing. -/
  shown : Key → (∀ part, Data part) → Request → Shown

structure Argument (lam : ℕ) (Key : Type) {blocks : ℕ} (Data : Part blocks → Type) (Request : Type) where
  /-- For each part: its commit key, what a verifier key holds of that key (a digest, or the key if it is short), and the randomness that opens its commitment. -/
  (CommitKey KeyName Coins : Part blocks → Type)
  (ProverKey VerifierKey Commitment CommitProof Proof : Type)
  /-- What the provider keeps: data, randomness and count. -/
  State : Type
  /-- Step 3. The indexer is honest. It may refuse its inputs; then there are no keys, and nothing is committed or accepted. -/
  index : OracleAlgorithm lam (Option ((∀ part, CommitKey part) × (Key → ProverKey × VerifierKey)))
  name : ∀ part, CommitKey part → KeyName part
  named : VerifierKey → ∀ part, KeyName part
  /-- Step 4. The model is committed first, without sight of the constraints. A block may read the state so far. -/
  commitModel : CommitKey none → Data none → OracleAlgorithm lam ((Commitment × CommitProof × Coins none) × State)
  commitBlock : ∀ b, CommitKey (some b) → State → Data (some b) → OracleAlgorithm lam ((Commitment × CommitProof × Coins (some b)) × State)
  /-- What it means to open a commitment. No step of the protocol runs this. -/
  opens : ∀ part, CommitKey part → Commitment → Data part → Coins part → OracleAlgorithm lam Bool
  /-- Step 5. Of the verifier key it reads the name of the part's commit key alone. -/
  verifyCommit : ∀ part, KeyName part → Commitment → CommitProof → OracleAlgorithm lam Bool
  /-- Step 6. No proof means that the provider declines. -/
  prove : ProverKey → State → Request → OracleAlgorithm lam (Option Proof × State)
  /-- Step 7. It reads all commitments, and is given no commit proof; a scheme may put some into its proofs. -/
  verify : VerifierKey → (Part blocks → Commitment) → Request → Proof → OracleAlgorithm lam Bool

/-- Which request the commitments still serve, after those that they have served. -/
abbrev Budget (Key Request : Type) : Type := List (Key × Request) → Key × Request → Prop
/-- N requests, under all keys together. -/
def upTo {Key Request : Type} (N : ℕ) : Budget Key Request := fun served _ => served.length < N

variable {lam blocks : ℕ} {Key Request Shown : Type} {Data : Part blocks → Type}
variable (R : Relation Key Data Request Shown) (A : Argument lam Key Data Request) (budget : Budget Key Request)

abbrev Argument.Keys : Type := (∀ part, A.CommitKey part) × (Key → A.ProverKey × A.VerifierKey)
abbrev Argument.Published : Type := Part blocks → A.Commitment × A.CommitProof

/-- Helper. Run the indexer, and go on with keys and trace if it gives keys. -/
def Argument.withKeys {α : Type} (rest : A.Keys → Trace lam → OracleAlgorithm lam α) : OracleAlgorithm lam (Option α) :=
  A.index.withTrace.bind fun
    | (none, _) => .pure none
    | (some keys, trace) => (rest keys trace).bind fun out => .pure (some out)
/-- Helper. One step for each block, in turn. -/
def inTurn {St : Type} : {n : ℕ} → {Out : Fin n → Type} → (∀ b, St → OracleAlgorithm lam (Out b × St)) → St → OracleAlgorithm lam ((∀ b, Out b) × St)
  | 0, _, _, st => .pure (fun b => b.elim0, st)
  | _ + 1, _, step, st => (step 0 st).bind fun one => (inTurn (fun b => step b.succ) one.2).bind fun rest => .pure (Fin.cons one.1 rest.1, rest.2)
/-- Helper. A check for each part, the model's first. Yes if all say yes. -/
def allParts (check : Part blocks → OracleAlgorithm lam Bool) : OracleAlgorithm lam Bool :=
  (check none).bind fun a => (inTurn (Out := fun _ => Unit) (fun b yes => (check (some b)).bind fun c => .pure ((), yes && c)) a).bind fun out => .pure out.2

/-- The indexer takes these inputs. Without this the properties below say nothing. -/
def Argument.GivesKeys : Prop := ∀ f, PrCoins f A.index {none} = 0
/-- **Each verifier key names the commit keys**, so one check of a commitment serves all keys of the run. A name may be the whole key: nothing is said of a digest. -/
def Argument.NamesCommitKeys : Prop := ∀ f, PrCoins f A.index {out | ∃ keys ∈ out, ∃ key part, A.named (keys.2 key).2 part ≠ A.name part (keys.1 part)} = 0

/-! ## Binding and soundness -/

/-- It reads a commit key, the commitment and a trace: the indexer's, followed by that of the stage that names the commitments. It reads no verifier key. -/
abbrev Extractor : Type := ∀ part, A.CommitKey part → A.Commitment → Trace lam → Option (Data part)

/-- Helper. A cheating provider names all commitments with tC queries, and then gives an answer with tP queries. With chance at most ε tC tP the judge says yes to an answer that is wrong for the extracted values. -/
def CheatsAtMost (E : Extractor A) {Answer : Type} (judge : A.Keys → (Part blocks → A.Commitment) → Answer → OracleAlgorithm lam Bool)
    (Wrong : (∀ part, Option (Data part)) → Answer → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (tC tP : ℕ) (St : Type) (committer : A.Keys → OracleAlgorithm lam ((Part blocks → A.Commitment) × St)) (prover : St → OracleAlgorithm lam Answer),
    (∀ keys, (committer keys).QueryBound tC) → (∀ st, (prover st).QueryBound tP) →
      Pr (A.withKeys fun keys first => do
          let ((cm, st), trace) ← (committer keys).withTrace
          let answer ← prover st
          let yes ← judge keys cm answer
          pure (yes, fun part => E part (keys.1 part) (cm part) (first ++ trace), answer))
        (fun _ => {out | ∃ o ∈ out, o.1 = true ∧ Wrong o.2.1 o.2.2}) ≤ ε tC tP

/-- **Binding**, for the model and for each block. If the commit proof passes, a well-formed value is extracted; and any opening to a well-formed value is to the extracted one. No verifier key is given; that the check serves another run is the rule on commit keys.
The first clause has content only for the named extractor: one that never fails meets it. -/
structure Binding (E : Extractor A) (ε : ℕ → ℕ → ℝ≥0∞) : Prop where
  member : ∀ part, CheatsAtMost A E (fun keys cm (π : A.CommitProof) => A.verifyCommit part (A.name part (keys.1 part)) (cm part) π) (fun found _ => found part = none) ε
  one : ∀ part, CheatsAtMost A E (fun keys cm (x : Data part × A.Coins part) => A.opens part (keys.1 part) (cm part) x.1 x.2) (fun found x => found part ≠ some x.1) ε

/-- Steps 5 and 7. They read verifier key, commitments, commit proofs, request and proof, and nothing else. -/
def Argument.accepts (vk : A.VerifierKey) (cm : Part blocks → A.Commitment) (π : Part blocks → A.CommitProof) (request : Request) (proof : A.Proof) : OracleAlgorithm lam Bool :=
  (allParts fun part => A.verifyCommit part (A.named vk part) (cm part) (π part)).bind fun a => (A.verify vk cm request proof).bind fun b => .pure (a && b)

/-- **Soundness.** If all commit proofs and the proof pass, the request holds for the extracted model and constraints. The provider picks the key. -/
def Soundness (E : Extractor A) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  CheatsAtMost A E (fun keys cm (x : Key × (Part blocks → A.CommitProof) × Request × A.Proof) => A.accepts (keys.2 x.1).2 cm x.2.1 x.2.2.1 x.2.2.2)
    (fun found x => ¬∃ data, (∀ part, found part = some (data part)) ∧ R.holds x.1 data x.2.2.1) ε

/-! ## The honest provider and the verifier that watches it -/

/-- Keys, commitments with their proofs, the requests with their keys and proofs, the verifier's trace and coins. -/
abbrev Argument.View : Type := CommitAndProve.View lam (A.Keys × A.Published) (Key × Request) (Option A.Proof)
abbrev Argument.Watcher : Type := A.Keys × A.Published → AdvVerifier lam (Key × Request) (Option A.Proof)
/-- It picks key and request from the whole view, or ends the experiment. It may know model and constraints, and has no coins. -/
abbrev Argument.Environment : Type := A.View → Option (Key × Request)

/-- It asks for any number of requests, each of which holds and is taken by its key. -/
def Fair (data : ∀ part, Data part) (Z : A.Environment) : Prop := ∀ view x, Z view = some x → R.holds x.1 data x.2 ∧ R.takes x.1 x.2

/-- Step 4 for all parts. -/
def Argument.commitAll (ck : ∀ part, A.CommitKey part) (data : ∀ part, Data part) : OracleAlgorithm lam ((∀ part, A.Commitment × A.CommitProof × A.Coins part) × A.State) :=
  (A.commitModel (ck none) (data none)).bind fun model => (inTurn (fun b st => A.commitBlock b (ck (some b)) st (data (some b))) model.2).bind fun rest =>
    .pure (fun | none => model.1 | some b => rest.1 b, rest.2)

def realLoop (Z : A.Environment) : AdvVerifier lam (Key × Request) (Option A.Proof) → A.View → A.State → OracleAlgorithm lam A.View
  | .halt, v, _ => pure v
  | .query q k, v, st => .query q fun r => realLoop Z (k r) { v with trace := v.trace ++ [(q, r)] } st
  | .sample m k, v, st => .sample m fun r => realLoop Z (k r) { v with coins := v.coins ++ [r.val] } st
  | .request k, v, st =>
      match Z v with
      | none => pure v
      | some x => (A.prove (v.ivk.1.2 x.1).1 st x.2).bind fun out => realLoop Z (k x out.1) { v with sessions := v.sessions ++ [(x, out.1)] } out.2

def realExp (data : ∀ part, Data part) (V : A.Watcher) (Z : A.Environment) : OracleAlgorithm lam (Option A.View) :=
  A.withKeys fun keys _ => (A.commitAll keys.1 data).bind fun made =>
    let start := (keys, fun part => ((made.1 part).1, (made.1 part).2.1))
    realLoop A Z (V start) ⟨start, [], [], []⟩ made.2

/-- Helper. With this oracle the check says yes, whatever its coins. -/
def Passes (f : Oracle lam) (check : OracleAlgorithm lam Bool) : Prop := PrCoins f check {false} = 0
/-- Helper. The requests that got a proof. -/
def served {X Proof : Type} (sessions : List (X × Option Proof)) : List X := (sessions.filter (·.2.isSome)).map (·.1)

/-- All commit proofs pass. A request that the budget allows after those served so far gets a proof that passes under its key; any other is declined. -/
def ServedOrDeclined (f : Oracle lam) (v : A.View) : Prop :=
  let (keys, published) := v.ivk
  (∀ part, Passes f (A.verifyCommit part (A.name part (keys.1 part)) (published part).1 (published part).2)) ∧
  ∀ earlier session, earlier ++ [session] <+: v.sessions →
    if budget (served earlier) session.1 then ∃ proof ∈ session.2, Passes f (A.verify (keys.2 session.1.1).2 (fun part => (published part).1) session.1.2 proof) else session.2 = none

/-- The provider commits, and opens all commitments to its data with the coins that it drew. -/
def openExp (data : ∀ part, Data part) : OracleAlgorithm lam (Option Bool) :=
  A.withKeys fun keys _ => (A.commitAll keys.1 data).bind fun made => allParts fun part => A.opens part (keys.1 part) (made.1 part).1 (data part) (made.1 part).2.2

/-- **Completeness.** Honest commitments open to the provider's data, which binding then makes the extracted ones; and with each oracle the provider proves within the budget and declines past it. -/
structure Completeness (α : ℝ≥0∞) : Prop where
  opens : ∀ data, Pr (openExp A data) (fun _ => {some false}) ≤ α
  serves : ∀ data (V : A.Watcher) Z, Fair R A data Z → ∀ f, PrCoins f (realExp A data V Z) {out | ∃ v ∈ out, ¬ServedOrDeclined A budget f v} ≤ α

/-- It gets neither model nor constraints. It makes keys and commitments, answers the oracle, and makes each proof from key, request and the declared value. -/
structure Simulator (Shown : Type) where
  State : Type
  start : PMF (Option ((A.Keys × A.Published) × State))
  answer : State → RandomOracleDomain → PMF (Digest lam × State)
  prove : State → Key × Request → Shown → PMF (Option A.Proof × State)

def idealLoop (S : Simulator A Shown) (shown : Key × Request → Shown) (Z : A.Environment) : AdvVerifier lam (Key × Request) (Option A.Proof) → A.View → S.State → PMF A.View
  | .halt, v, _ => PMF.pure v
  | .query q k, v, st => (S.answer st q).bind fun out => idealLoop S shown Z (k out.1) { v with trace := v.trace ++ [(q, out.1)] } out.2
  | .sample m k, v, st => (PMF.uniformOfFintype (Fin (m + 1))).bind fun r => idealLoop S shown Z (k r) { v with coins := v.coins ++ [r.val] } st
  | .request k, v, st =>
      match Z v with
      | none => PMF.pure v
      | some x => (S.prove st x (shown x)).bind fun out => idealLoop S shown Z (k x out.1) { v with sessions := v.sessions ++ [(x, out.1)] } out.2

def idealExp (S : Simulator A Shown) (data : ∀ part, Data part) (V : A.Watcher) (Z : A.Environment) : PMF (Option A.View) :=
  S.start.bind fun
    | none => PMF.pure none
    | some (start, st) => (idealLoop A S (fun x => R.shown x.1 data x.2) Z (V start) ⟨start, [], [], []⟩ st).map some

/-- **Zero knowledge**, against a verifier with t queries, over all requests under all keys. The simulator answers each query one way. -/
def ZeroKnowledge (S : Simulator A Shown) (ζ : ℕ → ℝ≥0∞) : Prop :=
  ∀ data (t : ℕ) (V : A.Watcher) Z, Fair R A data Z → (∀ start, (V start).QueryBound t) →
    SD (fun T => Pr (realExp A data V Z) fun _ => T) (fun T => prob (idealExp R A S data V Z) T) ≤ ζ t ∧
    prob (idealExp R A S data V Z) {out | ∃ v ∈ out, ¬v.trace.Consistent} = 0

/-- **The primitive** at fixed public parameters, with extractor and simulator named. -/
structure IsArgument (E : Extractor A) (S : Simulator A Shown) (α : ℝ≥0∞) (β ε : ℕ → ℕ → ℝ≥0∞) (ζ : ℕ → ℝ≥0∞) : Prop where
  keys : A.NamesCommitKeys
  completeness : Completeness R A budget α
  binding : Binding A E β
  soundness : Soundness R A E ε
  zeroKnowledge : ZeroKnowledge R A S ζ

/-! ## Steps 1 and 2 -/

/-- What is to be proved: two public inputs, and a relation at each value of the public parameters. -/
structure Claims where
  (Spec Par PublicParameters : Type)
  blocks : PublicParameters → ℕ
  (Key Request Shown : PublicParameters → Type)
  Data : ∀ pp, Part (blocks pp) → Type
  relation : ∀ pp, Relation (Key pp) (Data pp) (Request pp) (Shown pp)

/-- A deterministic step from the inputs to the public parameters, an argument at each of them, and the number N. -/
structure Scheme (lam : ℕ) (C : Claims) where
  derive : C.Spec → C.Par → C.PublicParameters
  argument : ∀ pp, Argument lam (C.Key pp) (C.Data pp) (C.Request pp)
  requests : C.PublicParameters → ℕ

variable {C : Claims}

/-- **For all inputs** the properties hold, and for the admitted ones there are keys. A theorem of this form is worth as much as its set of admitted inputs. -/
def Scheme.IsSecure (X : Scheme lam C) (Admits : C.Spec → C.Par → Prop) (E : ∀ pp, Extractor (X.argument pp)) (S : ∀ pp, Simulator (X.argument pp) (C.Shown pp))
    (α : ℝ≥0∞) (β ε : ℕ → ℕ → ℝ≥0∞) (ζ : ℕ → ℝ≥0∞) : Prop :=
  ∀ spec par, let pp := X.derive spec par
    IsArgument (C.relation pp) (X.argument pp) (upTo (X.requests pp)) (E pp) (S pp) α β ε ζ ∧
    (Admits spec par → (X.argument pp).GivesKeys ∧ Nonempty (C.Key pp) ∧ 0 < X.requests pp)

/-- **What is public under a key's name tells the spec.** It reads the public parameters, which every step may read, and not the key: told picks what a verifier under this name goes by. It is worth as much as that reading. That a verifier key holds a digest of the spec isn't stated. -/
def TellsTheSpec (derive : C.Spec → C.Par → C.PublicParameters) (Admits : C.Spec → C.Par → Prop) {D : Type} (told : ∀ pp, C.Key pp → D) (IsDigest : ∀ pp, C.Key pp → C.Spec → D → Prop) : Prop :=
  ∀ spec par, Admits spec par → ∀ key, IsDigest _ key spec (told (derive spec par) key)

/-! ## The rule on commit keys -/

/-- What the rule compares of one part. Checks are read at each oracle, under the commit keys that the indexer may give there. Nothing of the honest provider is compared, and it is empty where the indexer refuses. -/
structure Side (lam : ℕ) where
  (Data CommitKey Commitment CommitProof : Type)
  keys : Oracle lam → Set CommitKey
  /-- Some coins open the commitment to this value. -/
  Opens : ∀ f, keys f → Commitment → Data → Prop
  verifyCommit : ∀ f, keys f → Commitment → CommitProof → PMF Bool
  extract : ∀ f, keys f → Commitment → Trace lam → Option Data
def Argument.side (E : Extractor A) (part : Part blocks) : Side lam where
  Data := Data part
  CommitKey := A.CommitKey part
  Commitment := A.Commitment
  CommitProof := A.CommitProof
  keys f := {ck | ∃ keys, some keys ∈ (A.index.run f).support ∧ keys.1 part = ck}
  Opens f ck cm data := ∃ coins, true ∈ ((A.opens part ck cm data coins).run f).support
  verifyCommit f ck cm π := (A.verifyCommit part (A.name part ck) cm π).run f
  extract _ ck := E part ck
/-- One commit key at each oracle, so it follows no coins, and the same openings, check and extractor under it. -/
def Side.Same (S S' : Side lam) : Prop := S = S' ∧ ∀ f, (S.keys f).Subsingleton
/-- **The rule.** Parts of admitted inputs with the same block and the same parameters of the commitment have the same side. The function block names these for each part; the less it reads, the more the rule says. -/
def OneCommitKey (derive : C.Spec → C.Par → C.PublicParameters) (argument : ∀ pp, Argument lam (C.Key pp) (C.Data pp) (C.Request pp)) (E : ∀ pp, Extractor (argument pp))
    (Admits : C.Spec → C.Par → Prop) {B : Type} (block : ∀ spec par, Part (C.blocks (derive spec par)) → B) : Prop :=
  ∀ spec par spec' par', Admits spec par → Admits spec' par' → ∀ part part', block spec par part = block spec' par' part' →
    ((argument _).side (E _) part).Same ((argument _).side (E _) part')

/-! ## Extension: links. The keys fall into groups; each group has its own working copy of the commitments, its own N and its own links. -/

/-- A link is meant to be a fresh working copy of all commitments for the keys of one group, with a proof that it holds the same data, so that more requests can be served. -/
structure Links (Group : Type) where
  (Link LinkProof : Type)
  /-- No link means that the provider declines. -/
  renew : (∀ part, A.CommitKey part) → Group → A.State → OracleAlgorithm lam (Option (Link × LinkProof) × A.State)
  /-- It reads the names of the commit keys and the group, so one check serves all keys of the group. -/
  verifyLink : (∀ part, A.KeyName part) → Group → (Part blocks → A.Commitment) → Link → LinkProof → OracleAlgorithm lam Bool
  /-- Step 7 on a link. -/
  verifyOn : A.VerifierKey → (Part blocks → A.Commitment) → Link → Request → A.Proof → OracleAlgorithm lam Bool

variable {Group : Type} (group : Key → Group)
variable {A} in
/-- The same steps with one more kind of request: none asks for a link. A proof comes with the latest link of its key's group, if there is one. -/
def Links.argument (L : Links A Group) : Argument lam Key Data (Option Request) :=
  { A with
    ProverKey := ((∀ part, A.CommitKey part) × Group) × A.ProverKey
    VerifierKey := Group × A.VerifierKey
    Proof := (L.Link × L.LinkProof) ⊕ (Option (L.Link × L.LinkProof) × A.Proof)
    State := (Group → Option (L.Link × L.LinkProof)) × A.State
    index := A.index.bind fun keys => .pure (keys.map fun keys => (keys.1, fun key => (((keys.1, group key), (keys.2 key).1), group key, (keys.2 key).2)))
    named := fun vk => A.named vk.2
    commitModel := fun ck model => (A.commitModel ck model).bind fun out => .pure (out.1, fun _ => none, out.2)
    commitBlock := fun b ck st data => (A.commitBlock b ck st.2 data).bind fun out => .pure (out.1, st.1, out.2)
    prove := fun pk st => fun
      | none => (L.renew pk.1.1 pk.1.2 st.2).bind fun out => .pure (out.1.map .inl, out.1.elim st.1 (Function.update st.1 pk.1.2 <| some ·), out.2)
      | some request => (A.prove pk.2 st.2 request).bind fun out => .pure (out.1.map fun π => .inr (st.1 pk.1.2, π), st.1, out.2)
    verify := fun vk cm => fun
      | none, .inl link => L.verifyLink (A.named vk.2) vk.1 cm link.1 link.2
      | some request, .inr (none, π) => A.verify vk.2 cm request π
      | some request, .inr (some link, π) => (L.verifyLink (A.named vk.2) vk.1 cm link.1 link.2).bind fun a => (L.verifyOn vk.2 cm link.1 request π).bind fun b => .pure (a && b)
      | _, _ => .pure false }

/-- A link claims nothing of its own and shows nothing. Its worth is that later requests hold for the data of the first commitments. -/
def Relation.withLinks : Relation Key Data (Option Request) (Option Shown) where
  holds key data request := ∀ r ∈ request, R.holds key data r
  takes key request := ∀ r ∈ request, R.takes key r
  shown key data request := request.map (R.shown key data)

/-- At most so many links, and N requests before the first and after each. -/
def renewing (links N : ℕ) : Budget Key (Option Request) := fun served x => match x.2 with
  | none => served.countP (·.2.isNone) < links
  | some _ => (served.reverse.takeWhile (·.2.isSome)).length < N
/-- Each group has its own budget, which reads what was served under the group's keys; so many turns in all. -/
def byGroup (turns : ℕ) (budget : Group → Budget Key Request) : Budget Key Request := fun served x =>
  served.length < turns ∧ budget (group x.1) (served.filter (group ·.1 = group x.1)) x

/-- A scheme with links, its extractor and its simulators. -/
structure Named (lam : ℕ) (C : Claims) where
  derive : C.Spec → C.Par → C.PublicParameters
  argument : ∀ pp, Argument lam (C.Key pp) (C.Data pp) (C.Request pp)
  Group : C.PublicParameters → Type
  group : ∀ pp, C.Key pp → Group pp
  links : ∀ pp, Links (argument pp) (Group pp)
  /-- N and the most links for each group, and the requests and links in all. -/
  (requests most : ∀ pp, Group pp → ℕ)
  turns : C.PublicParameters → ℕ
  extractor : ∀ pp, Extractor (argument pp)
  simulator : ∀ pp, Simulator (argument pp) (C.Shown pp)
  linkedSimulator : ∀ pp, Simulator ((links pp).argument (group pp)) (Option (C.Shown pp))

/-- The seven steps alone, with N requests in all. -/
def Named.withoutLinks (X : Named lam C) (N : C.PublicParameters → ℕ) : Scheme lam C := ⟨X.derive, X.argument, N⟩

/-- **For all inputs** the properties hold without links and with them. For the admitted inputs there are keys, and each group may serve a request. -/
def Named.IsSecure (X : Named lam C) (Admits : C.Spec → C.Par → Prop) (α : ℝ≥0∞) (β ε : ℕ → ℕ → ℝ≥0∞) (ζ : ℕ → ℝ≥0∞) : Prop :=
  ∀ spec par, let pp := X.derive spec par; let N := X.requests pp; let group := X.group pp
    IsArgument (C.relation pp) (X.argument pp) (byGroup group (X.turns pp) fun g => upTo (N g)) (X.extractor pp) (X.simulator pp) α β ε ζ ∧
    IsArgument (C.relation pp).withLinks ((X.links pp).argument group) (byGroup group (X.turns pp) fun g => renewing (X.most pp g) (N g)) (X.extractor pp) (X.linkedSimulator pp) α β ε ζ ∧
    (Admits spec par → (X.argument pp).GivesKeys ∧ (Nonempty (C.Key pp) ∧ group.Surjective) ∧ 0 < X.turns pp ∧ ∀ g, 0 < N g)

end CommitAndProve.Architecture
