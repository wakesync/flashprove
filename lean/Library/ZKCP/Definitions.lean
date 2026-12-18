-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Parts adapted from VCV-io (Copyright (c) 2024, 2025 Devon Tuma; Apache-2.0), modified by Anthropic, December 2026.
  ZKCP/Definitions.lean -- the notion of a doubly zero-knowledge commit-and-prove argument. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).

  Definitions that the library proves theorems about, in Lean 4, under headings by topic; other
  files cite them by their Lean names. Follows the
  work that this protocol builds on (CREDITS.md, "Further work"), definition by definition.
  A doc comment that begins with "Helper" marks a declaration that only serves the others.
  This file contains definitions and one instance (for do-notation): no theorem, no sorry, no axiom.
  Where a definition can be read in more than one way, the comment at that place says which reading
  is taken. Not defined in this library: computational index privacy (it needs a notion of running
  time), and a well-formedness predicate.

  Credit. The public Lean library VCV-io (https://github.com/Verified-zkEVM/VCV-io) also represents
  an algorithm with oracle access as a tree of queries. OracleAlgorithm in this file is such a tree
  for the one oracle of this file; the general form is not included in this release.
  The coin node draws from n + 1
  values, as VCV-io's uniform-selection oracle does (VCVio/OracleComp/OracleSpec.lean, commit
  afa6593f). VCV-io is not a
  dependency: no file of this library imports it.
-/
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Uniform
noncomputable section -- Lean tags what it cannot compile

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace CommitAndProve

/-! ## The random oracle model -/

/-- {0,1}^*: finite bit strings, the domain of the random oracle. -/
abbrev RandomOracleDomain : Type := List Bool

/-- {0,1}^λ: bit strings of length exactly lam, the range of the random oracle. -/
abbrev Digest (lam : ℕ) : Type := Fin lam → Bool

/-- A whole function f : {0,1}^* → {0,1}^λ. -/
abbrev Oracle (lam : ℕ) : Type := RandomOracleDomain → Digest lam

/-- U(λ), the law of the oracle.
There are infinitely many strings, so this is a probability *measure* and not a finite one: it is
the product, over all strings q, of the measure that gives each digest the same weight.
Lemmas.lean, U_cylinder, proves the property that
characterises it: for distinct q_1..q_n, Pr[f(q_1)=v_1 ∧ .. ∧ f(q_n)=v_n] = (2^λ)^(-n).
(λ is a keyword of Lean, so the file writes lam.) -/
def U (lam : ℕ) : Measure (Oracle lam) :=
  Measure.infinitePi fun _ : RandomOracleDomain => (PMF.uniformOfFintype (Digest lam)).toMeasure

/-- Algorithms that may query f. An oracle algorithm with private coins and output in α, on a fixed
input, is a finite-depth decision tree. It has one of three forms:
* pure a : halts with output a,
* query q k : asks the oracle for f(q) and continues as k (f q), or
* sample n k : samples r uniformly from {0,..,n} with private coins and continues as k r (sample 1
               is one fair coin flip).

No bound on running time is imposed. The next step is an arbitrary function of what was seen. The
tree is finite. For C, P and V this excludes rejection sampling and retry loops without a bound on
the number of attempts. The simulator (`Simulator`), in contrast, may use any discrete distribution.
-/
inductive OracleAlgorithm (lam : ℕ) (α : Type) : Type
  | pure (a : α) : OracleAlgorithm lam α
  | query (q : RandomOracleDomain) (k : Digest lam → OracleAlgorithm lam α) : OracleAlgorithm lam α
  | sample (n : ℕ) (k : Fin (n + 1) → OracleAlgorithm lam α) : OracleAlgorithm lam α

namespace OracleAlgorithm
variable {lam : ℕ} {α β : Type}

/-- Helper.  Sequential composition: run c, then run g on its output. -/
def bind : OracleAlgorithm lam α → (α → OracleAlgorithm lam β) → OracleAlgorithm lam β
  | pure a, g => g a
  | query q k, g => query q fun r => (k r).bind g
  | sample n k, g => sample n fun r => (k r).bind g

/-- Helper.  This instance only provides the do-notation used in the experiments below. -/
instance : Monad (OracleAlgorithm lam) where
  pure := OracleAlgorithm.pure
  bind := OracleAlgorithm.bind

/-- Helper.  The output distribution of c^f for a fixed f: the probability is over c's private
coins only.  PMF α is Mathlib's type of discrete probability distributions on α. -/
def run (f : Oracle lam) : OracleAlgorithm lam α → PMF α
  | pure a => PMF.pure a
  | query q k => (k (f q)).run f
  | sample n k => (PMF.uniformOfFintype (Fin (n + 1))).bind fun r => (k r).run f

/-- No branch of the tree holds more than t query nodes.  (This
includes paths that no oracle produces, on which a repeated query is answered differently; pruning
them changes no behaviour, so no adversary is lost.)  Repeated queries are counted every time.
Where an adversary takes a state isk~ or a key ivk, the definitions below ask the bound for every
state and every key, reachable or not. -/
def QueryBound : OracleAlgorithm lam α → ℕ → Prop
  | pure _, _ => True
  | query _ _, 0 => False
  | query _ k, t + 1 => ∀ r, (k r).QueryBound t
  | sample _ k, t => ∀ r, (k r).QueryBound t

end OracleAlgorithm

/-- A trace, the list of pairs (q, f(q)) in the order asked. -/
abbrev Trace (lam : ℕ) : Type := List (RandomOracleDomain × Digest lam)

/-- tr(A), the trace of an oracle algorithm A.
c.withTrace behaves exactly as c and outputs, beside c's output, tr(c). -/
def OracleAlgorithm.withTrace {lam : ℕ} {α : Type} : OracleAlgorithm lam α → OracleAlgorithm lam (α × Trace lam)
  | .pure a => .pure (a, [])
  | .query q k => .query q fun r => (k r).withTrace.bind fun out => .pure (out.1, (q, r) :: out.2)
  | .sample n k => .sample n fun r => (k r).withTrace

/-- Helper.  Pr[ a ∈ E | a ← p ] for a discrete distribution p; it equals Σ_{a ∈ E} p(a). -/
def prob {α : Type} (p : PMF α) (E : Set α) : ℝ≥0∞ := p.toOuterMeasure E

/-- Helper.  Pr[ a ∈ E | a ← c^f ] for a fixed f: the probability is over c's coins only. -/
def PrCoins {lam : ℕ} {α : Type} (f : Oracle lam) (c : OracleAlgorithm lam α) (E : Set α) :
    ℝ≥0∞ :=
  prob (c.run f) E

/-- Helper. The chance that c ends in E(f): the mean, over oracles f under U(λ), of the chance over
c's coins. Every probability in completeness and binding, and every event probability
of View_Real in `HasIndexPrivacy`, has this form, the experiment being written as one oracle
computation c. The event may speak of the whole function f (`badKeys` needs that); `fun _ => T`
below means that the event T does not mention f. This is the only integral sign in the file. All
integrands that occur are measurable functions of f (Lemmas.lean, measurable_prob_run; for
`badKeys` the proof is not included in this release), so it is the ordinary integral. -/
def Pr {lam : ℕ} {α : Type} (c : OracleAlgorithm lam α) (E : Oracle lam → Set α) : ℝ≥0∞ :=
  ∫⁻ f, PrCoins f c (E f) ∂(U lam)

/-- Δ(X,Y), the statistical distance, in the form
Δ(X,Y) = sup over all events E of |Pr[X ∈ E] − Pr[Y ∈ E]|, which equals half the L1 distance for
probability distributions.  A distribution is given here by its
event probabilities.  (Subtraction in ℝ≥0∞ is truncated at 0, hence the max of both orders.) -/
def SD {α : Type} (X Y : Set α → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ E : Set α, max (X E - Y E) (Y E - X E)

/-- R tells which index i, instance x and witness w belong together. Each
index i has public parameters pp(i) that may be revealed (for example, the index's size).
Indices, instances, witnesses and public parameters are arbitrary types; so are keys and proofs
(Argument, below). -/
structure IndexedRelation (I X W PP : Type) where
  /-- (i, x, w) ∈ R -/
  rel : I → X → W → Prop
  /-- pp(i) -/
  pp : I → PP

/-- L(i) := {x : ∃ w, (i, x, w) ∈ R} and L(⊥) := ∅.  none is ⊥. -/
def IndexedRelation.L {I X W PP : Type} (R : IndexedRelation I X W PP) : Option I → Set X
  | some i => {x | ∃ w, R.rel i x w}
  | none => ∅

/-- Helper.  (i*, x, w) ∈ R for i* ∈ {indices} ∪ {⊥}; no triple with i* = ⊥ is in R.  (Our
convention; it changes nothing, because x ∉ L(⊥) already puts an accepted session into the event of
`HasIndexBinding`.) -/
def IndexedRelation.rel' {I X W PP : Type} (R : IndexedRelation I X W PP) : Option I → X → W → Prop
  | some i, x, w => R.rel i x w
  | none, _, _ => False

/-! ## Syntax -/

/-- ARG = (C, P, V): committer, prover and verifier, each a tree of queries. The prover keeps no
state from one session to the next, because the only output of P is the proof. So one session can
affect another only through ivk, isk, f and the inputs x and w. -/
structure Argument (lam : ℕ) (I X W IVK ISK Pf : Type) where
  /-- Commits to an index: the first key is for V, the second for P. -/
  C : I → OracleAlgorithm lam (IVK × ISK)
  /-- Makes a proof. -/
  P : ISK → X → W → OracleAlgorithm lam Pf
  /-- Decides; true is a yes. V may flip coins. These coins are included in
  every probability in which V runs, and in `badKeys` they are included in the inner probability. -/
  V : IVK → X → Pf → OracleAlgorithm lam Bool

section Properties
variable {lam : ℕ} {I X W PP IVK ISK Pf : Type}
variable (R : IndexedRelation I X W PP) (A : Argument lam I X W IVK ISK Pf)

/-! ## Completeness -/

/-- Helper. What V says to one proof that P makes, with both keys given.
-/
def sessionExp (ivk : IVK) (isk : ISK) (x : X) (w : W) : OracleAlgorithm lam Bool := do
  let π ← A.P isk x w
  A.V ivk x π

/-- What V says in an honest session behind a fresh commitment to i. In this
experiment and in `bindingExp` V's run is a step of the experiment, and the event speaks
of its output bit. -/
def completenessExp (i : I) (x : X) (w : W) : OracleAlgorithm lam Bool := do
  let (ivk, isk) ← A.C i
  sessionExp A ivk isk x w

/-- An honest session on anything in R ends in a no with chance α or less; oracle and
coins are both random. -/
def HasCompletenessError (α : ℝ≥0∞) : Prop :=
  ∀ i x w, R.rel i x w → Pr (completenessExp A i x w) (fun _ => {b | b = false}) ≤ α

/-- Perfect completeness, that is, completeness error 0. -/
def IsPerfectlyComplete : Prop := HasCompletenessError R A 0

/-- The event of `HasRefinedCompletenessError`, the bad keys for a fixed f: the keys for which some
(x, w) that fits i in R gets a no in an honest session with chance over α_P.  Here f and the key
are fixed, and the chance is over P's coins alone (and over V's coins, if it has any).
The ∃ over (x, w) is part of the event: a single such pair makes the key bad. -/
def badKeys (αP : ℝ≥0∞) (i : I) (f : Oracle lam) : Set (IVK × ISK) :=
  {key | ∃ x w, R.rel i x w ∧ PrCoins f (sessionExp A key.1 key.2 x w) {b | b = false} > αP}

/-- Two errors: whatever i is, C hands out a bad key (for α_P)
with chance α_C or less, oracle and coins both random.  (The event is
measurable whatever the sets of instances and witnesses are; the proof is not included in this
release.) -/
def HasRefinedCompletenessError (αC αP : ℝ≥0∞) : Prop :=
  ∀ i, Pr (A.C i) (fun f => badKeys R A αP i f) ≤ αC

/-! ## Index binding -/

/-- An extractor is two functions, without coins.
E_i names an index i*, and sees the key and the committer's trace alone; E_w names a witness, and
also sees x, π and the prover's trace. No bound on running time is asked, as in the work that this
protocol builds on (CREDITS.md, "Further work"): the two functions are arbitrary.
The witness clause of `HasIndexBinding` is then empty (the proof is not included in this release).
E_w always answers with a witness, so the set of witnesses must be non-empty: if it is empty (and
there is at least one ivk, one instance and one proof), no extractor exists and index binding fails
even for a verifier that rejects everything. -/
structure Extractor (lam : ℕ) (I X W IVK Pf : Type) where
  Ei : IVK → Trace lam → Option I
  Ew : IVK → Trace lam → X → Pf → Trace lam → W

/-- Helper.  What the experiment of `HasIndexBinding` produces: V's bit, i*, x and w. -/
structure BindingOutcome (I X W : Type) where
  accept : Bool
  iStar : Option I
  x : X
  w : W

/-- The experiment of `HasIndexBinding`, step by step.  The adversary is a committer C~ with output
(ivk, isk~) and a prover P~ with input isk~; isk~ is any state, of any type St, that C~ hands
over, and P~ is given nothing else.  V's own queries enter neither trace. -/
def bindingExp {St : Type} (E : Extractor lam I X W IVK Pf) (Ct : OracleAlgorithm lam (IVK × St))
    (Pt : St → OracleAlgorithm lam (X × Pf)) : OracleAlgorithm lam (BindingOutcome I X W) := do
  let ((ivk, st), trC) ← Ct.withTrace
  let iStar := E.Ei ivk trC
  let ((x, π), trP) ← (Pt st).withTrace
  let w := E.Ew ivk trC x π trP
  let b ← A.V ivk x π
  pure ⟨b, iStar, x, w⟩

/-- The event of `HasIndexBinding`: a yes, though i* has no witness for x, or not the one named. -/
def bindingBad : Set (BindingOutcome I X W) :=
  {o | o.accept = true ∧ (o.x ∉ R.L o.iStar ∨ ¬ R.rel' o.iStar o.x o.w)}

/-- The bound of `HasIndexBinding` for a named extractor E: C~ and P~ that stay within t_C and t_P
hash calls reach bindingBad with chance ε(t_C, t_P) or less. -/
def HasIndexBindingWith (E : Extractor lam I X W IVK Pf) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (tC tP : ℕ) (St : Type) (Ct : OracleAlgorithm lam (IVK × St)) (Pt : St → OracleAlgorithm lam (X × Pf)),
    Ct.QueryBound tC → (∀ st, (Pt st).QueryBound tP) →
      Pr (bindingExp A E Ct Pt) (fun _ => bindingBad R) ≤ ε tC tP

/-- Index-binding knowledge soundness:
the bound above is met by an extractor, and one serves all budgets. -/
def HasIndexBinding (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∃ E : Extractor lam I X W IVK Pf, HasIndexBindingWith R A E ε

/-! ## Index privacy -/

/-- The adversarial verifier V~.  It is handed ivk and, session
by session, x_j and π_j; it can query f whenever it likes; it asks for a further session or halts.
As a tree: its state is the subtree that it has reached.
* halt       : halts (its output is a function of its view, so it is not recorded),
* query q k  : asks the random oracle,
* sample n k : draws r from {0,..,n} with its internal randomness,
* request k  : requests the next session and continues as k x_j π_j.
A request carries no message to the environment, as in that work's formula (at Env, below). -/
inductive AdvVerifier (lam : ℕ) (X Pf : Type) : Type
  | halt : AdvVerifier lam X Pf
  | query (q : RandomOracleDomain) (k : Digest lam → AdvVerifier lam X Pf) : AdvVerifier lam X Pf
  | sample (n : ℕ) (k : Fin (n + 1) → AdvVerifier lam X Pf) : AdvVerifier lam X Pf
  | request (k : X → Pf → AdvVerifier lam X Pf) : AdvVerifier lam X Pf

/-- No branch of V~ holds more than t query nodes, summed over all
sessions (also branches that no oracle produces, as in
OracleAlgorithm.QueryBound). -/
def AdvVerifier.QueryBound : AdvVerifier lam X Pf → ℕ → Prop
  | halt, _ => True
  | query _ _, 0 => False
  | query _ k, t + 1 => ∀ r, (k r).QueryBound t
  | sample _ k, t => ∀ r, (k r).QueryBound t
  | request k, t => ∀ x π, (k x π).QueryBound t

/-- The view, View_Real := (ivk, (x_j, π_j)_{j ≤ N}, tr(V~), ρ),
where tr(V~) is the trace of V~'s oracle queries and ρ its coins (the values drawn, in order,
without their ranges).  The view does not record how sessions, queries and draws interleave; V~ is
a fixed algorithm, so the three lists determine both the ranges and the interleaving. -/
structure View (lam : ℕ) (IVK X Pf : Type) where
  ivk : IVK
  sessions : List (X × Pf)
  trace : Trace lam
  coins : List ℕ

/-- The environment Z. In words: Z chooses each pair (x, w) from i and what has
happened so far.
As a formula: (x_j, w_j) ← Z(i, x_1, π_1, ..., x_{j-1}, π_{j-1}). The words allow more than the
formula. Env takes the formula: Z is a function of exactly these arguments. Privacy for such a Z
asks less than the stronger form at the end of this file, which takes the words, as we read them.
The formula has ← for Z (and := for the extractor), so Z may be randomised; Env is a deterministic
function. This loses nothing: a Z with coins and memory is a mixture of deterministic ones (argued
on paper, not proved in Lean), and the bound of `HasIndexPrivacy` passes to mixtures (under
hypotheses that are not all named here; the theorem is not included in this release).
Z has no sight of V~'s queries and no oracle. -/
abbrev Env (I X W Pf : Type) : Type := I → List (X × Pf) → X × W

/-- (i, x_j, w_j) ∈ R: on index i, Z outputs only pairs in R.
Z is total, so an index with empty L(i) has no valid Z, and index privacy asks nothing for it. -/
def Env.IsValid (Z : Env I X W Pf) (i : I) : Prop :=
  ∀ hist, R.rel i (Z i hist).1 (Z i hist).2

/-- Beyond the formula at Env, above. The form of environment that the two loops
below take, so that one pair of loops serves `HasIndexPrivacy` and its stronger form (end of this
file): a function of V~'s whole view so far, which may also decline (none); then the experiment
ends. It is chosen after i, so it knows i.  For `HasIndexPrivacy`, read `Z v` in the loops as
Z(i, x_1, π_1, ..., x_{j-1}, π_{j-1}); Env.onView and HasIndexPrivacyWith below make it so. -/
abbrev ViewEnv (lam : ℕ) (IVK X W Pf : Type) : Type := View lam IVK X Pf → Option (X × W)

/-- Helper.  Whatever such an environment outputs on index i is in the relation. -/
def ViewEnv.IsValid (Z : ViewEnv lam IVK X W Pf) (i : I) : Prop :=
  ∀ v x w, Z v = some (x, w) → R.rel i x w

/-- The environment `Env` as the loops take it: it reads i, x_1, π_1, ...,
x_{j-1}, π_{j-1} and nothing else of the view, and it never declines. -/
def Env.onView (Z : Env I X W Pf) (i : I) : ViewEnv lam IVK X W Pf :=
  fun v => some (Z i v.sessions)

/-- The sessions of `realExp`. n is the number of sessions still allowed
and v the view so far. N is an upper bound on the number of sessions: an early halt ends the
experiment, and so does a request made after N sessions. -/
def realLoop (Z : ViewEnv lam IVK X W Pf) (isk : ISK) :
    AdvVerifier lam X Pf → ℕ → View lam IVK X Pf → OracleAlgorithm lam (View lam IVK X Pf)
  | .halt, _, v => pure v
  | .query q k, n, v =>
      .query q fun r => realLoop Z isk (k r) n { v with trace := v.trace ++ [(q, r)] }
  | .sample m k, n, v =>
      .sample m fun r => realLoop Z isk (k r) n { v with coins := v.coins ++ [r.val] }
  | .request _, 0, v => pure v
  | .request k, n + 1, v =>
      match Z v with
      | none => pure v
      | some (x, w) =>
        (A.P isk x w).bind fun π =>
          realLoop Z isk (k x π) n { v with sessions := v.sessions ++ [(x, π)] }

/-- What V~ sees beside the honest C and P (View_Real), as one oracle
computation.  The oracle itself is drawn by Pr. -/
def realExp (Vt : IVK → AdvVerifier lam X Pf) (Z : ViewEnv lam IVK X W Pf) (i : I) (N : ℕ) :
    OracleAlgorithm lam (View lam IVK X Pf) := do
  let (ivk, isk) ← A.C i
  realLoop A Z isk (Vt ivk) N ⟨ivk, [], [], []⟩

/-- The simulator S, a stateful randomised algorithm with state
space St.  It starts from pp(i) and N and outputs ivk; it answers every oracle query of V~; it
makes each proof from the instance x_j.  Its type gives it neither i nor any witness w_j.
No bound on running time is asked, as in that work: the three maps are arbitrary randomised maps.
-/
structure Simulator (lam : ℕ) (PP IVK X Pf : Type) where
  St : Type
  init : PP → ℕ → PMF (IVK × St)
  answer : St → RandomOracleDomain → PMF (Digest lam × St)
  prove : St → X → PMF (Pf × St)

/-- The sessions of `idealExp`: the same loop as realLoop, with the
oracle and the prover replaced by S; s is S's state.  The witness w_j is not used. -/
def idealLoop (S : Simulator lam PP IVK X Pf) (Z : ViewEnv lam IVK X W Pf) :
    AdvVerifier lam X Pf → ℕ → View lam IVK X Pf → S.St → PMF (View lam IVK X Pf)
  | .halt, _, v, _ => PMF.pure v
  | .query q k, n, v, s =>
      (S.answer s q).bind fun out =>
        idealLoop S Z (k out.1) n { v with trace := v.trace ++ [(q, out.1)] } out.2
  | .sample m k, n, v, s =>
      (PMF.uniformOfFintype (Fin (m + 1))).bind fun r =>
        idealLoop S Z (k r) n { v with coins := v.coins ++ [r.val] } s
  | .request _, 0, v, _ => PMF.pure v
  | .request k, n + 1, v, s =>
      match Z v with
      | none => PMF.pure v
      | some (x, _) =>
        (S.prove s x).bind fun out =>
          idealLoop S Z (k x out.1) n { v with sessions := v.sessions ++ [(x, out.1)] } out.2

/-- What V~ sees beside S (View_Ideal). -/
def idealExp (S : Simulator lam PP IVK X Pf) (Vt : IVK → AdvVerifier lam X Pf)
    (Z : ViewEnv lam IVK X W Pf) (i : I) (N : ℕ) : PMF (View lam IVK X Pf) :=
  (S.init (R.pp i) N).bind fun out =>
    idealLoop S Z (Vt out.1) N ⟨out.1, [], [], []⟩ out.2

/-- Consistency, as a property of a trace: a repeated query has
one answer. -/
def Trace.Consistent (tr : Trace lam) : Prop :=
  ∀ q r r', (q, r) ∈ tr → (q, r') ∈ tr → r = r'

/-- The requirement of `HasIndexPrivacy` for one i and one Z: within t_V hash calls and N
sessions, V~'s two views lie no more than ζ(t_V, N) apart.  Both are given by their event
probabilities; the ideal experiment has no f, hence prob and not Pr.  The second clause is
the ideal experiment's condition on S, which may choose its answers freely if they are consistent:
the trace of the ideal view is consistent with probability 1.
(Read the body as: bound on V~ → ( distance ≤ ζ ∧ probability = 0 ).) -/
def PrivacyFor (S : Simulator lam PP IVK X Pf) (ζ : ℕ → ℕ → ℝ≥0∞) (i : I)
    (Z : ViewEnv lam IVK X W Pf) : Prop :=
  ∀ (tV : ℕ) (Vt : IVK → AdvVerifier lam X Pf) (N : ℕ), (∀ ivk, (Vt ivk).QueryBound tV) →
    SD (fun T => Pr (realExp A Vt Z i N) (fun _ => T))
       (fun T => prob (idealExp R S Vt Z i N) T) ≤ ζ tV N
    ∧ prob (idealExp R S Vt Z i N) {v | ¬ v.trace.Consistent} = 0

/-- The requirement of `HasIndexPrivacy` for a named simulator S: PrivacyFor holds for every index i
and every valid environment Z of the form `Env`, read through Env.onView. -/
def HasIndexPrivacyWith (S : Simulator lam PP IVK X Pf) (ζ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (i : I) (Z : Env I X W Pf), Z.IsValid R i → PrivacyFor R A S ζ i (Z.onView i)

/-- Statistical index privacy against an environment that sees the index and, beside it, only the
earlier instances and proofs, with error ζ(t_V, N): it holds if some simulator S meets it. One
simulator serves all V~, all budgets and all N. It asks less than the stronger form at the end of
this file. How the two forms stand to the paper's Definition 2.14 is not told here. -/
def HasIndexPrivacy (ζ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∃ S : Simulator lam PP IVK X Pf, HasIndexPrivacyWith R A S ζ

/-! ## Summary of the primitive -/

/-- The primitive; other files call it a doubly
zero-knowledge commit-and-prove argument.  It joins completeness, index binding and index
privacy, each with an error of its own.
HasIndexPrivacy asks less than the stronger form at the end of this file. λ is fixed here, as in
every definition of this file: each definition speaks of one fixed λ, and nothing in the file lets λ
grow.
Errors are values in [0, ∞], so a bound that is 1 or more makes its inequality trivially true: the
three bounds of a theorem of this form are part of what a reader must check. -/
structure IsZKCPArg (α : ℝ≥0∞) (ε ζ : ℕ → ℕ → ℝ≥0∞) : Prop where
  completeness : HasCompletenessError R A α
  indexBinding : HasIndexBinding R A ε
  indexPrivacy : HasIndexPrivacy R A ζ

/-- The same with `HasRefinedCompletenessError`'s completeness error (α_C, α_P). -/
structure IsZKCPArgRefined (αC αP : ℝ≥0∞) (ε ζ : ℕ → ℕ → ℝ≥0∞) : Prop where
  completeness : HasRefinedCompletenessError R A αC αP
  indexBinding : HasIndexBinding R A ε
  indexPrivacy : HasIndexPrivacy R A ζ

/-! ## Beyond `HasIndexPrivacy` and the summary: a stronger form -/

/-- Not `HasIndexPrivacyWith`, but stronger: it takes the words on Z (at Env, above), as we read
them, that Z chooses from what has happened so far: Z is given V~'s whole view so far, so V~ can
steer the choice of instances by its queries and coins. In addition, and beyond `Env`, Z may
decline. It implies `HasIndexPrivacyWith` with the same S and ζ, because `Env`'s Z is a special case
(the step is in KL.Single.plain). The two forms differ
(the proof is not included in this release). Its Z is a function with no coins of its own;
that this loses nothing is argued at Env for HasIndexPrivacy alone, on paper, and no theorem of the
library carries this form to a Z that tosses coins. -/
def HasStrongIndexPrivacyWith (S : Simulator lam PP IVK X Pf) (ζ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (i : I) (Z : ViewEnv lam IVK X W Pf), Z.IsValid R i → PrivacyFor R A S ζ i Z

/-- Not `IsZKCPArg`. The primitive with the extractor E and the simulator S named, so that a
reader can inspect them, and with the stronger form of privacy. It implies IsZKCPArg (here by KL.Single.plain). -/
structure IsZKCPArgWith (E : Extractor lam I X W IVK Pf) (S : Simulator lam PP IVK X Pf)
    (α : ℝ≥0∞) (ε ζ : ℕ → ℕ → ℝ≥0∞) : Prop where
  completeness : HasCompletenessError R A α
  indexBinding : HasIndexBindingWith R A E ε
  indexPrivacy : HasStrongIndexPrivacyWith R A S ζ

end Properties

end CommitAndProve
