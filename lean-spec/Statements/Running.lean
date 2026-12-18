-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Statements.HeldProofs
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {Keys Published Instance Proof ProvingStep : Type}

/-! **Possible executions of a prover with a state.** Take a prover with a state, a hash function, keys and secrets. A _possible execution_ of the prover consists of the published value and the list of all instances and proofs in a view. This view has positive probability in the real execution, under this hash function and these keys, of some session with these secrets (`StatefulProver.Session.real`). -/
def StatefulProver.possibleRuns
    (Z : StatefulProver Keys Published Instance Proof) (hash : Hash)
    (keys : Keys) (secrets : Z.Secrets) :
    Set (Published × List (Instance × Proof)) :=
  {result | ∃ n k, ∃ session : Z.Session n k, session.secrets = secrets ∧
    ∃ view ∈ ((session.real keys).run hash).support,
      result = (view.key, view.proofs)}

/-! **Query bounds of a prover with a state.** A prover with a state has the _query bounds_ $a$ and $b$ if, on any input, it makes at most $a$ hash queries at its start and at most $b$ for a proof. -/
def StatefulProver.QueryBound
    (Z : StatefulProver Keys Published Instance Proof) (a b : ℕ) : Prop :=
  (∀ keys secrets, (Z.start keys secrets).QueryBound a) ∧
    ∀ keys state x u, (Z.prove keys state x u).QueryBound b

/-! **Idle instances and activity bounds.** Let a set of instances be given, the _idle instances_, and let $t \in \mathbb{N} \cup \{\infty\}$. A prover with a state _has the activity bound_ $t$ if it makes no hash query for an idle instance, and admits any other instance only after fewer than $t$ instances that aren't idle instances. -/
def StatefulProver.WorksAtMost
    (Z : StatefulProver Keys Published Instance Proof)
    (idle : Set Instance) (t : ℕ∞) : Prop :=
  (∀ keys state, ∀ x ∈ idle, ∀ u, (Z.prove keys state x u).QueryBound 0) ∧
    ∀ secrets earlier, ∀ x ∉ idle, ∀ u, Z.Admits secrets earlier x u →
      earlier.countP (· ∉ idle) < t

/-! **Mixed provers.** Let $Z_0, \dots, Z_m$ be provers with a state, for the same keys, published values, instances and proofs. Their _mixed prover_ draws $i$ uniformly from $\{0, \dots, m\}$ at the start, and then acts as $Z_i$. Its secrets and its witnesses have one entry for each $Z_i$. It admits what every $Z_i$ admits with its entries. -/
def StatefulProver.mixed {m : ℕ}
    (Z : Fin (m + 1) → StatefulProver Keys Published Instance Proof) :
    StatefulProver Keys Published Instance Proof where
  Secrets := ∀ i, (Z i).Secrets
  Witness := ∀ i, (Z i).Witness
  State := Σ i, (Z i).State
  start keys secrets := .sample m fun i => do
    let (published, state) ← (Z i).start keys (secrets i)
    pure (published, ⟨i, state⟩)
  prove := fun keys ⟨i, state⟩ x u => do
    let (proof, state) ← (Z i).prove keys state x (u i)
    pure (proof, ⟨i, state⟩)
  Admits secrets earlier x u :=
    ∀ i, (Z i).Admits (secrets i) earlier x (u i)

/-! **Secret seeds and seed formats.** A _secret seed_ is a digest (`Digest`). A _seed format_ consists of the following.

- A function maps a secret seed, a number, called the _counter_, and a bit string to a _seed input_ for the hash function. The seed input determines the secret seed and the counter.
- For each $m$, a bijection maps the $m$-tuples of digests to the numbers below $2^{256 m}$. -/
structure SeedFormat where
  input : (seed : Digest) → (counter : ℕ) → BitString → BitString
  determines : ∀ seed counter x seed' counter' x',
    input seed counter x = input seed' counter' x' →
      seed = seed' ∧ counter = counter'
  value : ∀ m, (Fin m → Digest) ≃ Fin ((2 ^ 256) ^ m)

/-! **Prover histories.** A _prover history_ consists of three lists:

- the instances and witnesses that the prover was given;
- the numbers that it computed from secret seeds, each with the greatest value that it could have had;
- its query log (`Trace`) without the queries for next digests of secret seeds (`SeedFormat.next`). -/
structure ProverHistory (ProvingStep : Type) where
  steps : List ProvingStep := []
  numbers : List (ℕ × ℕ) := []
  trace : Trace := []

/-! **Seed schedules.** A _seed schedule_ says which secret seeds a prover makes and which it uses. It consists of four functions, each of which reads the prover history (`ProverHistory`). Secret seeds are numbered from $0$.

The first function returns a bit string to be hashed, with or without a digest as a further argument. The second returns, from two digests, a list with one entry for each new secret seed. An entry asks for a fresh one, or is a pair of the number of a secret seed and a function from lists of secret seeds to bit strings.
A number in $\{0, \dots, N\}$ is computed from several digests, its _digest blocks_. The third function returns a number of extra digest blocks from $N$. The fourth returns, from $N$ and $j$, the number of the secret seed for digest block $j$. -/
structure SeedSchedule (ProvingStep : Type) where
  hashed : ProverHistory ProvingStep → (first : Option Digest) → BitString
  newSeeds : ProverHistory ProvingStep → Digest → Digest →
    List (Option (ℕ × (List Digest → BitString)))
  extraBlocks : ProverHistory ProvingStep → (N : ℕ) → ℕ
  seedOfBlock : ProverHistory ProvingStep → (N j : ℕ) → ℕ

/-! **Seed states.** A _seed state_ consists of a prover history, a list of secret seeds and a counter for each $i \in \mathbb{N}$, that of secret seed $i$. Initially all lists are empty and all counters are $0$. -/
structure SeedState (ProvingStep : Type)
    extends ProverHistory ProvingStep where
  seeds : List Digest := []
  counters : ℕ → ℕ := 0

/-! **The next digest of a secret seed.** In a seed state, the _next digest_ of secret seed $i$ with a bit string $x$ is the hash, under the proof-of-work fallback (`withWorkFallback`), of the seed input for this secret seed, its counter and $x$. The counter then increases by $1$. If there is no secret seed $i$, the last one is used with its counter, and if there is none at all, a fixed digest with the counter for $i = 0$. -/
def SeedFormat.next (F : SeedFormat) (i : ℕ) (x : BitString) :
    StateT (SeedState ProvingStep) RandomizedAlgorithm Digest := do
  let s ← get
  let i := min i (s.seeds.length - 1)
  let counter := s.counters i
  set { s with counters := Function.update s.counters i (counter + 1) }
  withWorkFallback (.query (F.input (s.seeds.getD i default) counter x) .done)

/-! **Execution under a seed format and a seed schedule.** When a randomized oracle algorithm _runs under_ a seed format $F$ and a seed schedule $K$, each draw is replaced by a number that is computed from secret seeds. The execution reads and updates a seed state (`SeedState`). A query of the algorithm is made as usual, and enters the prover history with its answer.
Let the algorithm draw from $\{0, \dots, N\}$ when the prover history has $a$ numbers.

1. If $N + 1$ divides $2^{256}$, let $m_0 = 1$. Otherwise let $m_0$ be least with $2^{256 (m_0 - 1)} \ge (N + 1)(a + 1)(a + 2)$. Let $m$ be $m_0$ plus the number of extra digest blocks that $K$ gives.
2. For $j = 0, \dots, m - 1$ in order, digest block $j$ is the next digest (`SeedFormat.next`), with the empty bit string, of the secret seed that $K$ gives for it.
3. The bijection of $F$ maps the digest blocks to a number. Its remainder modulo $N + 1$ is the number drawn, and enters the prover history with $N$. -/
def SeedFormat.run {α : Type} (F : SeedFormat)
    (K : SeedSchedule ProvingStep) : RandomizedAlgorithm α →
      StateT (SeedState ProvingStep) RandomizedAlgorithm α
  | .done result => pure result
  | .query input next => do
      let answer ← RandomizedAlgorithm.query input .done
      let s ← get
      set { s with trace := s.trace ++ [(input, answer)] }
      F.run K (next answer)
  | .sample N next => do
      let history := (← get).toProverHistory
      let a := history.numbers.length
      let m := if N + 1 ∣ 2 ^ 256 then 1
        else Nat.clog (2 ^ 256) ((N + 1) * (a + 1) * (a + 2)) + 1
      let m := m + K.extraBlocks history N
      let block (j : ℕ) := F.next (K.seedOfBlock history N j) []
      let blocks ← (List.range m).mapM block
      let n := Fin.ofNat (N + 1) (F.value m (blocks.getD · default))
      let s ← get
      set { s with numbers := s.numbers ++ [(n.val, N)] }
      F.run K (next n)

/-! **Addition of secret seeds.** Under a seed format and a seed schedule $K$, secret seeds are _added_ to a seed state in three steps. The functions of $K$ read the prover history from before the first step.

1. The bit string that $K$ gives without a digest is hashed, and then the one that it gives with the resulting digest. Both are hashed under the proof-of-work fallback (`withWorkFallback`), and both queries enter the prover history.
2. From both digests, $K$ gives a list of entries. The first $1023$ are kept if the prover history has no instance yet, and the first $15$ otherwise. An entry for a fresh secret seed is put in front.
3. For each entry in order, one secret seed is appended. A fresh one is drawn uniformly, and doesn't enter the prover history. For a number $i$ and a function, it is the next digest of secret seed $i$ with the function's value at the secret seeds so far. -/
def SeedFormat.addSeeds (F : SeedFormat)
    (K : SeedSchedule ProvingStep) :
    StateT (SeedState ProvingStep) RandomizedAlgorithm Unit := do
  let history := (← get).toProverHistory
  let first ← withWorkFallback (.query (K.hashed history none) .done)
  let second ← withWorkFallback (.query (K.hashed history (some first)) .done)
  let s ← get
  set { s with trace := s.trace ++
    [(K.hashed history none, first),
      (K.hashed history (some first), second)] }
  let most := if history.steps.isEmpty then 1023 else 15
  let fresh : RandomizedAlgorithm Digest := do
    let n ← RandomizedAlgorithm.sample (2 ^ 256 - 1) .done
    pure (n.val.testBit ·)
  for new in none :: (K.newSeeds history first second).take most do
    let seeds := (← get).seeds
    let derive : ℕ × (List Digest → BitString) → _
      | (i, x) => F.next i (x seeds)
    let seed ← new.elim (liftM fresh) derive
    let s ← get
    set { s with seeds := seeds ++ [seed] }

/-! **Provers with secret seeds.** Let $Z$ be a prover with a state and $F$ a seed format (`SeedFormat`), and let a set of idle instances be given (`StatefulProver.WorksAtMost`). The prover $Z$ _with secret seeds_ acts as $Z$ does, but computes its random numbers from secret seeds.

- Its secrets are secrets of $Z$ with a seed schedule $K$ (`SeedSchedule`). It has the witnesses of $Z$, and admits what $Z$ admits. Beside $K$ and the state of $Z$, it keeps a seed state (`SeedState`).
- At the start, it adds secret seeds (`SeedFormat.addSeeds`) to the initial seed state, and runs the start of $Z$ under $F$ and $K$ (`SeedFormat.run`).
- For a proof, it appends instance and witness to the prover history, adds secret seeds unless this is an idle instance, and runs the algorithm of $Z$ for this proof under $F$ and $K$. -/
def StatefulProver.withSecretSeeds
    (Z : StatefulProver Keys Published Instance Proof)
    (F : SeedFormat) (idle : Set Instance) :
    StatefulProver Keys Published Instance Proof :=
  let ProvingStep := Instance × Z.Witness
  { Secrets := Z.Secrets × SeedSchedule ProvingStep
    Witness := Z.Witness
    State := SeedSchedule ProvingStep × Z.State × SeedState ProvingStep
    start := fun keys (secrets, K) => do
      let ((published, state), s) ←
        (F.addSeeds K *> F.run K (Z.start keys secrets)).run {}
      pure (published, K, state, s)
    prove := fun keys (K, state, s) x u => do
      let A := F.run K (Z.prove keys state x u)
      let ((proof, state), s) ←
        (if x ∈ idle then A else F.addSeeds K *> A).run
          { s with steps := s.steps ++ [(x, u)] }
      pure (proof, K, state, s)
    Admits := fun (secrets, _) => Z.Admits secrets }

/-! **Aborting provers.** Let $Z$ be a prover with a state, and let $N, b \in \mathbb{N}$. The _aborting prover_ runs an algorithm that it is given, which need not return a proof. It has the secrets, states and start of $Z$. Its instances and proofs are those of $Z$ and a further value $\bot$.

A witness is a _proving attempt_, which maps keys and a state to an algorithm with at most $b$ hash queries (`Bounded`). This algorithm returns a proof with the next state, or $\bot$. In the second case the prover answers $\bot$ and keeps its state.
- The instance $\bot$ is admitted with a proving attempt that returns $\bot$ for all keys, states, hash functions and draws.
- An instance $x$ of $Z$ is admitted with a proving attempt if fewer than $N$ earlier instances differ from $\bot$, and some witness $u$ has two properties. The prover $Z$ admits $x$ and $u$ after these instances. For all keys, states and hash functions, the result of the proving attempt has the same distribution as that of $Z$ at $x$ and $u$. -/
def StatefulProver.aborting
    (Z : StatefulProver Keys Published Instance Proof) (N b : ℕ) :
    StatefulProver Keys Published (Option Instance) (Option Proof) :=
  { Z with
    Witness := Keys → Z.State → Bounded b (Option (Proof × Z.State))
    prove keys state _ attempt := do
      let some (proof, next) ← (attempt keys state).val | pure (none, state)
      pure (some proof, next)
    Admits secrets earlier disclosed attempt :=
      let Returns (A : _ → _ → RandomizedAlgorithm _) := ∀ keys state hash,
        (attempt keys state).val.run hash = (A keys state).run hash
      match disclosed with
      | none => Returns fun _ _ => pure none
      | some x => earlier.reduceOption.length < N ∧
        ∃ u, Z.Admits secrets earlier.reduceOption x u ∧
          Returns fun keys state => some <$> Z.prove keys state x u }

/-! **Precomputation commands.** Let $x$ be an instance, $u$ a witness and $i$ the number of a precomputed proof. A _precomputation command_ is one of the following:

- to _precompute_ a proof of $x$ with $u$;
- to _deliver_ a proof of $x$ with $u$, using precomputed proof $i$;
- to _lose_ precomputed proof $i$. -/
inductive PrecomputeCommand (Instance Witness : Type)
  | precompute (x : Instance) (u : Witness)
  | deliver (x : Instance) (u : Witness) (index : ℕ)
  | lose (index : ℕ)

/-! **Precomputing provers.** Let $Z$ be a prover with a state, and let $N \in \mathbb{N}$. The _precomputing prover_ may make a proof ahead and deliver it later. It has the secrets of $Z$, and its witnesses are precomputation commands (`PrecomputeCommand`). Its instances and proofs are those of $Z$ and a further value $\bot$.

It starts as $Z$ does. Beside the state of $Z$, it keeps the numbers drawn at the start (`RandomizedAlgorithm.withDraws`) and a list of _precomputed proofs_, numbered by their present places from $0$. A precomputed proof is a list of numbers with an algorithm _without its results_, in which all results are replaced by one fixed value. For a precomputation command with instance $x$, witness $u$ and number $i$, let $A$ be the algorithm by which $Z$ proves $x$ with $u$, under the keys and from its present state.
To precompute, the prover runs $A$, and appends $A$ without its results and the numbers drawn to the list. To lose, it removes precomputed proof $i$, if there is one. In both cases it answers $\bot$, and the state of $Z$ is kept.
A precomputed proof _matches_ $x$ and $u$ if its algorithm is $A$ without its results. To deliver, the prover runs $A$, which gives the proof and the next state of $Z$. If precomputed proof $i$ matches $x$ and $u$, it is removed, and its numbers, followed by zeros, are the coins of $A$ (`RandomizedAlgorithm.withCoins`). Otherwise $A$ runs with new draws, and the list is kept.
A precomputation command to deliver is admitted if the instance is $x$, fewer than $N$ earlier instances differ from $\bot$, and $Z$ admits $x$ and $u$ after these. The other precomputation commands are admitted if the instance is $\bot$, with no condition on $x$, $u$ or $i$. -/
def StatefulProver.precomputing
    (Z : StatefulProver Keys Published Instance Proof) (N : ℕ) :
    StatefulProver Keys Published (Option Instance) (Option Proof) where
  Secrets := Z.Secrets
  Witness := PrecomputeCommand Instance Z.Witness
  State := Z.State × List ℕ × List (RandomizedAlgorithm Unit × List ℕ)
  start keys secrets := do
    let ((published, state), startDraws) ← (Z.start keys secrets).withDraws
    pure (published, state, startDraws, [])
  prove := fun keys (state, startDraws, kept) _ => fun
    | .precompute x u => do
      let A := Z.prove keys state x u
      let (_, numbers) ← A.withDraws
      pure (none, state, startDraws, kept ++ [(discard A, numbers)])
    | .lose i => pure (none, state, startDraws, kept.eraseIdx i)
    | .deliver x u i => do
      let A := Z.prove keys state x u
      match kept[i]?.filter fun (run, _) => run = discard A with
      | some (_, numbers) =>
        let (proof, state) ← (A.withCoins (numbers.getD · 0)).toRandomized
        pure (some proof, state, startDraws, kept.eraseIdx i)
      | none =>
        let (proof, state) ← A
        pure (some proof, state, startDraws, kept)
  Admits secrets earlier disclosed
    | .deliver x u _ => disclosed = some x ∧ earlier.reduceOption.length < N ∧
        Z.Admits secrets earlier.reduceOption x u
    | _ => disclosed = none

end Statements
