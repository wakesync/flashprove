-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FreeSigns
import Proofs.Earlier.RenewalTheorems
import Proofs.Earlier.Signs
import Proofs.Earlier.SmallDescriptions
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The history of a service.** Here a _turn_ of a service (`Service`) is any call of its algorithm $\mathrm{batch}$. The _history_ of a service consists of the mode and the client requests of each turn so far, and of the following.

- Each ask, as the number of turns before it and the number of its batch, without what is asked. If bits are added after the keys (`Service.withBits`), the adversary's asks don't enter, only one ask after each turn.
- Each number drawn, with the greatest value that it could have had.
- The query log (`Trace`), without the queries that derive a digest from a key. -/
structure KeyHistory (Mode : Type) where
  turns : List (Mode × List ClientRequest) := []
  asks : List (ℕ × ℕ) := []
  numbers : List (ℕ × ℕ) := []
  trace : Trace := []

/-! **Key schedules.** A _key schedule_ says how a service derives its random numbers from _keys_, which are digests (`Digest`) numbered from $0$. It consists of the following.

A key, a counter and a further bit string give an input to the hash function. The input determines the key and the counter.
The history gives a bit string to be hashed, and with its digest a second one. With both digests, it gives a list of new keys. Each is either fresh, or is named by the number of an earlier key and a function from the keys to a bit string.
A number is drawn from several digests, its blocks (`KeySchedule.run`). The history and the number's greatest value say how many extra blocks it has, and which key gives block $j$. A bijection turns $m$ blocks into a number below $2^{256 m}$. -/
structure KeySchedule (Mode : Type) where
  input : (key : Digest) → (counter : ℕ) → BitString → BitString
  determines : ∀ key counter x key' counter' x',
    input key counter x = input key' counter' x' →
      key = key' ∧ counter = counter'
  hashed : KeyHistory Mode → (first : Option Digest) → BitString
  newKeys : KeyHistory Mode → Digest → Digest →
    List (Option (ℕ × (List Digest → BitString)))
  extraBlocks : KeyHistory Mode → (N : ℕ) → ℕ
  keyOfBlock : KeyHistory Mode → (N j : ℕ) → ℕ
  value : ∀ m, (Fin m → Digest) ≃ Fin ((2 ^ 256) ^ m)

/-! **What is kept for the keys.** Beside its history, the service keeps its keys and a counter for each, which starts at $0$. -/
structure KeyState (Mode : Type) extends KeyHistory Mode where
  keys : List Digest := []
  counters : ℕ → ℕ := 0

/-! **The next digest of a key.** The _next digest_ of key $i$ with a bit string $x$ is the hash of the input for this key, its counter and $x$, under the work rule (`workFallback`). The counter then increases by $1$. If there is no key $i$, the last key is used. -/
def KeySchedule.next {Mode : Type} (K : KeySchedule Mode) (i : ℕ)
    (x : BitString) :
    StateT (KeyState Mode) RandomizedAlgorithm Digest := do
  let s ← get
  let i := min i (s.keys.length - 1)
  let counter := s.counters i
  set { s with counters := Function.update s.counters i (counter + 1) }
  withWorkFallback (.query (K.input (s.keys.getD i default) counter x) .done)

/-! **Numbers derived from keys.** An algorithm (`RandomizedAlgorithm`) _runs under_ a key schedule (`KeySchedule`) as usual, except for the numbers that it draws. Its own queries and these numbers enter the history.
Let it draw from $\{0, \dots, N\}$ after $a$ earlier numbers. Let $m = 1$ if $N + 1$ divides $2^{256}$, and otherwise let $m$ be least with $2^{256 (m - 1)} \ge (N + 1)(a + 1)(a + 2)$. Add the number of extra blocks to $m$. For each $j < m$, _block_ $j$ is the next digest, with the empty string, of the key that the schedule names. The schedule turns the blocks into a number, whose remainder modulo $N + 1$ is the number drawn. -/
def KeySchedule.run {Mode α : Type} (K : KeySchedule Mode) :
    RandomizedAlgorithm α → StateT (KeyState Mode) RandomizedAlgorithm α
  | .done result => pure result
  | .query input next => do
      let answer ← RandomizedAlgorithm.query input .done
      modify fun s =>
        { s with trace := s.trace ++ [(input, answer)] }
      K.run (next answer)
  | .sample N next => do
      let history := (← get).toKeyHistory
      let a := history.numbers.length
      let m := if N + 1 ∣ 2 ^ 256 then 1
        else Nat.clog (2 ^ 256) ((N + 1) * (a + 1) * (a + 2)) + 1
      let m := m + K.extraBlocks history N
      let blocks ← (List.range m).mapM fun j =>
        K.next (K.keyOfBlock history N j) []
      let n := Fin.ofNat (N + 1) (K.value m (blocks.getD · default))
      modify fun s => { s with numbers := s.numbers ++ [(n.val, N)] }
      K.run (next n)

/-! **Adding keys.** To _add keys_, a service hashes the two bit strings that its key schedule (`KeySchedule`) gives, under the work rule, and logs both queries. It adds one fresh key, and then the schedule's new keys in order, but at most $1023$ before the first turn and $15$ later. A fresh key is uniform. Any other is the next digest (`KeySchedule.next`) of the key that it names, with the bit string that its function gives at the keys so far. -/
def KeySchedule.addKeys {Mode : Type} (K : KeySchedule Mode) :
    StateT (KeyState Mode) RandomizedAlgorithm Unit := do
  let history := (← get).toKeyHistory
  let first ← withWorkFallback (.query (K.hashed history none) .done)
  let second ← withWorkFallback (.query (K.hashed history (some first)) .done)
  modify fun s => { s with trace := s.trace ++
    [(K.hashed history none, first),
      (K.hashed history (some first), second)] }
  let most := if history.turns.isEmpty then 1023 else 15
  let fresh : RandomizedAlgorithm Digest :=
    .sample (2 ^ 256 - 1) fun n => .done fun i => n.val.testBit i
  for new in none :: (K.newKeys history first second).take most do
    let keys := (← get).keys
    let key ← new.elim (liftM fresh) fun (i, x) => K.next i (x keys)
    modify fun s => { s with keys := keys ++ [key] }

/-! **Services with keys.** A service $Z$ (`Service`) _with a key schedule_ (`KeySchedule`) adds keys at the start and at each turn, and then runs the algorithm of $Z$ under the schedule (`KeySchedule.run`). A turn enters the history before its keys are added. An ask is answered as by $Z$, and enters the history. -/
def Service.withKeys {I : Interface} (Z : Service I)
    (K : KeySchedule I.Mode) : Service I where
  State := Z.State × KeyState I.Mode
  start := do
    let ((commitment, published, state), s) ←
      (K.addKeys *> K.run Z.start).run {}
    pure (commitment, published, state, s)
  batch := fun (state, s) mode requests => do
    let ((proofString, package, state), s) ←
      (K.addKeys *> K.run (Z.batch state mode requests)).run
        { s with turns := s.turns ++ [(mode, requests)] }
    pure (proofString, package, state, s)
  ask := fun (state, s) batch what => do
    let (answer, state) ← Z.ask state batch what
    pure (answer, state,
      { s with asks := s.asks ++ [(s.turns.length, batch)] })

/-! **Drawn witnesses.** A _choice of witnesses_ for a verifier description (`ParsedVerifierDescription`) and a set of secrets is a nonempty finite list of prover setups for these (`ProverSetup`) that all have the same prover description. -/
structure WitnessChoices {models}
    (verifierDescription : ParsedVerifierDescription models)
    (own : Set verifierDescription.iop.Secrets) where
  last : ℕ
  proverSetup : Fin (last + 1) → ProverSetup verifierDescription own
  same : ∀ i, (proverSetup i).description = (proverSetup 0).description

/-! **Drawing a service.** The service that _draws one of_ the services $Z_0, \dots, Z_n$ (`Service`) draws $i$ uniformly at the start and then acts as $Z_i$. If a key schedule is given, it does all this with the schedule (`Service.withKeys`). -/
def Service.drawn {I : Interface} {n : ℕ}
    (keys : Option (KeySchedule I.Mode))
    (Z : Fin (n + 1) → Service I) : Service I :=
  let drawn : Service I :=
    { State := Σ i, (Z i).State
      start := .sample n fun i => do
        let (commitment, published, state) ← (Z i).start
        pure (commitment, published, ⟨i, state⟩)
      batch := fun ⟨i, state⟩ mode requests => do
        let (proofString, package, state) ← (Z i).batch state mode requests
        pure (proofString, package, ⟨i, state⟩)
      ask := fun ⟨i, state⟩ batch what => do
        let (answer, state) ← (Z i).ask state batch what
        pure (answer, ⟨i, state⟩) }
  keys.elim drawn drawn.withKeys

end Statements
