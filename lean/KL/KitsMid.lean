-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KitsMid.lean: the worlds between service and simulator: proofs at coins that are fixed ahead, under seals of nothing. -/
import KL.Kits
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits
open VerifiableInference Ride Counted Star
open RandomizedOracleAlgorithm (each)
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
variable {Report Tail : Type}
/-- Answers for the adversary alone. -/
def topped {I : Interface} (c : Star.Layer I) : Star.Layer I := ⟨Entries × c.State, fun σ y => (σ.1.lookup y).or (c.laid σ.2 y),
  fun σ b => (c.batch σ.2 b).bind fun y => .done (y.1, σ.1, y.2), fun σ t a => (c.part σ.2 t a).bind fun y => .done (y.1, σ.1, y.2)⟩
/-- Committed.release with one copy, from its parts. -/
def released (P : Committed ℕ Unit) (commitment : Commitment) (copy : Tree) (head : Bytes) (result : Bytes × (ℕ → Bytes)) (proof : Bytes) : Release ℕ :=
  let weightsFile := head ++ result.1 ++ proof; let tree (n : ℕ) := [copy].getD (n - 1) default
  { commitment, weightsFile
    namesFile n := littleEndian 4 n ++ (tree n).root ++ result.2 n
    statement n := do pure (digestBytes commitment ++ (← hash (tagged 9 (weightsFile.take (66 + P.indexLength)))) ++ (← hash (tagged 9 (littleEndian 4 n ++ (tree n).root ++ result.2 n))))
    trees n := [(P.copy.1, tree n)]
    data n := (result.1, result.2 n) }
/-- The same frame and copy, on an anchor and a seal that hold nothing. -/
abbrev toy (P : Committed ℕ Unit) : Committed ℕ Unit := { P with
  anchor := (P.anchor.1, ⟨1, 0, .salted 1 false, false⟩), Randomness := Unit, leaf _ _ _ _ := ([], []), sampleLabel := "", sampleFrame := [], sealTree := 0, answerLength := 0, answer _ _ _ _ := ([], []) }
def sealInput (salt content : Bytes) : Bytes := tagged 1 (content ++ [] ++ salt ++ littleEndian 4 0 ++ littleEndian 2 (leafMark 0 0))
/-- What such a seal holds. -/
def nothing (salt : Bytes) : DA Bytes := do
  let root ← (LeafRule.salted 1 false).hash 0 salt []
  pure (root ++ (← (Cell.coin 0).value (← chain zeros "" (root ++ [])).state) ++ [])
namespace Life
variable (A : Life Report Tail) (c : Bool) (x : A.Secrets) (t : Tail) (r : A.T.Randomness × Salts) (s : List Bytes) (z : Digest) (τ : Tosses)
def result (o : A.T.Randomness) := ((A.held c x t o s ⟨default, z, τ⟩).play τ).result
def attempts := (A.tries c x t r.1 s (digestBytes z)).salted (half c r.2)
/-- The tree of the copy, and the root over it. -/
def copied : DA (Tree × Bytes) := do
  let tree ← (A.part c).copy.2.build fun place => (half c r.2 (1, 1, place), A.copy c x r.1 s place)
  pure (tree, ← hash (tagged 21 tree.root))
/-- The head of the file and the moves along the coins, under a given root of the seal; and the release, but for the bytes of the proof. -/
def thin (sealed : Bytes) : DA (Option ((Bytes × List Step) × (Bytes → Release ℕ))) := do
  let P := A.part c; let a := A.attempts c x t r s z false; let y := A.result c x t s z τ r.1
  let (tree, top) ← A.copied c x r s
  let commitment ← P.commitment sealed
  let moves ← steps τ P.anchor.1 P.sealName a.2 0 []
  let head := a.1 ++ sealed ++ top
  pure (if y.2 then some ((head, moves), released P commitment tree head y.1) else none)
end Life
variable [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} {c : Star.Layer K.face} (φ : (∀ e, (K.life e).Begun) → c.State) {limits : Limits K.face.Mode} (run : Run K.face limits)
def rest (y : ∀ e, (K.life e).Begun) (es : Entries) : RA (ServiceView K.face) := let p e := ((y e).2.2.1.commitment, (y e).2.files)
  ((topped c).world (.done (default, p, es, φ y))).steps run.scheduler (run.adversary default p) run.batchCount { commitment := default, published := p } (es, φ y)
def real (x : K.Secrets) (y : ∀ e, (K.life e).Begun) : (plainly (K.service x)).State := (fun e => ((y e).2, [], none, (y e).1, []), [])
abbrev feigning (x : K.Secrets) : Star.Layer K.face := K.program.layer (leakOfAll fun e => (K.life e).node.tells (x e))
def feigned (x : K.Secrets) (y : ∀ e, (K.life e).Begun) : (feigning x).State := ((fun e => ((y e).2, fun _ => none, [], (none, (y e).1), []), []), [])
variable (K) in
/-- Strings, heads and moves. -/
abbrev Told : Type := Fin K.n → List Bytes × (Bool → Bytes × List Step)
variable (x : K.Secrets) (tails : Fin K.k → List Bytes → Tail) (z : Fin K.k → Digest) (τ : Fin K.n → Bool → Tosses) (more : K.Told → RA (Option ((Fin K.n → Bool → Bytes) × Entries)))
/-- From the copies' own draws and the roots of the seals on. A program makes the bytes of all proofs, and answers to lay. -/
def after (r : ∀ e, (K.life e).T.Randomness × Salts) (sealed : Fin K.k → Bytes) : RA (Option (ServiceView K.face)) :=
  (each fun e => let A := K.life e; DeterministicOracleAlgorithm.asExperimentStep do
    let s ← drawString A.pieces
    let one c := A.thin c (x e) (tails (K.of e c) s) (r e) s (z (K.of e c)) (τ e c) (sealed (K.of e c))
    let a ← one false
    let b ← one true
    pure (s, fun c => bif c then b else a)).bind fun y =>
  if all : ∀ e c, ((y e).2 c).isSome then (more fun e => ((y e).1, fun c => (((y e).2 c).get (all e c)).1)).bind fun w => w.elim (.done none) fun w =>
    let made e c := (((y e).2 c).get (all e c)).2 (w.1 e c); (rest φ run (fun e => (r e, (y e).1, made e false, made e true)) w.2).bind fun v => .done (some v)
  else .done none
def middle : RA (Option (ServiceView K.face)) := (each fun e => (K.life e).honest.sample).bind fun r =>
  (each fun _ => (drawBytes 32).bind fun a => (drawBytes 32).bind fun b => ((nothing a).bind fun y => hash (sealInput b y)).asExperimentStep).bind (after φ run x tails z τ more r)
/-- The chance that a first attempt is dropped at these coins. -/
def lost (e : Fin K.n) : ℝ≥0∞ := let A := K.life e; mean A.pieces fun s => eventProbability (lawOf A.bare.sample) {o | ¬ ∀ c, (A.result c (x e) (tails (K.of e c) s) s (z (K.of e c)) (τ e c) o).2}
end FlashProve.Compiler.Kits
