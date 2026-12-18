-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. VCV-io (Copyright (c) 2024, 2025 Devon Tuma; Apache-2.0) for a part. KL/ArchRuns.lean: several runs of the indexer over one commitment. Definitions only, beside KL/ArchNotion.
A cheating provider begins runs of the indexer when it likes, tells names of commitments on its way, and ends with one answer. A commitment is checked once, under any run that has the same commit key.
Limits. Those of KL/ArchNotion. The inputs that may be run are a family that is fixed before the oracle; which of them run, and when, is the provider's pick. A game has one check, at its end; earlier checks are the provider's own queries.
For a name never told, the games say only that some value serves. The provider makes all commitments itself. For an honest provider see KL/ArchRunsHonest.
Nothing asks that any two parts share, and the rule asks commit keys without coins. Runs that share the model share one value; each reads it by its own relation. -/
import KL.ArchNotion
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Architecture
variable {lam : ℕ}

/-! ## A provider that begins runs -/

/-- An oracle algorithm with two more moves: it tells a name, or has the indexer run on input i and gets the keys, if there are any. -/
inductive Staging (lam : ℕ) {I : Type} (Keys : I → Type) (D α : Type) : Type
  | pure (a : α) : Staging lam Keys D α
  | query (q : RandomOracleDomain) (k : Digest lam → Staging lam Keys D α) : Staging lam Keys D α
  | sample (n : ℕ) (k : Fin (n + 1) → Staging lam Keys D α) : Staging lam Keys D α
  | name (d : D) (k : Staging lam Keys D α) : Staging lam Keys D α
  | begin (i : I) (k : Option (Keys i) → Staging lam Keys D α) : Staging lam Keys D α

/-- What a run leaves: each name with the trace up to its naming, and the runs with their keys. Traces hold the indexer's queries too. -/
structure Record (lam : ℕ) {I : Type} (Keys : I → Type) (D : Type) where
  named : List (D × Trace lam)
  begun : List (Σ i, Keys i)

variable {I D α : Type} {Keys : I → Type}
/-- At most so many queries, namings and runs, on every path. -/
def Staging.Bound : Staging lam Keys D α → (queries namings runs : ℕ) → Prop
  | .pure _, _, _, _ => True
  | .query _ k, t, n, r => 0 < t ∧ ∀ x, (k x).Bound (t - 1) n r
  | .sample _ k, t, n, r => ∀ x, (k x).Bound t n r
  | .name _ k, t, n, r => 0 < n ∧ k.Bound t (n - 1) r
  | .begin _ k, t, n, r => 0 < r ∧ ∀ x, (k x).Bound t n (r - 1)
/-- Its run after a trace: output, record and last trace. -/
def Staging.run (index : ∀ i, OracleAlgorithm lam (Option (Keys i))) : Staging lam Keys D α → Trace lam → OracleAlgorithm lam (α × Record lam Keys D × Trace lam)
  | .pure a, trace => .pure (a, ⟨[], []⟩, trace)
  | .query q k, trace => .query q fun x => (k x).run index (trace ++ [(q, x)])
  | .sample n k, trace => .sample n fun x => (k x).run index trace
  | .name d k, trace => (k.run index trace).bind fun out => .pure (out.1, { out.2.1 with named := (d, trace) :: out.2.1.named }, out.2.2)
  | .begin i k, trace => (index i).withTrace.bind fun made => ((k made.1).run index (trace ++ made.2)).bind fun out =>
      .pure (out.1, { out.2.1 with begun := made.1.toList.map (⟨i, ·⟩) ++ out.2.1.begun }, out.2.2)
/-- Helper. A cheating provider has t queries, n namings and r runs. With chance at most ε t n r the judge says yes to an answer that is wrong for record and last trace. -/
def CheatsAcrossAtMost (index : ∀ i, OracleAlgorithm lam (Option (Keys i))) {Answer : Type} (judge : Answer → OracleAlgorithm lam Bool)
    (Wrong : Record lam Keys D → Trace lam → Answer → Prop) (ε : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (t n r : ℕ) (provider : Staging lam Keys D Answer), provider.Bound t n r →
    Pr (do let (answer, record, trace) ← provider.run index []
           let yes ← judge answer
           pure (yes, record, trace, answer))
      (fun _ => {out | out.1 = true ∧ Wrong out.2.1 out.2.2.1 out.2.2.2}) ≤ ε t n r

/-! ## The games -/

/-- An argument with relation and extractor for each input that may be run. -/
structure Runs (lam : ℕ) (I D : Type) where
  blocks : I → ℕ
  (Key Request Shown : I → Type)
  Data : ∀ i, Part (blocks i) → Type
  relation : ∀ i, Relation (Key i) (Data i) (Request i) (Shown i)
  argument : ∀ i, Argument lam (Key i) (Data i) (Request i)
  extractor : ∀ i, Extractor (argument i)
  /-- The part of a commitment that is told ahead, such as its digest. -/
  name : ∀ i, (argument i).Commitment → D
  /-- These parts have the same block and the same parameters of the commitment. -/
  Shares : (Σ i, Part (blocks i)) → (Σ i, Part (blocks i)) → Prop
namespace Runs
variable (X : Runs lam I D)
abbrev Begun : Type := Σ i, (X.argument i).Keys
abbrev Record : Type := Architecture.Record lam (fun i => (X.argument i).Keys) D
abbrev CheatsAtMost {Answer : Type} := CheatsAcrossAtMost (D := D) (Answer := Answer) fun i => (X.argument i).index
/-- **The rule** on this family: parts that share have the same side and the same names. -/
def OneKey : Prop := Equivalence X.Shares ∧ ∀ a b, X.Shares a b → ((X.argument a.1).side (X.extractor a.1) a.2).Same ((X.argument b.1).side (X.extractor b.1) b.2) ∧ X.name a.1 ≍ X.name b.1
/-- A commitment to a part of a run. -/
structure Committed where
  run : X.Begun
  part : Part (X.blocks run.1)
  commitment : (X.argument run.1).Commitment
/-- With a commit proof, and the verifier key under which step 5 runs. -/
structure Checked extends X.Committed where
  key : X.Key run.1
  proof : (X.argument run.1).CommitProof
variable {X}
def Committed.at (c : X.Committed) : Σ i, Part (X.blocks i) := ⟨c.run.1, c.part⟩
def Committed.name (c : X.Committed) : D := X.name _ c.commitment
def Checked.check (c : X.Checked) : OracleAlgorithm lam Bool := let A := X.argument c.run.1
  A.verifyCommit c.part (A.named (c.run.2.2 c.key).2 c.part) c.commitment c.proof
/-- **The name fixes this value**: at each naming it is extracted from every commitment of that name, under every run that was begun and shares the part. -/
def Fixes (record : X.Record) (c : X.Committed) (value : X.Data c.run.1 c.part) : Prop :=
  ∀ other : X.Committed, other.run ∈ record.begun → X.Shares c.at other.at → other.name = c.name → ∀ trace, (c.name, trace) ∈ record.named →
    ∃ found ∈ X.extractor _ other.part (other.run.2.1 other.part) other.commitment trace, found ≍ value
variable (X)
/-- **Binding over runs.** If a commit proof passes under some run's key, the name fixes one well-formed value for all begun runs that share the part; and any opening under any run's key is to that value. -/
structure Binding (ε : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop where
  member : X.CheatsAtMost Checked.check (fun record _ c => c.run ∈ record.begun ∧ ¬∃ value, Fixes record c.toCommitted value) ε
  one : X.CheatsAtMost (fun x : Σ c : X.Committed, X.Data _ c.part × (X.argument _).Coins c.part => (X.argument _).opens _ (x.1.run.2.1 _) x.1.commitment x.2.1 x.2.2)
    (fun record _ x => x.1.run ∈ record.begun ∧ ¬Fixes record x.1 x.2.1) ε
/-- A request with its proof under a verifier key of one run. Each commitment was checked under a run of its own. -/
structure Proved where
  run : X.Begun
  key : X.Key run.1
  commitments : Part (X.blocks run.1) → (X.argument run.1).Commitment
  checked : Part (X.blocks run.1) → X.Checked
  request : X.Request run.1
  proof : (X.argument run.1).Proof
variable {X}
def Proved.committed (x : X.Proved) (part : Part (X.blocks x.run.1)) : X.Committed := ⟨x.run, part, x.commitments part⟩
/-- Steps 5 and 7. -/
def Proved.check (x : X.Proved) : OracleAlgorithm lam Bool :=
  (allParts fun part => (x.checked part).check).bind fun a => ((X.argument _).verify (x.run.2.2 x.key).2 x.commitments x.request x.proof).bind fun b => .pure (a && b)
/-- All runs were begun, and what was checked is this commitment, to a part that shares. -/
def Proved.Fits (record : X.Record) (x : X.Proved) : Prop := x.run ∈ record.begun ∧ ∀ part, let c := x.checked part
  c.run ∈ record.begun ∧ X.Shares (x.committed part).at c.at ∧ c.commitment ≍ x.commitments part
variable (X)
/-- **Soundness over runs.** After a yes the request holds for the values that the names fix for model and constraints, in all begun runs that share them. -/
def Soundness (ε : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop :=
  X.CheatsAtMost Proved.check (fun record _ x => x.Fits record ∧ ¬∃ data, (∀ part, Fixes record (x.committed part) (data part)) ∧ (X.relation _).holds x.key data x.request) ε
structure IsSound (β ε : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop where
  rule : X.OneKey
  names : ∀ i, (X.argument i).NamesCommitKeys
  binding : X.Binding β
  soundness : X.Soundness ε
end Runs
end CommitAndProve.Architecture
