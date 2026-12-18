-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. KL/KeyedGStagedNotion.lean: binding and soundness where each commitment is read at the time its name is told. Definitions only, beside KL/KeyedNotion, over any argument.
Limits. Those of KL/KeyedNotion hold, but for these: names are told one at a time, any number of each side, in any order; the rest of a commitment comes last; extractions at two times are compared.
All commitments are under the commit keys of one run of the indexer, and the extractor reads that run's trace first. The cheater makes all commitments itself; those of others aren't in its trace.
A game has one check, at its end; the cheater may run checks earlier as its own queries. For a name never told, the games say only that some secret serves. No opening is extracted.
Nothing here speaks of an honest provider: neither completeness nor hiding after a change of safeguards is stated. -/
import KL.KeyedNotion
noncomputable section
set_option autoImplicit false
open scoped ENNReal

namespace CommitAndProve.Preprocessing
variable {lam : ℕ} {Key Model Safeguards Request Shown : Type}
variable (R : Relation Key Model Safeguards Request Shown) (A : Argument lam Key Model Safeguards Request)

/-! ## One commitment alone -/

/-- Helper. A cheating provider names one commitment with tC queries, and then gives an answer with tP queries. With chance at most ε tC tP the judge says yes to an answer that is wrong for the extracted value. -/
def CheatsAloneAtMost {Secret Answer : Type} (extract : A.Keys → A.Commitment → Trace lam → Option Secret) (judge : A.Keys → A.Commitment → Answer → OracleAlgorithm lam Bool)
    (Wrong : Option Secret → Answer → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (tC tP : ℕ) (St : Type) (committer : A.Keys → OracleAlgorithm lam (A.Commitment × St)) (prover : St → OracleAlgorithm lam Answer),
    (∀ keys, (committer keys).QueryBound tC) → (∀ st, (prover st).QueryBound tP) →
      Pr (A.withKeysAndTrace fun keys first => do
          let ((cm, st), trace) ← (committer keys).withTrace
          let answer ← prover st
          let yes ← judge keys cm answer
          pure (yes, extract keys cm (first ++ trace), answer))
        (fun _ => {out | ∃ o ∈ out, o.1 = true ∧ Wrong o.2.1 o.2.2}) ≤ ε tC tP

/-- A remark: binding already speaks of each commitment alone (bindingAlone_iff). If its commit proof passes, a well-formed secret is extracted, and any opening to a well-formed secret is to the extracted one. Checks and extractor read the commit key of their side. -/
structure BindingAlone (E : Extractor A) (ε : ℕ → ℕ → ℝ≥0∞) : Prop where
  modelIsMember : CheatsAloneAtMost A (fun keys => E.model keys.1.1) (fun keys cm (π : A.CommitProof) => A.verifyModel keys.1.1 cm π) (fun model _ => model = none) ε
  safeguardsAreMember : CheatsAloneAtMost A (fun keys => E.safeguards keys.1.2) (fun keys cm (π : A.CommitProof) => A.verifySafeguards keys.1.2 cm π) (fun safeguards _ => safeguards = none) ε
  oneModel : CheatsAloneAtMost A (fun keys => E.model keys.1.1) (fun keys cm (x : Model × A.ModelCoins) => A.opensModel keys.1.1 cm x.1 x.2) (fun model x => model ≠ some x.1) ε
  oneSafeguards : CheatsAloneAtMost A (fun keys => E.safeguards keys.1.2) (fun keys cm (x : Safeguards × A.SafeguardsCoins) => A.opensSafeguards keys.1.2 cm x.1 x.2) (fun safeguards x => safeguards ≠ some x.1) ε

/-! ## CommitmentNames told in the course of a run -/

/-- An oracle algorithm with one more move: it tells a name, and goes on. -/
inductive Naming (lam : ℕ) (C α : Type) : Type
  | pure (a : α) : Naming lam C α
  | query (q : RandomOracleDomain) (k : Digest lam → Naming lam C α) : Naming lam C α
  | sample (n : ℕ) (k : Fin (n + 1) → Naming lam C α) : Naming lam C α
  | name (c : C) (k : Naming lam C α) : Naming lam C α

/-- At most so many queries and so many namings, on every path. -/
def Naming.Bound {C α : Type} : Naming lam C α → (queries namings : ℕ) → Prop
  | .pure _, _, _ => True
  | .query _ _, 0, _ => False
  | .query _ k, t + 1, n => ∀ r, (k r).Bound t n
  | .sample _ k, t, n => ∀ r, (k r).Bound t n
  | .name _ _, _, 0 => False
  | .name _ k, t, n + 1 => k.Bound t n

/-- Its run after a trace: the output, and each name with the trace up to its naming. -/
def Naming.run {C α : Type} : Naming lam C α → Trace lam → OracleAlgorithm lam (α × List (C × Trace lam))
  | .pure a, _ => .pure (a, [])
  | .query q k, trace => .query q fun r => (k r).run (trace ++ [(q, r)])
  | .sample n k, trace => .sample n fun r => (k r).run trace
  | .name c k, trace => (k.run trace).bind fun out => .pure (out.1, (c, trace) :: out.2)

/-- The part of a commitment that is told ahead, such as its digest. -/
structure CommitmentNames (D : Type) where
  (model safeguards : A.Commitment → D)

variable {D : Type}

/-- Helper. A cheating provider with t queries tells up to n names on its way and ends with an answer. With chance at most ε t n the judge says yes to an answer that is wrong for the namings. Their traces begin with the indexer's. -/
def CheatsInStagesAtMost {Answer : Type} (judge : A.Keys → Answer → OracleAlgorithm lam Bool) (Wrong : A.Keys → List (D × Trace lam) → Answer → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (t n : ℕ) (provider : A.Keys → Naming lam D Answer), (∀ keys, (provider keys).Bound t n) →
    Pr (A.withKeysAndTrace fun keys first => do
        let (answer, named) ← (provider keys).run first
        let yes ← judge keys answer
        pure (yes, keys, named, answer))
      (fun _ => {out | ∃ o ∈ out, o.1 = true ∧ Wrong o.2.1 o.2.2.1 o.2.2.2}) ≤ ε t n

variable {A} (E : Extractor A) (N : CommitmentNames A D)

/-- At each naming of this name, this model is extracted from every commitment of that name. For a name never told it says nothing. -/
def FixesModel (keys : A.Keys) (named : List (D × Trace lam)) (name : D) (model : Model) : Prop :=
  ∀ cm trace, N.model cm = name → (name, trace) ∈ named → E.model keys.1.1 cm trace = some model
def FixesSafeguards (keys : A.Keys) (named : List (D × Trace lam)) (name : D) (safeguards : Safeguards) : Prop :=
  ∀ cm trace, N.safeguards cm = name → (name, trace) ∈ named → E.safeguards keys.1.2 cm trace = some safeguards

/-- **Two extractions at two times agree**, for each name that is told twice and all commitments of that name, on both sides, with or without a commit proof. -/
def Steady (δ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  CheatsInStagesAtMost A (fun _ (_ : Unit) => pure true) (fun keys named _ => ∃ name trace trace' cm cm', (name, trace) ∈ named ∧ (name, trace') ∈ named ∧
    (N.model cm = name ∧ N.model cm' = name ∧ E.model keys.1.1 cm trace ≠ E.model keys.1.1 cm' trace' ∨
      N.safeguards cm = name ∧ N.safeguards cm' = name ∧ E.safeguards keys.1.2 cm trace ≠ E.safeguards keys.1.2 cm' trace')) δ

/-- **Binding in stages.** If the commit proof of a commitment passes whose name was told, the name fixes one well-formed secret, the same at all its namings; and any opening to a well-formed secret is to that one.
For a name never told, only that some secret exists. -/
structure StagedBinding (ε : ℕ → ℕ → ℝ≥0∞) : Prop where
  modelIsFixed : CheatsInStagesAtMost A (fun keys (x : A.Commitment × A.CommitProof) => A.verifyModel keys.1.1 x.1 x.2) (fun keys named x => ¬∃ model, FixesModel E N keys named (N.model x.1) model) ε
  safeguardsAreFixed : CheatsInStagesAtMost A (fun keys (x : A.Commitment × A.CommitProof) => A.verifySafeguards keys.1.2 x.1 x.2) (fun keys named x => ¬∃ safeguards, FixesSafeguards E N keys named (N.safeguards x.1) safeguards) ε
  oneModel : CheatsInStagesAtMost A (fun keys (x : A.Commitment × Model × A.ModelCoins) => A.opensModel keys.1.1 x.1 x.2.1 x.2.2) (fun keys named x => ¬FixesModel E N keys named (N.model x.1) x.2.1) ε
  oneSafeguards : CheatsInStagesAtMost A (fun keys (x : A.Commitment × Safeguards × A.SafeguardsCoins) => A.opensSafeguards keys.1.2 x.1 x.2.1 x.2.2) (fun keys named x => ¬FixesSafeguards E N keys named (N.safeguards x.1) x.2.1) ε

/-- Helper. The prover brings both commitments last. If this judge says yes, the asked request is right for the model that is extracted when its name is told and for the safeguards that are extracted when theirs is, in either order. -/
def SoundInStages {Sent : Type} (judge : A.Keys → A.Commitment → A.Commitment → Sent → OracleAlgorithm lam Bool) (asked : Sent → Key × Request) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  CheatsInStagesAtMost A (fun keys (x : (A.Commitment × A.Commitment) × Sent) => judge keys x.1.1 x.1.2 x.2)
    (fun keys named x => ¬∃ model safeguards, FixesModel E N keys named (N.model x.1.1) model ∧ FixesSafeguards E N keys named (N.safeguards x.1.2) safeguards ∧ R.holds (asked x.2).1 model safeguards (asked x.2).2) ε

/-- **Soundness in stages**, for steps 5 and 7. For a name never told, some secret serves. One proof a game; two proofs under one told name of the model cost twice the error (acrossChange), and more aren't stated. -/
def StagedSoundness (ε : ℕ → ℕ → ℝ≥0∞) : Prop := SoundInStages R E N A.acceptsAll (fun x => (x.1, x.2.2.1)) ε

/-- All three, with errors in queries and namings. Empty where the indexer refuses. -/
structure IsStaged (δ ε : ℕ → ℕ → ℝ≥0∞) : Prop where
  steady : Steady E N δ
  binding : StagedBinding E N ε
  soundness : StagedSoundness R E N ε

/-- **Without links and with them.** -/
def IsStagedWithLinks (L : Linking A) (δ ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  IsStaged R E N δ ε ∧ IsStaged R.withLinks (L.extractor E) ⟨N.model, N.safeguards⟩ δ ε

end CommitAndProve.Preprocessing
