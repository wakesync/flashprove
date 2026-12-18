-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Face.CompilerLink
import Face.WorkEnd
import Proofs.Standard.Basic
import Proofs.Standard.Compiler

/-! The page's oracle algorithms and files are copies of the implementation's. `toSrc` and `ofSrc` go
between them. Probabilities depend only on `run hash`, so honest algorithms need only agree
at each hash function. Adversaries are carried over whole, with their query bounds and logs. -/

noncomputable section
open scoped ENNReal
namespace Statements
open VerifiableInference (RandomizedOracleAlgorithm DeterministicOracleAlgorithm)
variable {α β : Type}

namespace RandomizedAlgorithm

@[simp] theorem bind_eq (a : RandomizedAlgorithm α) (f : α → RandomizedAlgorithm β) : a.bind f = a >>= f := rfl
@[simp] theorem done_eq (x : α) : done x = pure x := rfl
theorem query_bind (i n) (f : α → RandomizedAlgorithm β) : query i n >>= f = query i fun x => n x >>= f := rfl
theorem sample_bind (b n) (f : α → RandomizedAlgorithm β) : sample b n >>= f = sample b fun x => n x >>= f := rfl

instance lawful : LawfulMonad RandomizedAlgorithm := LawfulMonad.mk' _
  (id_map := fun a => by
    induction a with
    | done => rfl
    | query i n ih => exact congrArg (query i) (funext ih)
    | sample b n ih => exact congrArg (sample b) (funext ih))
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun a f g => by
    induction a with
    | done => rfl
    | query i n ih => exact congrArg (query i) (funext ih)
    | sample b n ih => exact congrArg (sample b) (funext ih))

def toSrc : RandomizedAlgorithm α → RandomizedOracleAlgorithm α
  | .done x => .done x
  | .query i n => .query i fun x => (n x).toSrc
  | .sample b n => .sample b fun x => (n x).toSrc

def ofSrc : RandomizedOracleAlgorithm α → RandomizedAlgorithm α
  | .done x => .done x
  | .query i n => .query i fun x => ofSrc (n x)
  | .sample b n => .sample b fun x => ofSrc (n x)

@[simp] theorem toSrc_ofSrc (a : RandomizedOracleAlgorithm α) : (ofSrc a).toSrc = a := by
  induction a <;> simp only [ofSrc, toSrc, *]
@[simp] theorem ofSrc_toSrc (a : RandomizedAlgorithm α) : ofSrc a.toSrc = a := by
  induction a <;> simp only [ofSrc, toSrc, *]
@[simp] theorem toSrc_pure (x : α) : (pure x : RandomizedAlgorithm α).toSrc = pure x := rfl
@[simp] theorem toSrc_bind (a : RandomizedAlgorithm α) (f : α → RandomizedAlgorithm β) :
    (a >>= f).toSrc = a.toSrc >>= fun x => (f x).toSrc := by
  induction a with
  | done => rfl
  | query i n ih => exact congrArg (RandomizedOracleAlgorithm.query i) (funext ih)
  | sample b n ih => exact congrArg (RandomizedOracleAlgorithm.sample b) (funext ih)
@[simp] theorem run_toSrc (h : Hash) (a : RandomizedAlgorithm α) : a.toSrc.run h = a.run h := by
  induction a <;> simp only [toSrc, run, RandomizedOracleAlgorithm.run, *]
@[simp] theorem run_ofSrc (h : Hash) (a : RandomizedOracleAlgorithm α) : (ofSrc a).run h = a.run h := by
  rw [← run_toSrc, toSrc_ofSrc]
@[simp] theorem queryBound_toSrc (a : RandomizedAlgorithm α) (n) : a.toSrc.QueryBound n ↔ a.QueryBound n := by
  induction a generalizing n <;> cases n <;> simp only [toSrc, QueryBound, RandomizedOracleAlgorithm.QueryBound, *]
@[simp] theorem toSrc_withTrace (a : RandomizedAlgorithm α) : a.withTrace.toSrc = a.toSrc.withQueryLog := by
  induction a with
  | done => rfl
  | query i n ih =>
    refine congrArg (RandomizedOracleAlgorithm.query i) (funext fun x => ?_)
    exact (toSrc_bind _ _).trans (by rw [ih]; rfl)
  | sample b n ih => exact congrArg (RandomizedOracleAlgorithm.sample b) (funext ih)
@[simp] theorem run_withTrace_toSrc (h : Hash) (a : RandomizedAlgorithm α) :
    a.toSrc.withQueryLog.run h = a.withTrace.run h := by rw [← toSrc_withTrace, run_toSrc]
@[simp] theorem run_pure (h : Hash) (x : α) : (pure x : RandomizedAlgorithm α).run h = PMF.pure x := rfl
@[simp] theorem run_bind (h : Hash) (a : RandomizedAlgorithm α) (f : α → RandomizedAlgorithm β) :
    (a >>= f).run h = (a.run h).bind fun x => (f x).run h := by
  induction a with
  | done x => exact (PMF.pure_bind x fun x => (f x).run h).symm
  | query i n ih => exact ih _
  | sample b n ih => simp only [sample_bind, run, ih, PMF.bind_bind]
@[simp] theorem run_map (h : Hash) (a : RandomizedAlgorithm α) (f : α → β) : (f <$> a).run h = (a.run h).map f :=
  run_bind h a _

end RandomizedAlgorithm

namespace Src
@[simp] theorem run_pure (h : Hash) (x : α) : (pure x : RandomizedOracleAlgorithm α).run h = PMF.pure x := rfl
@[simp] theorem run_bind (h : Hash) (a : RandomizedOracleAlgorithm α) (f : α → RandomizedOracleAlgorithm β) :
    (a >>= f).run h = (a.run h).bind fun x => (f x).run h := by
  have := RandomizedAlgorithm.run_toSrc h (.ofSrc a >>= fun x => .ofSrc (f x))
  simpa only [RandomizedAlgorithm.toSrc_bind, RandomizedAlgorithm.toSrc_ofSrc, RandomizedAlgorithm.run_bind,
    RandomizedAlgorithm.run_ofSrc] using this
@[simp] theorem run_step (h : Hash) (a : DeterministicOracleAlgorithm α) : a.asExperimentStep.run h = PMF.pure (a.evaluate h) := by
  induction a with
  | done => rfl
  | query i n ih => exact ih _
@[simp] theorem evaluate_pure (h : Hash) (x : α) : (pure x : DeterministicOracleAlgorithm α).evaluate h = x := rfl
@[simp] theorem evaluate_bind (h : Hash) (a : DeterministicOracleAlgorithm α) (f : α → DeterministicOracleAlgorithm β) :
    (a >>= f).evaluate h = (f (a.evaluate h)).evaluate h := by
  induction a with
  | done => rfl
  | query i n ih => exact ih _
end Src

theorem prob_toSrc (a : RandomizedAlgorithm α) (s : Set α) : VerifiableInference.Prob a.toSrc s = Prob a s := by
  simp only [VerifiableInference.Prob, RandomizedAlgorithm.run_toSrc]; rfl
theorem prob_le_src {a : RandomizedAlgorithm α} {b : RandomizedOracleAlgorithm β} {s t}
    (le : ∀ h, (a.run h).toOuterMeasure s ≤ (b.run h).toOuterMeasure t) : Prob a s ≤ VerifiableInference.Prob b t :=
  MeasureTheory.lintegral_mono le
theorem prob_eq_src {a : RandomizedAlgorithm α} {b : RandomizedOracleAlgorithm β} (f : β → α)
    (eq : ∀ h, a.run h = (b.run h).map f) (s) : Prob a s = VerifiableInference.Prob b (f ⁻¹' s) := by
  simp only [Prob, eq, PMF.toOuterMeasure_map_apply]; rfl

namespace DeterministicAlgorithm

@[simp] theorem bind_eq (a : DeterministicAlgorithm α) (f : α → DeterministicAlgorithm β) : a.bind f = a >>= f := rfl
@[simp] theorem done_eq (x : α) : done x = pure x := rfl
theorem query_bind (i n) (f : α → DeterministicAlgorithm β) : query i n >>= f = query i fun x => n x >>= f := rfl

instance lawful : LawfulMonad DeterministicAlgorithm := LawfulMonad.mk' _
  (id_map := fun a => by
    induction a with
    | done => rfl
    | query i n ih => exact congrArg (query i) (funext ih))
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun a f g => by
    induction a with
    | done => rfl
    | query i n ih => exact congrArg (query i) (funext ih))

def toSrc : DeterministicAlgorithm α → DeterministicOracleAlgorithm α
  | .done x => .done x
  | .query i n => .query i fun x => (n x).toSrc

@[simp] theorem toSrc_pure (x : α) : (pure x : DeterministicAlgorithm α).toSrc = pure x := rfl
@[simp] theorem toSrc_bind (a : DeterministicAlgorithm α) (f : α → DeterministicAlgorithm β) :
    (a >>= f).toSrc = a.toSrc >>= fun x => (f x).toSrc := by
  induction a with
  | done => rfl
  | query i n ih => exact congrArg (DeterministicOracleAlgorithm.query i) (funext ih)
@[simp] theorem evaluate_toSrc (h : Hash) (a : DeterministicAlgorithm α) : a.toSrc.evaluate h = a.evaluate h := by
  induction a with
  | done => rfl
  | query i n ih => exact ih _
@[simp] theorem toSrc_toRandomized (a : DeterministicAlgorithm α) : a.toRandomized.toSrc = a.toSrc.asExperimentStep := by
  induction a with
  | done => rfl
  | query i n ih => exact congrArg (RandomizedOracleAlgorithm.query i) (funext ih)
@[simp] theorem evaluate_pure (h : Hash) (x : α) : (pure x : DeterministicAlgorithm α).evaluate h = x := rfl
@[simp] theorem evaluate_bind (h : Hash) (a : DeterministicAlgorithm α) (f : α → DeterministicAlgorithm β) :
    (a >>= f).evaluate h = (f (a.evaluate h)).evaluate h := by
  induction a with
  | done => rfl
  | query i n ih => exact ih _
@[simp] theorem evaluate_map (h : Hash) (a : DeterministicAlgorithm α) (f : α → β) : (f <$> a).evaluate h = f (a.evaluate h) :=
  evaluate_bind h a _
@[simp] theorem evaluate_mapM (h : Hash) (f : α → DeterministicAlgorithm β) (l : List α) :
    (l.mapM f).evaluate h = l.map fun x => (f x).evaluate h := by
  induction l <;> simp [*]
@[simp] theorem run_toRandomized (h : Hash) (a : DeterministicAlgorithm α) : a.toRandomized.run h = PMF.pure (a.evaluate h) := by
  induction a with
  | done => rfl
  | query i n ih => exact ih _
theorem evaluate_underRule (h : Hash) (rule) (a : DeterministicAlgorithm α) :
    (a.underOverride rule).evaluate h = a.evaluate fun i => (rule i).evaluate h := by
  induction a with
  | done => rfl
  | query i n ih => exact (evaluate_bind h _ _).trans (ih _)

end DeterministicAlgorithm

theorem Src.evaluate_underRule (h : Hash) (rule) (a : DeterministicOracleAlgorithm α) :
    (a.underRule rule).evaluate h = a.evaluate fun i => (rule i).evaluate h := by
  induction a with
  | done => rfl
  | query i n ih => exact (Src.evaluate_bind h _ _).trans (ih _)

theorem evaluate_hash (h : Hash) (x : Bytes) : (hash x).evaluate h = (FlashProve.Compiler.hash x).evaluate h := rfl

theorem number_src : number = FlashProve.Compiler.number := funext fun _ => by
  simp only [number, Standard.ofDigits_eq, List.foldr_map]; rfl

theorem search_isNone (h : Hash) (bits state tries first) : ((searchFrom bits state tries first).evaluate h).isNone =
    (FlashProve.Compiler.nonePasses bits state tries first).evaluate h := by
  induction tries generalizing first with
  | zero => rfl
  | succ n ih =>
    simp only [search_succ, number_src, FlashProve.Compiler.nonePasses, DeterministicAlgorithm.evaluate_bind, Src.evaluate_bind]
    split
    · next c => erw [if_pos c]; rfl
    · next c => erw [if_neg c]; exact ih _

/-- The hash function that an algorithm sees under the work rule. -/
def ruledHash (h : Hash) : Hash := fun i => (FlashProve.Compiler.endRule i).evaluate h

theorem evaluate_workRule (h : Hash) (i) : (workFallback i).evaluate h = ruledHash h i := by
  have : ∀ o : Option ℕ, (match o with
      | none => DeterministicAlgorithm.query i .done
      | some bits => do
        if (← search bits (FlashProve.Compiler.stateOf i) (FlashProve.Compiler.lastNumber bits)).isNone then
          pure fun _ => false
        else .query i .done).evaluate h = (match o with
      | none => DeterministicOracleAlgorithm.query i .done
      | some bits => do
        if ← FlashProve.Compiler.nonePasses bits (FlashProve.Compiler.stateOf i) (FlashProve.Compiler.lastNumber bits) 0 then
          pure fun _ => false
        else .query i .done).evaluate h := by
    rintro (_ | bits)
    · rfl
    · simp only [DeterministicAlgorithm.evaluate_bind, Src.evaluate_bind, search_from, search_isNone]
      split <;> rfl
  exact this _

@[simp] theorem evaluate_workRuled (h : Hash) (a : DeterministicAlgorithm α) :
    (a.underOverride workFallback).evaluate h = a.evaluate (ruledHash h) := by
  simp only [DeterministicAlgorithm.evaluate_underRule, evaluate_workRule]
theorem Src.evaluate_endRuled (h : Hash) (a : DeterministicOracleAlgorithm α) :
    (a.underRule FlashProve.Compiler.endRule).evaluate h = a.evaluate (ruledHash h) := Src.evaluate_underRule h _ a

/-- The page's files of a proof are the implementation's files with its link files. -/
def ProofStrings.src (f : ProofStrings) : FlashProve.Compiler.ProofFiles × FlashProve.Compiler.LinkFiles :=
  (⟨f.weights.commitString, f.weights.copy, f.batch, f.slotString, f.safeguardCommitment, f.safeguard.commitString, f.safeguard.copy⟩, f.weights.link, f.safeguard.link)

/-- The implementation's files with two commit keys. -/
def ProofStrings.ofSrc (a b : IndexKey) (f : FlashProve.Compiler.ProofFiles × FlashProve.Compiler.LinkFiles) : ProofStrings :=
  ⟨⟨f.1.weights, f.1.names, f.2.1, a⟩, ⟨f.1.safeguardWeights, f.1.safeguardNames, f.2.2, b⟩, f.1.safeguardCommitment, f.1.batch, f.1.client⟩

@[simp] theorem ProofStrings.src_ofSrc (a b f) : (ProofStrings.ofSrc a b f).src = f := rfl
theorem ProofStrings.ofSrc_src (f : ProofStrings) : ProofStrings.ofSrc f.weights.key f.safeguard.key f.src = f := rfl

/-- Both commit keys are empty. -/
def ProofStrings.Bare (f : ProofStrings) : Prop := f.weights.key = {} ∧ f.safeguard.key = {}

end Statements
