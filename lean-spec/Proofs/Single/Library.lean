-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Base.Algorithms
import Proofs.Goals.CommitAndProve

/-! The page's commit-and-prove arguments are the implementation's. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Single
open Statements
open CommitAndProve (OracleAlgorithm AdvVerifier realLoop idealLoop)

section Algorithms
variable {α β : Type}

theorem run_libBind (h : Hash) (a : OracleAlgorithm 256 α) (f : α → OracleAlgorithm 256 β) :
    (a.bind f).run h = (a.run h).bind fun x => (f x).run h := by
  induction a <;> simp only [OracleAlgorithm.bind, OracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind, *]

theorem run_libBind' (h : Hash) (a : OracleAlgorithm 256 α) (f : α → OracleAlgorithm 256 β) :
    (a >>= f).run h = (a.run h).bind fun x => (f x).run h := run_libBind h a f

theorem run_copy (h : Hash) (a : RandomizedAlgorithm α) : a.asOracleAlgorithm.run h = a.run h := by
  induction a <;> simp only [RandomizedAlgorithm.asOracleAlgorithm, OracleAlgorithm.run, RandomizedAlgorithm.run, *]

theorem run_trace (h : Hash) (a : RandomizedAlgorithm α) : a.asOracleAlgorithm.withTrace.run h = a.withTrace.run h := by
  induction a with
  | done => rfl
  | query i n ih =>
    exact (run_libBind h _ _).trans ((congrArg (PMF.bind · _) (ih _)).trans (RandomizedAlgorithm.run_bind h (n (h i)).withTrace fun r => .done (r.1, (i, h i) :: r.2)).symm)
  | sample b n ih => exact congrArg (PMF.bind _) (funext ih)

theorem bound_copy (a : RandomizedAlgorithm α) (n) : a.asOracleAlgorithm.QueryBound n ↔ a.QueryBound n := by
  induction a generalizing n <;> cases n <;>
    simp only [RandomizedAlgorithm.asOracleAlgorithm, RandomizedAlgorithm.QueryBound, OracleAlgorithm.QueryBound, *]

theorem copy_onto : Function.Surjective (RandomizedAlgorithm.asOracleAlgorithm (α := α)) := fun a => by
  induction a with
  | pure x => exact ⟨.done x, rfl⟩
  | query q k ih => choose f e using ih; exact ⟨.query q f, congrArg (OracleAlgorithm.query q) (funext e)⟩
  | sample q k ih => choose f e using ih; exact ⟨.sample q f, congrArg (OracleAlgorithm.sample q) (funext e)⟩

theorem pr_eq {a : RandomizedAlgorithm α} {b : OracleAlgorithm 256 β} (f : α → β) (e : ∀ h, b.run h = (a.run h).map f) (T) :
    CommitAndProve.Pr b (fun _ => T) = Prob a (f ⁻¹' T) := by
  simp only [CommitAndProve.Pr, CommitAndProve.PrCoins, CommitAndProve.prob, e, PMF.toOuterMeasure_map_apply]; rfl

theorem distance_equiv (e : α ≃ β) (μ ν : Set α → ℝ≥0∞) :
    statisticalDistance (fun T => μ (e ⁻¹' T)) (fun T => ν (e ⁻¹' T)) = statisticalDistance μ ν :=
  e.injective.preimage_surjective.iSup_comp fun T => max (μ T - ν T) (ν T - μ T)
end Algorithms

section Steps
variable {Key X W Proof : Type}

/-- The real steps under one hash function. -/
theorem run_steps (h : Hash) (prove : X → W → RandomizedAlgorithm Proof) (Z : InstanceView Key X Proof → Option (X × W)) (V : InstanceVerifier X Proof) :
    ∀ k v, (V.steps (m := RandomizedAlgorithm) (.sample · .done) (fun _ q => .query q fun a => .done (a, ())) (fun _ x u => prove x u >>= fun π => pure (π, ())) Z k v ()).run h =
      V.steps (fun _ => PMF.uniformOfFintype _) (fun _ q => PMF.pure (h q, ())) (fun _ x u => ((prove x u).run h).map (·, ())) Z k v () := by
  induction V with
  | stop => intro k v; simp only [InstanceVerifier.steps]; rfl
  | query q next ih =>
    intro k v; simp only [InstanceVerifier.steps, RandomizedAlgorithm.run_bind, ih]; rfl
  | sample b next ih =>
    intro k v; simp only [InstanceVerifier.steps, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run, PMF.bind_pure, ih]; rfl
  | requestProof next ih =>
    rintro (_ | k) v <;> simp only [InstanceVerifier.steps]
    · rfl
    rcases Z v with _ | ⟨x, u⟩
    · rfl
    · simp only [RandomizedAlgorithm.run_bind, ih]; rfl

def copyVerifier : InstanceVerifier X Proof → AdvVerifier 256 X Proof
  | .stop => .halt
  | .query q next => .query q fun a => copyVerifier (next a)
  | .sample b next => .sample b fun a => copyVerifier (next a)
  | .requestProof next => .request fun x π => copyVerifier (next x π)

theorem bound_copyVerifier (V : InstanceVerifier X Proof) (n) : (copyVerifier V).QueryBound n ↔ V.QueryBound n := by
  induction V generalizing n <;> cases n <;> simp [copyVerifier, InstanceVerifier.QueryBound, AdvVerifier.QueryBound, *]

theorem copyVerifier_onto : Function.Surjective (copyVerifier (X := X) (Proof := Proof)) := fun V => by
  induction V with
  | halt => exact ⟨.stop, rfl⟩
  | query q k ih => choose f e using ih; exact ⟨.query q f, congrArg (AdvVerifier.query q) (funext e)⟩
  | sample q k ih => choose f e using ih; exact ⟨.sample q f, congrArg (AdvVerifier.sample q) (funext e)⟩
  | request k ih => choose f e using ih; exact ⟨.requestProof f, congrArg AdvVerifier.request (funext₂ e)⟩

def copyView : InstanceView Key X Proof ≃ CommitAndProve.View 256 Key X Proof where
  toFun v := ⟨v.key, v.proofs, v.trace, v.randomDraws⟩
  invFun v := ⟨v.ivk, v.sessions, v.trace, v.coins⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (Z : CommitAndProve.ViewEnv 256 Key X W Proof) (V : InstanceVerifier X Proof)

theorem real_copy {I K} (A : CommitAndProve.Argument 256 I X W Key K Proof) (key) (h : Hash) : ∀ k v,
    (realLoop A Z key (copyVerifier V) k (copyView v)).run h =
      (V.steps (fun _ => PMF.uniformOfFintype _) (fun _ q => PMF.pure (h q, ())) (fun _ x u => ((A.P key x u).run h).map (·, ())) (Z ∘ copyView) k v ()).map copyView := by
  induction V with
  | stop => intro k v; simp only [InstanceVerifier.steps, copyVerifier, realLoop]; exact (PMF.pure_map ..).symm
  | query q next ih =>
    intro k v; simp only [InstanceVerifier.steps, copyVerifier, realLoop, OracleAlgorithm.run, bind, PMF.pure_bind, ← ih]; rfl
  | sample b next ih =>
    intro k v; simp only [InstanceVerifier.steps, copyVerifier, realLoop, OracleAlgorithm.run, bind, PMF.map_bind, ← ih]; rfl
  | requestProof next ih =>
    rintro (_ | k) v <;> simp only [InstanceVerifier.steps, copyVerifier, realLoop, Function.comp_apply]
    · exact (PMF.pure_map ..).symm
    rcases Z (copyView v) with _ | ⟨x, u⟩
    · exact (PMF.pure_map ..).symm
    · simp only [run_libBind, bind, PMF.map_bind, PMF.bind_map, Function.comp_apply, ← ih]; rfl

theorem ideal_copy {PP} (S : CommitAndProve.Simulator 256 PP Key X Proof) : ∀ k v s,
    idealLoop S Z (copyVerifier V) k (copyView v) s =
      (V.steps (fun _ => PMF.uniformOfFintype _) S.answer (fun s x _ => S.prove s x) (Z ∘ copyView) k v s).map copyView := by
  induction V with
  | stop => intro k v s; simp only [InstanceVerifier.steps, copyVerifier, idealLoop]; exact (PMF.pure_map ..).symm
  | query q next ih =>
    intro k v s; simp only [InstanceVerifier.steps, copyVerifier, idealLoop, bind, PMF.map_bind, ← ih]; rfl
  | sample b next ih =>
    intro k v s; simp only [InstanceVerifier.steps, copyVerifier, idealLoop, bind, PMF.map_bind, ← ih]; rfl
  | requestProof next ih =>
    rintro (_ | k) v s <;> simp only [InstanceVerifier.steps, copyVerifier, idealLoop, Function.comp_apply]
    · exact (PMF.pure_map ..).symm
    rcases Z (copyView v) with _ | ⟨x, u⟩
    · exact (PMF.pure_map ..).symm
    · simp only [bind, PMF.map_bind, ← ih]; rfl
end Steps

variable {R : RelationOnWeights} {Key Proof : Type} (A : IndexedArgument R Key Proof)

abbrev relation (R : RelationOnWeights) : CommitAndProve.IndexedRelation R.Index R.Instance R.Witness R.PublicParameters := ⟨R.Holds, R.publicParameters⟩
abbrev argument : CommitAndProve.Argument 256 R.Index R.Instance R.Witness Key A.ProverKey Proof :=
  ⟨fun i => (A.commit i).asOracleAlgorithm, fun key x u => (A.prove key x u).asOracleAlgorithm, fun key x π => (A.verify key x π).asOracleAlgorithm⟩

theorem complete_iff (α) : A.Complete α ↔ CommitAndProve.HasCompletenessError (relation R) (argument A) α := by
  refine forall₄_congr fun i x u _ => iff_of_eq (congrArg (· ≤ α) (pr_eq id (fun h => ?_) {b | b = false}).symm)
  simp only [CommitAndProve.completenessExp, CommitAndProve.sessionExp, run_libBind', run_copy, RandomizedAlgorithm.run_bind, PMF.map_id]

theorem binding_iff (E : IndexExtractor R Key Proof) (ε) :
    A.Binding E ε ↔ CommitAndProve.HasIndexBindingWith (relation R) (argument A) ⟨E.index, E.witness⟩ ε := by
  refine forall₃_congr fun n n' State => ?_
  rw [copy_onto.forall]
  refine forall_congr' fun C => ?_
  rw [(copy_onto.comp_left (α := State)).forall]
  refine forall_congr' fun P => imp_congr (bound_copy ..).symm (imp_congr (forall_congr' fun _ => (bound_copy ..).symm) (iff_of_eq (congrArg (· ≤ ε n n') ?_)))
  refine .trans (congrArg _ ?_) (pr_eq (fun o : Bool × Option R.Index × R.Instance × R.Witness => ⟨o.1, o.2.1, o.2.2.1, o.2.2.2⟩) (fun h => ?_) _).symm
  · ext ⟨b, _ | i, x, u⟩
    · simp [CommitAndProve.bindingBad, CommitAndProve.IndexedRelation.rel']
    · simp only [CommitAndProve.bindingBad, CommitAndProve.IndexedRelation.rel', CommitAndProve.IndexedRelation.L, Set.mem_preimage, Set.mem_ofPred_eq,
        Option.mem_def, Option.some.injEq, exists_eq_left']
      exact and_congr_right' ⟨.inr, fun y z => y.elim (· ⟨u, z⟩) (· z)⟩
  · simp only [CommitAndProve.bindingExp, run_libBind', run_copy, run_trace, RandomizedAlgorithm.run_bind, PMF.map_bind, Function.comp_apply,
      RandomizedAlgorithm.run_pure, PMF.pure_map]
    rfl

theorem private_iff (S : IndexSimulator R Key Proof) (ζ) : A.Private S ζ ↔
    CommitAndProve.HasStrongIndexPrivacyWith (relation R) (argument A) ⟨S.State, S.start, S.answerQuery, S.simulateProof⟩ ζ := by
  refine forall_congr' fun i => ?_
  rw [(copyView (Key := Key) (X := R.Instance) (Proof := Proof)).bijective.comp_right.2.forall]
  refine forall_congr' fun Z => imp_congr ⟨fun ok v => ok (copyView.symm v), fun ok v => ok (copyView v)⟩ (forall_congr' fun n => ?_)
  rw [(copyVerifier_onto.comp_left (α := Key)).forall, forall_comm]
  refine forall₂_congr fun V k => imp_congr (forall_congr' fun _ => (bound_copyVerifier ..).symm) ?_
  have ideal : CommitAndProve.idealExp (relation R) ⟨S.State, S.start, S.answerQuery, S.simulateProof⟩ (copyVerifier ∘ V) Z i k = PMF.map copyView _ :=
    (congrArg (PMF.bind _) (funext fun out : Key × S.State => ideal_copy Z (V out.1) ⟨S.State, S.start, S.answerQuery, S.simulateProof⟩ k { key := out.1 } out.2)).trans (PMF.map_bind ..).symm
  have real := pr_eq (b := CommitAndProve.realExp (argument A) (copyVerifier ∘ V) Z i k) (a := A.commit i >>= fun out =>
      (V out.1).steps (m := RandomizedAlgorithm) (.sample · .done) (fun _ q => .query q fun a => .done (a, ()))
        (fun _ x u => A.prove out.2 x u >>= fun π => pure (π, ())) (Z ∘ copyView) k { key := out.1 } ()) copyView fun h => by
    simp only [CommitAndProve.realExp, run_libBind', run_copy, RandomizedAlgorithm.run_bind, PMF.map_bind, run_steps]
    refine congrArg _ (funext fun out => (real_copy Z (V out.1) (argument A) out.2 h k { key := out.1 }).trans ?_)
    simp only [run_copy]
  simp only [real, ideal, CommitAndProve.prob, PMF.toOuterMeasure_map_apply]
  exact and_congr (iff_of_eq (congrArg (· ≤ ζ n k) (distance_equiv copyView _ _).symm)) .rfl

end Proofs.Single

