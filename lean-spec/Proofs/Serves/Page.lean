-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Serves.Defs

/-! What holds of the honest prover's files for any protocol. -/

noncomputable section
namespace Proofs.Serves
open Statements Proofs.Prover DeterministicAlgorithm
variable {P : HolographicProtocol} (H : HonestProvers P) (secrets : P.Secrets)

theorem release_commitment {Secret : Type} (S : Encoding Secret) (g linking string secret committer salts fresh) (h : Hash) :
    ((S.commitOutput g linking string secret committer salts fresh).evaluate h).commitment =
      (S.commit g string secret (committer.randomness, salts)).evaluate h := by
  simp only [Encoding.commitOutput, Encoding.commit, evaluate_bind, evaluate_pure]

/-- The releases carry the commitments to the two secrets. -/
theorem release_commitments (hash : Hash) (ρ ρ' salts fresh) :
    let made := (H.commitOutputs secrets ρ ρ' salts fresh).evaluate (ruledHash hash)
    made.1.commitment = (P.commit secrets.1 ((H.committers secrets ρ ρ').1.randomness, salts)).evaluate hash ∧
    made.2.commitment = (P.commitSafeguard secrets.2
      ((H.committers secrets ρ ρ').2.randomness, fun index => salts (4 + index.1, index.2))).evaluate hash := by
  simp only [HonestProvers.commitOutputs, HolographicProtocol.commit, HolographicProtocol.commitSafeguard, evaluate_workRuled,
    evaluate_bind, evaluate_pure, release_commitment, and_self]

theorem check_bind_none {α β : Type} {a : Check α} {f : α → Check β} {h : Hash} (e : a.run.evaluate h = none) :
    (a >>= f).run.evaluate h = none := by
  rw [OptionT.run_bind, Option.elimM, evaluate_bind, e]; rfl

theorem check_bind_all {α β : Type} {a : Check α} {f : α → Check β} {h : Hash} (e : ∀ x, (f x).run.evaluate h = none) :
    (a >>= f).run.evaluate h = none := by
  rw [OptionT.run_bind, Option.elimM, evaluate_bind]
  cases a.run.evaluate h
  exacts [rfl, e _]

/-- Without the weights' setup file, the verifier rejects. -/
theorem verify_without_setup (hash : Hash) (C prompt output) (p : P.BatchLayout) (key) (files : ProofStrings)
    (e : files.weights.commitString = []) : (P.verify C prompt output (p, key, files)).evaluate hash = false := by
  simp only [HolographicProtocol.verify, evaluate_workRuled, HolographicProtocol.check, HolographicProtocol.checkSlotString, evaluate_bind, evaluate_pure]
  rw [check_bind_none]; rfl
  refine check_bind_all fun string => check_bind_all fun _ => check_bind_none (check_bind_all fun _ => check_bind_none ?_)
  rw [e]
  exact check_bind_none (check_bind_none rfl)

theorem littleEndian_length (n k) : (littleEndian n k).length = n := by simp [littleEndian]

theorem hash_length (h : Hash) (x) : ((Statements.hash x).evaluate h).length = 32 := littleEndian_length ..

theorem levelAbove_length (h : Hash) : ∀ l : List Bytes, (∀ x ∈ l, x.length = 32) → ∀ x ∈ (levelAbove l).evaluate h, x.length = 32
  | [], k | [_], k => by simpa [levelAbove] using k
  | a :: b :: l, k => by
    simp only [levelAbove, evaluate_bind, evaluate_pure, List.forall_mem_cons] at k ⊢
    exact ⟨hash_length .., levelAbove_length h l k.2.2⟩

theorem over_length (h : Hash) (l : List Bytes) (k : ∀ x ∈ l, x.length = 32) : ((Tree.over l).evaluate h).root.length = 32 := by
  have : ∀ (steps : List ℕ) (levels : List (List Bytes)), (∀ x ∈ levels.getLastD [], x.length = 32) →
      ∀ x ∈ ((steps.foldlM (fun (below : List (List Bytes)) _ => do pure (below ++ [← levelAbove (below.getLastD [])])) levels).evaluate h).getLastD [],
        x.length = 32 := by
    intro steps
    induction steps with
    | nil => exact fun _ => id
    | cons _ steps ih =>
      intro levels k
      rw [List.foldlM_cons, evaluate_bind]
      refine ih _ ?_
      rw [evaluate_bind, evaluate_pure, List.getLastD_concat]
      exact levelAbove_length h _ k
  have head (l : List Bytes) (k : ∀ x ∈ l, x.length = 32) : (l.headD (littleEndian 32 0)).length = 32 := by
    cases l
    exacts [littleEndian_length .., k _ (.head _)]
  rw [Statements.Tree.over, evaluate_bind]
  exact head _ (this _ [l] k)

theorem proveBatch_length (h : Hash) (p : P.BatchLayout) (index releases texts online salts) :
    let made := (P.proveBatch p index releases texts online salts).evaluate h
    34 ≤ made.1.length ∧ ∀ slot < P.maxBatchSize p, 37 ≤ (made.2 slot).1.length := by
  simp only [HolographicProtocol.proveBatch, evaluate_bind, evaluate_pure, evaluate_mapM]
  refine ⟨?_, fun slot lt => ?_⟩
  · simp only [List.length_append, littleEndian_length, List.length_cons]; omega
  · rw [List.getD_eq_getElem _ _ (by simpa using lt)]
    simp only [List.length_append, littleEndian_length, List.length_cons, List.getElem_map, hash_length]; omega

theorem proveBatch_evidence (h : Hash) (p : P.BatchLayout) (index releases texts online salts) {slot} (lt : slot < P.maxBatchSize p) :
    68 ≤ (((P.proveBatch p index releases texts online salts).evaluate h).2 slot).2.length := by
  simp only [HolographicProtocol.proveBatch, evaluate_bind, evaluate_pure, evaluate_mapM]
  rw [List.getD_eq_getElem _ _ (by simpa using lt)]
  simp only [List.length_append, littleEndian_length, List.getElem_map, hash_length]; omega

/-- A client's file names its slot. -/
theorem proveBatch_slot (h : Hash) (p : P.BatchLayout) (index releases texts online salts slot) :
    ((((P.proveBatch p index releases texts online salts).evaluate h).2 slot).1.drop 1).take 4 = littleEndian 4 slot := by
  simp only [HolographicProtocol.proveBatch, evaluate_bind, evaluate_pure, List.append_assoc]
  exact List.take_left' (littleEndian_length ..)

theorem opening_slot (h : Hash) (p : P.BatchLayout) (index releases texts online salts slot) :
    (((P.proveBatch p index releases texts online salts).evaluate h).2 slot).2.take 4 = littleEndian 4 slot := by
  simp only [HolographicProtocol.proveBatch, evaluate_bind, evaluate_pure, List.append_assoc]
  exact List.take_left' (littleEndian_length ..)

end Proofs.Serves
