-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Compiler.Eval
import Proofs.Goals.Steps
import Proofs.Steps.Fixed

/-! The checks on all files are the commit verifiers and the verifier of a request in a row. -/

noncomputable section
open scoped Classical
namespace Proofs.Steps
open Statements
variable {α β Secret : Type} {h : Hash} {S : Encoding Secret} {g linking : Bool} {C : Commitment}

theorem decides_iff (check : Check α) : (decides check).evaluate h = true ↔ (Check.at (ruledHash h) check).isSome := by
  simp only [decides, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]; rfl

theorem reading_bind {x : Reading α} {f : α → Reading β} {file r} (e : Reading.at h (x >>= f) file = some r) :
    ∃ a rest, Reading.at h x file = some (a, rest) ∧ Reading.at h (f a) rest = some r :=
  let ⟨a, k⟩ := Option.bind_eq_some_iff.1 ((Reading.at_bind ..).symm.trans e); ⟨a.1, a.2, k⟩

theorem of_read {n file a rest} (e : Reading.at h (read n) file = some (a, rest)) : a.length = n ∧ file = a ++ rest := by
  rw [Reading.at_read] at e
  obtain ⟨le, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
  exact ⟨List.length_take_of_le le, (List.take_append_drop ..).symm⟩

/-- A checked file begins with its head, which holds the other two results. -/
theorem of_checkFile {string key file r} (yes : Check.at h (S.checkString g linking string key C file) = some r) :
    let head := file.take (98 + S.answerLength)
    r = (head, (head.drop 34).take 32, head.drop 66) := by
  rw [Encoding.checkString, Reading.at_whole, FlashProve.Compiler.finished] at yes
  obtain ⟨⟨r', rest⟩, e, last⟩ := Option.bind_eq_some_iff.1 yes
  clear yes
  obtain rfl : r' = r := Option.some.inj (Option.ite_none_right_eq_some.1 last).2
  clear last
  obtain ⟨⟨head, copy, sample, _, _⟩, _, e', k⟩ := reading_bind e
  clear e
  obtain ⟨_, _, -, ⟨⟩⟩ := reading_bind k
  have e := e'
  clear e' k
  rw [Encoding.readProof] at e
  replace e := reading_bind e; obtain ⟨a, _, ra, e⟩ := e
  replace e := reading_bind e; obtain ⟨b, _, rb, e⟩ := e
  replace e := reading_bind e; obtain ⟨c, _, rc, e⟩ := e
  replace e := reading_bind e; obtain ⟨d, _, rd, e⟩ := e
  iterate 7 (replace e := reading_bind e; obtain ⟨_, _, -, e⟩ := e)
  obtain ⟨la, rfl⟩ := of_read ra
  obtain ⟨lb, rfl⟩ := of_read rb
  obtain ⟨lc, rfl⟩ := of_read rc
  obtain ⟨ld, rfl⟩ := of_read rd
  obtain ⟨rfl, rfl, rfl, -⟩ : a ++ b ++ c ++ d = head ∧ c = copy ∧ d = sample ∧ _ := by
    simpa only [Reading.at_pure, Option.some.injEq, Prod.mk.injEq, and_assoc] using e
  intro head
  have : head = a ++ b ++ c ++ d := by
    simp only [head, ← List.append_assoc]
    exact List.take_left' (by simp only [List.length_append, la, lb, lc, ld]; omega)
  rw [this]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show _ = _
    rw [List.append_assoc, List.drop_left' (by simp only [List.length_append, la, lb]), List.take_left' lc]
  · exact (List.drop_left' (by simp only [List.length_append, la, lb, lc])).symm

theorem verify_iff {draw key cm proof} : (S.verify g linking draw key cm proof).evaluate h = true ↔
    ∃ r, Check.at (ruledHash h) (S.checkString g linking (draw.evaluate (ruledHash h)) key cm.1 (cm.2 ++ proof)) = some r ∧ r.1 = cm.2 := by
  simp only [Encoding.verify, decides_iff, Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard]
  cases Check.at (ruledHash h) (S.checkString g linking (draw.evaluate (ruledHash h)) key cm.1 (cm.2 ++ proof)) <;> simp

theorem verify_split_iff {draw key file} : (S.verify g linking draw key (S.split C file).1 (S.split C file).2).evaluate h = true ↔
    (Check.at (ruledHash h) (S.checkString g linking (draw.evaluate (ruledHash h)) key C file)).isSome := by
  simp only [verify_iff, Encoding.split, List.take_append_drop, Option.isSome_iff_exists]
  exact exists_congr fun r => and_iff_left_of_imp fun e => congrArg (·.1) (of_checkFile e)

/-- After a yes, splitting the whole file gives commitment and proof back. -/
theorem split_of_verify {draw key cm proof} (yes : (S.verify g linking draw key cm proof).evaluate h = true) :
    S.split cm.1 (cm.2 ++ proof) = (cm, proof) := by
  obtain ⟨r, e, head⟩ := verify_iff.1 yes
  have k : (cm.2 ++ proof).take (98 + S.answerLength) = cm.2 := (congrArg (·.1) (of_checkFile e)).symm.trans head
  refine Prod.ext (Prod.ext rfl k) (List.append_cancel_left («as» := cm.2) ?_)
  exact (congrArg (· ++ _) k.symm).trans (List.take_append_drop ..)

theorem checkFiles_eq (string) (own : SecretStrings) : Check.at h (S.checkStrings g string C own) =
    let cm := (S.split C (own.link.getD own.commitString)).1
    if (Check.at h (S.checkKey own.key)).isSome ∧ (Check.at h (S.checkString g false string own.key C own.commitString)).isSome ∧
      ∀ link ∈ own.link, (Check.at h (S.checkString g true string own.key C link)).isSome
    then Check.at h (checkCopy cm.1 cm.2 ((cm.2.drop 34).take 32) (cm.2.drop 66) own.copy) else none := by
  obtain ⟨setup, copy, link, key⟩ := own
  rw [Encoding.checkStrings, Check.at_bind]
  rcases Check.at h (S.checkKey key) with _ | ⟨⟩; · simp
  rw [Option.bind_some, Check.at_bind]
  cases e : Check.at h (S.checkString g false string key C setup) with
  | none => simp
  | some r =>
    cases link with
    | none => obtain rfl := of_checkFile e; simp [Encoding.split]
    | some link =>
      cases e' : Check.at h (S.checkString g true string key C link) with
      | none => simp [e']
      | some r' => obtain rfl := of_checkFile e'; simp [e', Encoding.split]

end Proofs.Steps

open Statements Proofs.Steps in
theorem Proofs.Steps.verifierInSteps : delta% Statements.Fixed.verifierInSteps := by
  intro P h C p key c r files evidence
  simp only [verify_split_iff, HolographicProtocol.verifyWithVerdict, HolographicProtocol.keyPasses, Encoding.keyPasses, decides_iff, HolographicProtocol.verify, HolographicProtocol.check,
    HolographicProtocol.readOpenings, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
  change (Check.at _ _).isSome ∧ (∀ v ∈ _, (Check.at _ _).bind _ = _) ↔ _
  simp only [HolographicProtocol.checkBatch, Check.at_bind, Check.at_liftM, Option.bind_some, checkFiles_eq]
  generalize Check.at _ ((P.index p).elim ..) = taken
  rcases taken with _ | taken; · simp
  rw [Option.isSome_some, and_iff_right rfl]
  simp only [Option.bind_some]
  split
  swap; · next no => exact iff_of_false (fun k => by simp at k) fun k => no k.1
  split
  swap; · next no => exact iff_of_false (fun k => by simp at k) fun k => no k.2.1
  next a b =>
  rw [and_iff_right a, and_iff_right b]
  generalize Check.at _ (checkCopy _ _ _ _ files.weights.copy) = x
  generalize Check.at _ (checkCopy _ _ _ _ files.safeguard.copy) = y
  rcases x with _ | x; · simp
  rcases y with _ | y; · simp
  simp only [Option.bind_some]
  generalize Check.at _ (P.checkBatchString ..) = z
  rcases z with _ | z; · simp
  simp only [Option.bind_some]
  generalize Check.at _ (P.checkSlotString ..) = u
  rcases u with _ | u; · simp
  rcases r.verdict with _ | v; · simp
  simp only [Option.bind_some, Option.isSome_some, if_true, Check.at_bind, Check.at_guard]
  generalize Check.at _ (P.checkOpenings _ _ _ _ _ false) = w
  rcases w with _ | w <;> simp
