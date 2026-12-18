-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Front.Files
import Proofs.Setup.FullBatches
import Proofs.Steps.Complete
import Proofs.Steps.Sound
import Proofs.Texts.Theorems

/-! The secrets of a verifier description are in its format, and its batch layouts can be read. -/

noncomputable section
open scoped Classical
namespace Proofs.Front
open Statements

variable (V : ParsedVerifierDescription)

theorem shape_eq (i : Fin (V.last + 1)) : (parOf V).shape i = batchShapeOf (V.contents i).schedules (V.sharedSlots i) := by
  simp only [parOf, parFrom, Fin.ofNat_val_eq_self]

theorem longest_eq (i : Fin (V.last + 1)) : (parOf V).longest i = (V.parameters i).longest := by
  rw [BatchShapes.longest, shape_eq]; rfl

/-- How a batch layout is read. -/
abbrev layoutOf (i : ℕ) (bytes : Option Bytes) : Option V.iop.BatchLayout :=
  if i ≤ V.last ∧ bytes.isSome = V.sharedSlots i then V.readBatchLayout (.ofNat _ i, bytes.getD []) else none

theorem placements : (∀ i bytes, ∀ p ∈ layoutOf V i bytes, V.iop.indexOf p = i) ∧ ∀ p, ∃ bytes, layoutOf V (V.iop.indexOf p) bytes = some p := by
  refine ⟨fun i bytes p m => ?_, fun ⟨i, p⟩ => ⟨if V.sharedSlots i then some p.bytes else none, ?_⟩⟩
  · replace m := Option.ite_none_right_eq_some.1 (show (if i ≤ V.last ∧ _ then V.readBatchLayout _ else none) = _ from m)
    obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 m.2
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le m.1.1)
  · change (if i.1 ≤ V.last ∧ _ then V.readBatchLayout (.ofNat _ i.1, _) else none) = _
    rw [if_pos ⟨Nat.le_of_lt_succ i.2, by change _ = V.sharedSlots i; cases V.sharedSlots i <;> rfl⟩, Fin.ofNat_val_eq_self]
    obtain ⟨q, e⟩ := chosen_some (c := fun q : (V.parameters i).BatchLayout => V.sharedSlots i → BatchLayout.bytes q = (if V.sharedSlots i then some p.bytes else none).getD [])
      ⟨p, fun s => by rw [if_pos s]; rfl⟩
    have same : q = p := PlacementEq.bytes_injective (V.rooms.setup i) (by
      by_cases s : V.sharedSlots i
      · exact (chosen_spec e s).trans (by rw [if_pos s]; rfl)
      · have one : (PlacementEq.shape (V.rooms.setup i)).track = 1 := if_neg fun k => s k.1
        exact (PlacementEq.bytes_one q one).2.trans (PlacementEq.bytes_one p one).2.symm)
    exact (congrArg (Option.map _) e).trans (same ▸ rfl)

theorem served (i) : ∃ p, ∀ x y, (V.parameters i).WellFormed (0 :: x) y → V.iop.Admitted ⟨i, p⟩ [⟨x, y, 0⟩] := by
  obtain ⟨pos, -, -, -, -, p, k⟩ := Proved.fullBatchesAdmitted V i
  refine ⟨p, fun x y t => ⟨k _ pos fun j z e => ?_, fun z e _ => by cases List.mem_singleton.1 e; exact t⟩⟩
  obtain ⟨rfl, rfl⟩ : j = 0 ∧ z = ⟨x, y, 0⟩ := by rcases j with _ | j <;> simp_all
  rw [if_pos (dvd_zero _)]; exact t

/-- Requests at temperature 0. -/
theorem cold_requests {scope} [Proofs.KnownOutputs scope] (files : ParsedVerifierDescription scope) (i) (w : files.iop.Weights) (long : 2 ≤ (files.parameters i).longest) :
    ∃ prompt output output', prompt.getD 8 0 = 0 ∧ (∀ y ∈ [output, output'], (files.parameters i).WellFormed (0 :: prompt) y) ∧
      (∀ c < 42, files.iop.ValidOutput w (c :: prompt) output) ∧ ¬ files.iop.ValidOutput w (0 :: prompt) output' := by
  have T := files.full_tokensAgree
  obtain ⟨two, small, first⟩ : 2 ≤ files.model.tokens ∧ files.model.tokens ≤ 2 ^ 20 ∧
      files.model.firstToken.getD 0 < files.model.tokens := by
    rw [T.tokens i, T.firstToken i]; exact (KL.Final.Proof.facts (files.rooms.setup i)).2.2.2.2.1
  obtain ⟨s, hs⟩ : ∃ s : ℕ, files.model.firstToken.getD 0 = s := ⟨_, rfl⟩
  replace first : s < files.model.tokens := hs ▸ first
  let prompt : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, s]
  have own (a : ℕ) (lt : a < files.model.tokens) : (files.parameters i).WellFormed (0 :: prompt) [a] := by
    refine ⟨(by decide : 0 < 42), ?_, Nat.zero_le _, Nat.one_pos, Nat.one_lt_two, long, ?_, ?_⟩
    · show ∀ n : ℕ, n ∈ prompt → n < 2 ^ 32
      simp [prompt]; omega
    · show ∀ n : ℕ, n ∈ [s, a] → n < files.model.tokens
      simp [first, lt]
    · intro u (m : files.model.firstToken = some u)
      rw [m] at hs; exact congrArg some hs.symm
  have well a lt := (files.wellFormed_iff_some _ _).2 ⟨i, own a lt⟩
  obtain ⟨a, lt, next⟩ : ∃ a : ℕ, a < files.model.tokens ∧ files.iop.nextToken w prompt = some a :=
    ⟨_, (Proofs.Outputs.firstMaximum_spec files.model.tokens _).1 (by omega), rfl⟩
  have valid (b : ℕ) (lt : b < files.model.tokens) : files.iop.ValidOutput w (0 :: prompt) [b] ↔ a = b := by
    simp [files.validOutput_iff_drawn w (dvd_zero 7), well b lt, next]
  obtain ⟨b, lt', other⟩ : ∃ b : ℕ, b < files.model.tokens ∧ a ≠ b := ⟨1 - a, by omega⟩
  refine ⟨prompt, [a], [b], rfl, by simpa using ⟨own a lt, own b lt'⟩, fun c small => ?_, (valid b lt').not.2 other⟩
  obtain ⟨⟨-, u⟩, v, -⟩ := (valid a lt).2 rfl
  have meets (g : ℕ → ℤ) (zero : ∑ t ∈ Finset.Ico 0 1, min (g t) 2816 ≤ (0 : ℕ)) (G K β : ℕ) :
      ∑ t ∈ Finset.Ico 0 1, min (g t) 2816 ≤ G ∧ ((Finset.Ico 0 1).filter fun t => 2816 < g t).card ≤ K ∧ (β = 1 → g 0 < 512) := by
    have : g 0 ≤ 0 := by simpa using zero
    refine ⟨zero.trans (by omega), ?_, fun _ => by omega⟩
    rw [Finset.filter_eq_empty_iff.2 fun t m => by obtain rfl : t = 0 := by simpa using m
                                                   omega]; simp
  exact ⟨⟨small, u⟩, meets _ v ..⟩

theorem hasSecrets (X : ParsedProverDescription V) (passes : X.Passes) (unfixed : V.FixNothing) : Nonempty V.iop.Secrets :=
  let ⟨_, ⟨g⟩, k, _⟩ := Proved.witnessesExist V X passes; let ⟨w⟩ := k unfixed; ⟨w, g⟩

end Proofs.Front
