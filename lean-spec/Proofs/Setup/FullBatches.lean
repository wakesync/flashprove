-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Outputs.Exact
import Proofs.Setup.Limit
import Proofs.Setup.Shapes

open Statements Proofs.Setup
open KL.Ends (Lineup)

theorem Proved.fullBatchesAdmitted : delta% Statements.Goal.fullBatchesAdmitted := by
  intro files i
  let S := files.rooms.setup i
  have T := files.full_tokensAgree
  obtain ⟨p, admits⟩ := fullBatches S
  refine ⟨(clients S).1, (clients S).2, KL.Final.Proof.question S, fun many =>
    ⟨by
      have near : (files.contents i).layout.lineup.spread = false := (tracks S many).1
      generalize (files.contents i).layout.lineup = U at near
      intro k; split at k <;> first | (cases near; done) | (cases k; done), (tracks S many).2⟩,
    earliest S, p, fun l le h => admits l le fun k r m => ⟨fun d => ?_, fun d => (if_neg d).mp (h k r m)⟩⟩
  have fits : DecodedRequest.Fits _ files.model.tokens _ files.model.firstToken := ((if_pos d).mp (h k r m)).2.2
  rwa [T.tokens i, T.firstToken i] at fits

theorem Proofs.Setup.requests_at {scope} [Proofs.KnownOutputs scope] (files : ParsedVerifierDescription scope) (i) (w : files.iop.Weights) (long : 2 ≤ (files.parameters i).longest) (τ : ℕ) (mild : τ ≤ 320) :
    ∃ prompt output output', (request (0 :: prompt) []).temperature = τ ∧ (∀ y ∈ [output, output'], (files.parameters i).WellFormed (0 :: prompt) y) ∧
      (∀ c < 42, files.iop.ValidOutput w (c :: prompt) output) ∧ ∀ c, 7 ∣ c → ¬ files.iop.ValidOutput w (c :: prompt) output' := by
  have T := files.full_tokensAgree
  obtain ⟨two, small, first⟩ : 2 ≤ files.model.tokens ∧ files.model.tokens ≤ 2 ^ 20 ∧
      files.model.firstToken.getD 0 < files.model.tokens := by
    rw [T.tokens i, T.firstToken i]; exact (KL.Final.Proof.facts (files.rooms.setup i)).2.2.2.2.1
  obtain ⟨s, hs⟩ : ∃ s : ℕ, files.model.firstToken.getD 0 = s := ⟨_, rfl⟩
  replace first : s < files.model.tokens := hs ▸ first
  let prompt : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, τ, s]
  have own (a : ℕ) (lt : a < files.model.tokens) : (files.parameters i).WellFormed (0 :: prompt) [a] := by
    refine ⟨(by decide : 0 < 42), ?_, mild, Nat.one_pos, Nat.one_lt_two, long, ?_, ?_⟩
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
  refine ⟨prompt, [a], [b], rfl, by simpa using ⟨own a lt, own b lt'⟩, fun c small => ?_, fun c d k => other ?_⟩
  swap; · simpa [next] using ((files.validOutput_iff_drawn w d ..).1 k).2
  obtain ⟨⟨-, u⟩, v, -⟩ := (valid a lt).2 rfl
  have meets (g : ℕ → ℤ) (zero : ∑ t ∈ Finset.Ico 0 1, min (g t) 2816 ≤ (0 : ℕ)) (G K β : ℕ) :
      ∑ t ∈ Finset.Ico 0 1, min (g t) 2816 ≤ G ∧ ((Finset.Ico 0 1).filter fun t => 2816 < g t).card ≤ K ∧ (β = 1 → g 0 < 512) := by
    have : g 0 ≤ 0 := by simpa using zero
    refine ⟨zero.trans (by omega), ?_, fun _ => by omega⟩
    rw [Finset.filter_eq_empty_iff.2 fun t m => by obtain rfl : t = 0 := by simpa using m
                                                   omega]; simp
  exact ⟨⟨small, u⟩, meets _ v ..⟩

