-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IndexModes.lean: with the string and the index, the prover names a mode in each proof. As KL/GuardModes. -/
import KL.IndexCompile
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {round total : ℚ≥0}
theorem Pair.charged_more {S : Pair} (count : S.bounded round total) (c q m : ℕ) (pos : 1 ≤ m) {most : FileKind → ℕ} (h : ∀ k, most k ≤ m) {s} :
    chargedOnceError (up round) s (up <| S.charge ·) 1 c q m most ≤ Errors.compiledForMany ⟨up round, up total, s⟩ c q m := by
  have := add_le_add_left (Pair.charged_le count c q m pos h) s
  rw [Final.chargedOnceError_eq, Errors.compiledForMany] at *
  exact le_of_eq_of_le (by ring) (this.trans_eq (by ring))
namespace Guarded
variable {S : Guarded p} (T : ServiceTypes) (proof : T.Package → ProofFiles) (c : S.Vouched round total)
noncomputable def allOdds (S : Guarded p) : Iop.FamilyErrors S.Mode := { S.odds with online := fun _ => S.chances.online }
include c
theorem Vouched.allRounds {goal : ∀ mode, (S.spoken T proof mode).Goal} (h : ∀ mode w s outcome slot entry, (∀ prompt : List Token, prompt.tail = entry.prompt →
      S.client mode outcome slot entry.masks prompt entry.output → S.claim mode w.1 prompt entry.output ∧
        ∀ v ∈ S.read mode outcome slot entry.verdictMasks, S.IsRight mode w.1 s.1 prompt entry.output v) → goal mode w (some s) outcome slot entry) :
    Nonempty (Iop.Family.RoundByRound (T := S.kinds T proof) S.strings goal S.allOdds) :=
  ⟨⟨S.Far, fun _ data word w => S.model.Fixes data.1 word w.1, S.Holds, c.far, c.samples, fun string _ => c.model string, by rintro string - _ ⟨⟩; exact c.ties string,
    fun mode _ far _ data data' word word' entries _ _ => c.batch far mode _ data data' word word' entries (h mode)⟩⟩
variable (apart : Injective S.describe) (mode : S.Mode)
include apart mode
theorem Vouched.allRegular : Iop.Family.Regular (T := S.kinds T proof) S.strings S.spun S.allOdds (up round) (up strung) (up <| S.charge ·) 1 where
  pieces := pieces_ok c.passes
  model := (c.regular T proof mode).model
  safeguard := (c.regular T proof mode).safeguard
  online mode := (c.regular T proof mode).online
  string := up_mono c.count.2
  sample := ⟨le_rfl, (Pair.bounded_round c.count.1).1⟩
  sums o := by
    refine ⟨((congrArg List.sum (S.credits false o).1).trans (up_sum _)).trans_le (le_most (fun b => (S.creditedOnce false false b).sum) _),
      ((congrArg List.sum (S.credits true o).1).trans (up_sum _)).trans_le (le_most (fun b => (S.creditedOnce false true b).sum) _),
      ((congrArg List.sum (S.credits false o).2.1).trans (up_sum _)).trans_le (le_most (fun b => (S.creditedOnce true false b).sum) _),
      ((congrArg List.sum (S.credits true o).2.1).trans (up_sum _)).trans_le (le_most (fun b => (S.creditedOnce true true b).sum) _),
      fun _ => ((congrArg List.sum (S.credits false o).2.2).trans (up_sum _)).trans_le (S.toPair.le_charge _)⟩
  seals := ⟨fun _ => [16 * volume S.maskShape], fun _ => le_rfl, fun _ _ => ⟨16 * volume S.maskShape,
    fun _ _ _ _ => Iop.Proof.enforces_all (Name := ℕ) (fun _ => rfl) _ _ _, fun _ _ _ _ _ => List.mem_cons_self⟩⟩
  words mode := ⟨⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => id⟩, fun _ outcome slot masks _ prompt output h => by
    have h : S.client mode outcome slot masks prompt output = true := h
    simp only [client, System.wellFormed, decide_eq_true_eq] at h
    exact h.1.2.2⟩
  label _ := labels_small "batch" (by decide)
  labels _ := show ["batch", "weights", "sample", "link", "safeguard", "sample2", "link2"].Nodup by decide
  apart _ _ _ h := apart h
variable {Secrets : Type} {Tape : S.Mode → Type} (provers : Iop.Provers (T := S.kinds T proof) S.strings Secrets Tape) (draws nextToken claims)
  (other : OtherFiles (Iop.laidOut (T := S.kinds T proof) S.strings S.spun provers draws) Tape) (provider : T.Provider) {variants : List Token → List (List Token)} {n : ℕ} (few : ∀ prompt, (variants prompt).length ≤ n)
include few
/-- **The same for verdicts**: client and bit check take the mode from the files that they share. -/
theorem Vouched.verdictsAtAny : VerdictsSoundAdaptiveAtEach ((Iop.Family.modes (T := S.kinds T proof) S.strings S.spun).bitCheckLinked false) variants (S.weightsOf T proof) (S.bareOf T proof)
    (fun w s prompt output r => S.IsRight r.1 w.1 s.1 prompt output r.2) (Errors.compiledForMany ⟨up round, up total, up strung⟩ (S.calls + n * 35 + S.slots * 34)) := by
  obtain ⟨pure⟩ := Vouched.allRounds T proof c (goal := fun m => (S.spoken T proof m).verdictGoal false fun w s => S.IsRight m w.1 s.1) fun _ _ s _ _ _ h prompt _ a b v hv => ⟨s, rfl, (h prompt a b).2 v hv⟩
  exact (((Iop.compile_chargesVerdictsOnce (T := S.kinds T proof) rfl pure (Vouched.allRegular T proof c apart mode) ⟨fun _ => le_rfl, (show S.slots < _ from (of_decide_eq_true c.passes).2.1).le⟩ few).2 fun m _ _ =>
    let ⟨_, _, a, b, le⟩ := spun_sized T proof m c.passes
    FewAlg.queryBound (Q := Any) (FewAlg.bind (few_le (few_linked a b ..) le) (fun _ _ => trivial) le_rfl)).any .sample Final.oneSampleOfTheSafeguard).fromOne
    fun q m pos => Pair.charged_more c.count.1 _ q m pos fun _ => by split <;> omega
end Guarded
end KL
