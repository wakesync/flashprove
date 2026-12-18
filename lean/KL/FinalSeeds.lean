-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSeeds.lean: few outputs, joined with soundness: the seed is drawn after the commitment, and the weights may be fitted to the noise function. -/
import KL.FinalFew
import KL.FewSeeds
set_option exponentiation.threshold 600
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve VerifiableInference
open scoped ENNReal
variable (setup : Setup)
abbrev Setup.words : ℕ := setup.schedules.terms.vocabulary
abbrev Setup.positions : ℕ := Single.rows setup.schedules setup.layout + 1
def Setup.logits (weights : setup.Weights) : List ℕ → Row := weights.function.elim 0 (·.logits weights.tensors)
/-- BLAKE2b's numbers behind the noise. -/
def hashedNoise (seed : ℕ) : ℕ → ℕ → ℕ := noiseNumber (keyAt 256 seed)
/-- If the prompt has the seed, the text and temperature 1, an output at class 1 to 5 of the sum is one of few that weights, text, seed, length and class fix. -/
def AmongFew (spare : ℕ) (weights : setup.Weights) (text : List Token) (seed : ℕ) (prompt output : List Token) : Prop := let asked := request prompt output
  asked.seed = seed → asked.temperature = 256 → prompt.drop 10 = text → ∀ level ∈ levels, asked.scoreClass % 7 = level.1 →
    let all := replies setup.words (setup.logits weights) (hashedNoise seed) text output.length level.1; output ∈ all ∧ all.Finite ∧ all.ncard < 2 ^ (bitsAt level output.length + spare)
/-- **That share is small for nearly all tables of numbers**, and BLAKE2b's numbers are a table. That they are one of the good tables is not stated. The poor tables are so few that those of many setups can be added up. -/
theorem manyShare_small (fewWords : setup.words ≤ 2 ^ 18) (fewEntries : volume setup.schedules.pair.shape ≤ 2 ^ 64) (spare : ℕ) (most : spare ≤ 128) (rare : ℕ) (below : rare ≤ 2 ^ 127) : let Tables := NoiseTables setup.positions setup.words
    let share := manyShare setup.words setup.positions setup.logits
    ({tables : Tables | ¬share tables.read spare ≤ 20 * setup.positions / 2 ^ spare}.ncard : ℝ) ≤ Fintype.card Tables / 2 ^ rare ∧ ∃ tables : Tables, share hashedNoise = share tables.read := by
  refine ⟨?_, tables_of _ fun s lt t v => ?_⟩; swap
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨a, b, shape⟩ : ∃ a b, setup.schedules.pair.shape = [a, b] := ⟨_, _, rfl⟩
  let read (w : setup.Weights) (x : Fin (a + 1) × Fin (b + 1)) := w.1 [x.1, x.2]
  have inj : Function.Injective read := fun u w e => Subtype.ext (u.2.1.symm.trans (.trans (funext fun l => by
    unfold clip; split; swap; · rfl
    rename_i k; rw [shape] at k; obtain _ | ⟨x, _ | ⟨y, ⟨⟩⟩⟩ := k
    exact congrFun e (⟨_, Nat.lt_succ_of_le x⟩, ⟨_, Nat.lt_succ_of_le y⟩)) w.2.1))
  let _ := Fintype.ofInjective read inj
  refine mostTables _ fewWords (by omega) ?_
  have rows := (Proof.facts setup).2.2.2.1.2.2
  have two {x y : ℕ} (h : x ≤ y) : 2 ^ x ≤ 2 ^ y := Nat.pow_le_pow_right two_pos h
  have c := Fintype.card_le_of_injective read inj
  rw [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at c
  replace c := c.trans ((Nat.pow_le_pow_left (show HashCore.F128.p128 ≤ 2 ^ 128 by decide +kernel) _).trans_eq (pow_mul ..).symm)
  have d := (Nat.pow_le_pow_left (show setup.words + 1 ≤ 2 ^ 19 by omega) setup.positions).trans_eq (pow_mul ..).symm
  have e := two (show 128 ≤ 256 - spare by omega)
  simp only [shape, volume, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at fewEntries
  have f : 128 * ((a + 1) * (b + 1)) + (19 * setup.positions + 24) + rare ≤ 2 * 2 ^ (256 - spare) := by unfold Setup.positions; omega
  generalize 2 ^ (256 - spare) = M at f ⊢
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul c (Nat.mul_le_mul d (show _ ≤ 2 ^ 24 by unfold Setup.positions; omega)))).trans ?_
  rw [← pow_add, ← pow_add, ← pow_add, show 4 = 2 ^ 2 from rfl, ← pow_mul]; exact two f
end KL.Final
