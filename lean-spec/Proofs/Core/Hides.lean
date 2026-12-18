-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.HandHides

/-! Zero knowledge with parameters and secrets picked after queries. -/

set_option maxRecDepth 20000
set_option exponentiation.threshold 400
open scoped ENNReal Proofs.Conditions
namespace Proofs.Core.Hand
open Statements Proofs.Front Proofs.Steps Proofs.Core.At Proofs.Core.Shared Proofs.Blind.Kernel

theorem single_le (n m k : ℕ) : handBound 0 n (m + 2 ^ 54) (min k (2 ^ 15)) + (1 : ℕ) / 2 ^ 250 ≤ zeroKnowledgeErrorAt (m + n) k + k * (m + n : ℕ) / 2 ^ 230 := by
  refine le_trans (add_le_add (handBound_mono (n' := m + n) (m' := 2 ^ 54) le_rfl (by omega) (by omega) le_rfl) le_rfl) ?_
  generalize m + n = n
  refine le_trans (b := zeroKnowledgeErrorAt n (min k (2 ^ 15)) + (min k (2 ^ 15) : ℕ) * n / 2 ^ 230) ?_ (by simp only [zeroKnowledgeErrorAt]; gcongr <;> exact min_le_left ..)
  have few := min_le_right k (2 ^ 15)
  generalize min k (2 ^ 15) = k at few ⊢
  simp only [handBound, setBound, Shared.opened, KL.Klv.linkBound, zeroKnowledgeErrorAt]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_one, ENNReal.toReal_natCast]
  have room : (0 : ℝ) ≤ 2 ^ 15 - k := sub_nonneg.2 (by exact_mod_cast few)
  have a : (0 : ℝ) ≤ n := n.cast_nonneg
  have b : (0 : ℝ) ≤ k := k.cast_nonneg
  push_cast
  linarith [mul_nonneg room a, mul_nonneg room b, mul_nonneg a b, mul_nonneg b b]

theorem single_hides [KL.Final.Intake] {files data A V s par} (is : Is files V) (passes : checkProverDescription files data = some A) (meant : Says s par V) (x test) :
    ∃ S, ∀ own, ∀ y ∈ (interp files V x).provers data own, HidesAfter ((interp files V x).providerFor s test y.1 y.2 own).stateful S 1 ((interp files V x).forSpec s test).index
      (min A.batches (2 ^ 15)) fun n m k => handBound 0 n m (min k (min A.batches (2 ^ 15))) := by
  obtain ⟨S, zk⟩ := front_hides (Keys := ((interp files V x).forSpec s test).Keys) is passes x (bound := ⟨0, A.batches⟩) ⟨Nat.zero_le _, le_rfl⟩ (single (I := interp files V x) s test)
  refine ⟨S, ?_⟩
  rintro own _ ⟨all, same, rfl⟩
  let all' : ProverSetup V own := { all with scoresToTry := classesOf }
  have := all.faithful
  let H := all'.provers.labelled x
  let Z := ((interp files V x).providerFor s test H (fun ρ ρ' b => if b then ρ' b else ρ b) own).stateful
  have fair (z : Z.Secrets) l y (a : Z.Admits z l y ()) : Fair (P := V.iopWith x) z.1 y.1 ([(0, y.2)], []) [y.2] :=
    fair_of (files := files) (test := test) (H := H) (bound := ⟨0, 1⟩) (own := own) (y := z) (l := []) meant ⟨Nat.one_pos, by
      rintro _ _ _ ⟨⟩
      exact ⟨a.1.2, List.forall_mem_singleton.2 ((if_pos a.1.1).mpr a.2), fun _ _ m => by cases List.mem_singleton.1 m; exact ⟨rfl, a.1.1⟩, nofun⟩⟩
  have joined : Joins H fun ρ ρ' b => if b then ρ' b else ρ b := ⟨(joins all').law, fun w a b => by simp only [H, HonestProvers.labelled, (joins all').model]⟩
  exact same% (zk all' same Z.Secrets Z.State Z.start Z.prove Z.Admits id ((interp files V x).forSpec s test).index (min A.batches (2 ^ 15))
    (fun z h keys k made => single_acts (I := interp files V x) rfl joined made ((min_le_right ..).trans (min_le_left ..)) (fair z))
    fun z l y u a => ⟨(fair z l y a).admitted, _, _, _, turnOf (I := interp files V x) y, rfl, rfl, rfl, rfl, rfl, by rintro _ _ ⟨⟩; exact fair z l y a⟩)

theorem many [KL.Final.Intake] (pp : SeparatedProverParameters flashProveChecker flashProveTranslator) : 2 ^ 13 ≤ min pp.bound.batches (2 ^ 15) := by
    obtain ⟨V, chose, -⟩ := reads pp.toSeparatedParameters
    obtain ⟨passes, unfixed, -⟩ := plans_give chose.is pp.proverPasses
    obtain ⟨-, -, some, setup⟩ := Proved.witnessesExist V _ passes
    obtain ⟨setup, described⟩ := setup (some unfixed)
    have := setup.faithful
    exact (Argument.le_finalReplyCount setup).trans_eq (congrArg (min · _) (runs_eq chose.is pp.proverPasses setup (congrFun described)))

end Proofs.Core.Hand
