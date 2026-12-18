-- Copyright 2026 Anthropic PBC. Parts adapted from cslib (Copyright (c) 2026 Samuel Schlesinger; Apache-2.0), modified by Anthropic, December 2026.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Base.Algorithms
import Proofs.Checks.TopEq

/-! The page's random tape is the implementation's uniform tape. -/

noncomputable section
open Statements HashCore.F128
namespace Proofs.Plans
open Top (tapeOf)

theorem uniform_map {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun a h => if_neg fun k => h (by simp [k])]
  simp [Fintype.card_congr e]

theorem uniform_prod (α β : Type) [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    PMF.uniformOfFintype (α × β) = (PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).map (a, ·) := by
  ext ⟨a, b⟩
  simp only [PMF.bind_apply, PMF.map_apply, Prod.mk.injEq, PMF.uniformOfFintype_apply]
  rw [tsum_eq_single a fun x h => by simp [h.symm], tsum_eq_single b fun x h => by simp [h.symm]]
  simp [ENNReal.mul_inv]

theorem run_uniform (α : Type) [Fintype α] [Nonempty α] (hash) :
    (FlashProve.Compiler.CodeToy.uniform α).run hash = PMF.uniformOfFintype α :=
  uniform_map (Finite.equivFinOfCardEq (Nat.sub_add_cancel Nat.card_pos).symm).symm

/-- The cell that a digit stands for. -/
def cell (d : ℕ) : ZMod p128 × HashCore.Bf := (d, .ofNat (d / modulus))

theorem cell_snd {d} (lt : d < modulus * 2 ^ 64) : (cell d).2.toNat = d / modulus :=
  (UInt64.toNat_ofNat').trans (Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul lt))

theorem cell_bijective : Function.Bijective fun d : Fin (modulus * 2 ^ 64) => cell d := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b e => Fin.ext ?_, ?_⟩
  · have high : a.1 / modulus = b.1 / modulus := (cell_snd a.2).symm.trans ((congrArg (·.2.toNat) e).trans (cell_snd b.2))
    have low : a.1 % modulus = b.1 % modulus := (ZMod.natCast_eq_natCast_iff' _ _ p128).1 (congrArg Prod.fst e)
    rw [← Nat.div_add_mod a.1 modulus, high, low, Nat.div_add_mod]
  · rw [Fintype.card_fin, Fintype.card_prod, ZMod.card, HashCore.Bf.card_eq]; rfl

theorem digits_uniform {α : Type} [Fintype α] [Nonempty α] {base} (f : ℕ → α)
    (bij : Function.Bijective fun d : Fin base => f d) (n m : ℕ) :
    (PMF.uniformOfFintype (Fin (base ^ (n * m) - 1 + 1))).map (fun k (i : Fin n) (j : Fin m) => f (k.1 / base ^ (m * i + j) % base)) =
      PMF.uniformOfFintype _ := by
  have pos : 0 < base := (bij.2 Classical.ofNonempty).choose.pos
  let e : Fin (base ^ (n * m) - 1 + 1) ≃ (Fin n → Fin m → α) := (finCongr (Nat.sub_add_cancel (Nat.pow_pos pos))).trans <|
    finFunctionFinEquiv.symm.trans <| (Equiv.arrowCongr finProdFinEquiv.symm (.ofBijective _ bij)).trans (Equiv.curry ..)
  refine Eq.trans (congrArg (PMF.map · _) ?_) (uniform_map e)
  funext k i j
  show _ = f (finFunctionFinEquiv.symm (Fin.cast (Nat.sub_add_cancel (Nat.pow_pos pos)) k) (finProdFinEquiv (i, j))).1
  rw [finFunctionFinEquiv_symm_apply_val, finProdFinEquiv_apply_val, add_comm (m * i)]; rfl

theorem run_sample (lines cells : ℕ) (hash : Hash) :
    (RandomTape.sample lines cells).run hash = (PMF.uniformOfFintype (KL.Tape p128 lines cells)).map tapeOf := by
  refine Eq.trans ?_ (congrArg (PMF.map tapeOf) (digits_uniform cell cell_bijective lines cells))
  rw [PMF.map_comp]
  refine congrArg (PMF.bind _) (funext fun k => congrArg PMF.pure (funext₂ fun i j => ?_))
  dsimp only [Function.comp, tapeOf]
  split
  · exact Prod.ext rfl (cell_snd (Nat.mod_lt _ (by decide))).symm
  · rfl

/-- The two tapes of the one-time proofs, as the page holds them. -/
def tapesOf {n m n' m' : ℕ} (t : KL.Tape p128 n m × KL.Tape p128 n' m') : Bool → RandomTape :=
  fun ofSafeguard => if ofSafeguard then tapeOf t.2 else tapeOf t.1

theorem run_sampleTwo (n m n' m' : ℕ) (hash : Hash) :
    RandomizedAlgorithm.run hash (do
      let ρ ← RandomTape.sample n m
      let ρ' ← RandomTape.sample n' m'
      pure fun ofSafeguard : Bool => if ofSafeguard then ρ' else ρ) =
    (PMF.uniformOfFintype (KL.Tape p128 n m × KL.Tape p128 n' m')).map tapesOf := by
  simp only [RandomizedAlgorithm.run_bind, run_sample, RandomizedAlgorithm.run_pure]
  rw [uniform_prod, PMF.map_bind, PMF.bind_map]
  refine congrArg _ (funext fun a => ?_)
  rw [Function.comp, PMF.bind_map, PMF.map_comp]; rfl

section
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope} (T : Tables files) (plans : Fin (files.last + 1) → KL.Klv.Scrolls)
  (alone classes) (hash : Hash)

theorem run_sampleTape : (T.provers plans alone classes).sampleTape.run hash =
    (PMF.uniformOfFintype ((files.rooms.setup 0).kernel.Both ((plans 0).plans (files.contents 0).schedules.pair))).map tapesOf :=
  run_sampleTwo ..

theorem run_sampleLinkTape : (T.provers plans alone classes).sampleLinkTape.run hash =
    (PMF.uniformOfFintype ((files.rooms.setup 0).kernel.Both ((plans 0).plans (files.contents 0).schedules.pair))).map tapesOf :=
  run_sampleTwo ..

theorem run_sampleBatchTape (p) : ((T.provers plans alone classes).sampleBatchTape p).run hash =
    (PMF.uniformOfFintype ((files.rooms.setup 0).kernel.Reel ((plans 0).plans (files.contents 0).schedules.pair))).map tapeOf :=
  run_sample ..
end

end Proofs.Plans
