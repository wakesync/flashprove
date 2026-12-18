-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Base.lean: the few lemmas of the library that the twin reads, restated under names of its own, so that its imports stay generic.
Several proofs are those of files of FaceProof,
such as CompilerBase_0.
-/
import Face.CompilerHides
import FaceProof.SimulatorUncached_0
import FaceProof.UnionBound
import HashCoreProof.ZK.DeferS
import HashCoreProof.FS.TablesLeaf
import HashCoreProof.FS.Bad
import HashCoreProof.Front.WithBitChecksFacts

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

/-! ## 1. Bytes, tags, digests -/
namespace HashCore.Hide.Twin2
open _root_.VerifiableInference FlashProve.Compiler HashCore HashCore.Game

instance lawfulAlg : LawfulMonad DeterministicOracleAlgorithm := LawfulMonad.mk' _
  (id_map := fun x => by
    show x.bind _ = x
    induction x with
    | done a => rfl
    | query i k ih => exact congrArg _ (funext ih))
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => by
    show (x.bind f).bind g = x.bind _
    induction x with
    | done a => rfl
    | query i k ih => exact congrArg _ (funext ih))

theorem littleEndian_eq : littleEndian = le := rfl
theorem number_eq : number = ofLE := rfl
theorem tagged_eq : tagged = hInput := rfl

theorem ofBits_eq {n : ℕ} (d : Fin n → Bool) : Nat.ofBits d = (BitVec.ofBoolListLE (List.ofFn d)).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_ofBits, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE]
  by_cases hi : i < n <;> simp [hi, List.getD]

theorem digestBytes_eq (d : Digest) : digestBytes d = (digOfDigest d).bytes := by
  unfold digestBytes Dig.bytes digOfDigest
  rw [ofBits_eq, BitVec.toNat_cast, littleEndian_eq]

theorem le_ofLE_self : ∀ b : FlashProve.Compiler.Bytes, le b.length (ofLE b) = b
  | [] => rfl
  | a :: b => by
    have ih := le_ofLE_self b
    unfold le at ih ⊢
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    have ha := a.toNat_lt
    have e : ofLE (a :: b) = a.toNat + 256 * ofLE b := rfl
    congr 1
    · apply UInt8.toNat_inj.mp
      simp only [e, Nat.mul_zero, Nat.shiftRight_zero, Nat.toUInt8_eq, UInt8.toNat_ofNat']
      omega
    · rw [← ih]
      conv_lhs => rw [ih]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp, e, Nat.succ_eq_add_one, Nat.mul_add, Nat.add_comm (8 * i), Nat.shiftRight_add]
      congr 2
      rw [Nat.shiftRight_eq_div_pow]; omega

theorem length_littleEndian (k n : ℕ) : (littleEndian k n).length = k := by simp [littleEndian]
theorem use_tagged {u : ℕ} (hu : u < 128) (x : FlashProve.Compiler.Bytes) : use (tagged u x) = u := tagged_eq ▸ use_hInput hu x
theorem unH_tagged {u : ℕ} (hu : u < 128) (x : FlashProve.Compiler.Bytes) : unH (tagged u x) = x := by rw [tagged_eq]; exact unH_hInput hu x

theorem evaluate_bind₀ {α β : Type} (h : Hash) (f : α → DeterministicOracleAlgorithm β) :
    ∀ x : DeterministicOracleAlgorithm α, (x >>= f).evaluate h = (f (x.evaluate h)).evaluate h
  | .done _ => rfl
  | .query i k => evaluate_bind₀ h f (k (h i))

theorem evaluate_mapM₀ {α β : Type} (h : Hash) (f : α → DeterministicOracleAlgorithm β) (l : List α) :
    (l.mapM f).evaluate h = l.map fun a => (f a).evaluate h := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, evaluate_bind₀, evaluate_bind₀, ih]; rfl

namespace Proof
open MeasureTheory
/-- The digest whose bytes are a piece. -/
def pieceDigest (piece : FlashProve.Compiler.Bytes) : Digest := fun bit => (number piece).testBit bit

theorem digestBytes_pieceDigest {piece : FlashProve.Compiler.Bytes} (length : piece.length = 32) : digestBytes (pieceDigest piece) = piece := by
  have lt := ofLE_lt piece
  rw [length] at lt
  have e : Nat.ofBits (pieceDigest piece) = number piece := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_ofBits]
    by_cases hi : i < 256
    · simp [hi, pieceDigest]
    · have : number piece < 2 ^ i := lt_of_lt_of_le (number_eq ▸ lt) (by
        rw [show (256 : ℕ) ^ 32 = 2 ^ 256 by norm_num]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
      simp [hi, Nat.testBit_lt_two_pow this]
  rw [digestBytes, e, littleEndian_eq, number_eq, ← length, le_ofLE_self]

theorem evaluate_drawString (names : List FlashProve.Compiler.Bytes) (h : Hash) :
    (drawString names).evaluate h = names.map fun name => digestBytes (h (bitsOfBytes (tagged 11 name))) := by
  unfold drawString
  rw [evaluate_mapM₀]; rfl

theorem digestBytes_length (d : Digest) : (digestBytes d).length = 32 := by
  simp [digestBytes, littleEndian]

theorem digestBytes_injective : Function.Injective digestBytes := fun a b e => by
  have lt : ∀ d : Digest, Nat.ofBits d < 256 ^ 32 := fun d => by
    rw [show (256 : ℕ) ^ 32 = 2 ^ 256 by norm_num]; exact Nat.ofBits_lt_two_pow d
  have k := congrArg ofLE e
  rw [digestBytes, digestBytes, littleEndian_eq, ofLE_le, ofLE_le, Nat.mod_eq_of_lt (lt a), Nat.mod_eq_of_lt (lt b)] at k
  funext i
  have := congrArg (Nat.testBit · i) k
  simpa [Nat.testBit_ofBits] using this

theorem pieceDigest_digestBytes (d : Digest) : pieceDigest (digestBytes d) = d :=
  digestBytes_injective (digestBytes_pieceDigest (digestBytes_length d))

theorem measurable_ov_both (xs : Qs) : Measurable fun p : Hash × Hash => Game.ov xs p.1 p.2 :=
  measurable_pi_iff.2 fun x => by
    by_cases m : x ∈ xs
    · simp only [Game.ov, if_pos m]; exact (measurable_pi_apply x).comp measurable_fst
    · simp only [Game.ov, if_neg m]; exact (measurable_pi_apply x).comp measurable_snd

theorem measurable_inner {F : Hash → ℝ≥0∞} (hF : Measurable F) (xs : Qs) : Measurable fun h₀ : Hash => ∫⁻ h, F (Game.ov xs h₀ h) ∂μ :=
  (hF.comp (measurable_ov_both xs)).lintegral_prod_right'

/-- Two independent uniform hash functions, the first used at finitely many inputs and the second elsewhere, make a uniform one. -/
theorem average_ov {F : Hash → ℝ≥0∞} (hF : Measurable F) : ∀ xs : Qs, ∫⁻ h₀, ∫⁻ h, F (Game.ov xs h₀ h) ∂μ ∂μ = ∫⁻ h, F h ∂μ
  | [] => by
    have e : ∀ h₀ h : Hash, Game.ov [] h₀ h = h := fun h₀ h => by funext x; simp [Game.ov]
    simp only [e, lintegral_const, measure_univ, mul_one]
  | x :: xs => by
    by_cases m : x ∈ xs
    · have e : ∀ h₀ h : Hash, Game.ov (x :: xs) h₀ h = Game.ov xs h₀ h := fun h₀ h => by
        funext y; by_cases q : y = x <;> simp [Game.ov, q, m]
      simp only [e]
      exact average_ov hF xs
    · rw [← average_ov hF xs, resample x (measurable_inner hF (x :: xs))]
      simp only [ov_fresh m _ hF]
      exact (lintegral_avg fun d => (measurable_inner hF (x :: xs)).comp (by fun_prop)).symm

end Proof

/-! ## 2. Lazy tables, games, searches -/
namespace AtStart
open Prob HashCore.ZK FlashProve
theorem values_lrun {α : Type} (T : Ans) (a : ROA α) : ProbWithValues T a = pr (lrun a T) := by
  funext E
  rw [pr_eq_expect, expect_lrun]
  unfold ProbWithValues
  exact MeasureTheory.lintegral_congr fun h => pr_eq_expect _ _

theorem answer_eq (T : _root_.VerifiableInference.Table) (x : BitString) : T.answer x = askL T x := by
  unfold _root_.VerifiableInference.Table.answer askL
  cases e : T x with
  | some d =>
    have same : ∀ fresh, T.program (x, fresh) = T := fun fresh => funext fun y => by
      unfold _root_.VerifiableInference.Table.program
      by_cases c : y = x
      · simp [c, e]
      · simp [c]
    simp only [same, Option.getD_some]
    exact PMF.map_const _ _
  | none =>
    refine congrArg (PMF.map · _) (funext fun d => Prod.ext rfl (funext fun y => ?_))
    unfold _root_.VerifiableInference.Table.program
    by_cases c : y = x
    · simp [c, e]
    · simp [c]

theorem lrun_made {α β : Type} (k : α → ROA β) : ∀ (a : ROA α) (T : Ans), lrun (a.bind k) T = (a.answeredBy _root_.VerifiableInference.Table.answer T).bind fun z => lrun (k z.1) z.2
  | .done a, T => (PMF.pure_bind (a, T) fun z => lrun (k z.1) z.2).symm
  | .query x next, T => by
    show (askL T x).bind (fun z => lrun ((next z.1).bind k) z.2) = ((_root_.VerifiableInference.Table.answer T x).bind _).bind _
    rw [PMF.bind_bind, answer_eq]
    exact congrArg _ (funext fun z => lrun_made k (next z.1) z.2)
  | .sample b next, T => by
    show (unif _).bind (fun i => lrun ((next i).bind k) T) = ((PMF.uniformOfFintype _).bind _).bind _
    rw [PMF.bind_bind]
    exact congrArg _ (funext fun i => lrun_made k (next i) T)

end AtStart

section games
open HashCore.ZK
variable {κ S α : Type}
theorem gBind_assoc {β γ : Type} (f : α → G κ S β) (k : β → G κ S γ) :
    ∀ g : G κ S α, (g.bind f).bind k = g.bind fun a => (f a).bind k := by
  intro g
  induction g <;> simp only [G.bind, *]
theorem gBind_done : ∀ g : G κ S α, g.bind .done = g := by
  intro g; induction g <;> simp only [G.bind, *]
end games

section search
open Prob
/-- The chance that one try fails. -/
def failP (b : ℕ) : ℝ≥0∞ := expect (unif Digest) fun d => if passes b (digOfDigest d) then 0 else 1

theorem card_digest256 : Fintype.card Digest = 2 ^ 256 := by
  rw [Fintype.card_congr digEquiv, card_bitVec]

theorem failP_le {b : ℕ} (hb : b ≤ 256) : failP b ≤ ENNReal.ofReal (1 - 1 / 2 ^ b) := by
  have e : failP b = pr (unif Digest) {d | ¬ passes b (digOfDigest d) = true} := by
    rw [pr_eq_expect, failP]
    exact expect_congr _ fun d => by by_cases h : passes b (digOfDigest d) = true <;> simp [h]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hb
  have lt : ∀ i < 2 ^ r, i * 2 ^ b < 2 ^ 256 := fun i hi => by
    rw [hr, pow_add, mul_comm]; exact Nat.mul_lt_mul_of_pos_left hi (by positivity)
  let f : ℕ → Digest := fun i => digestOfDig (BitVec.ofNat 256 (i * 2 ^ b))
  have c : ((Finset.range (2 ^ r)).image f).card = 2 ^ r := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj q
    have q' := congrArg BitVec.toNat (digestOfDig_injective q)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt i (by simpa using hi)),
      Nat.mod_eq_of_lt (lt j (by simpa using hj))] at q'
    exact Nat.eq_of_mul_eq_mul_right (by positivity) q'
  have k := cnt_add_card_le (P := fun d : Digest => ¬ passes b (digOfDigest d) = true) (S := (Finset.range (2 ^ r)).image f)
    fun d hd => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
      rw [not_not, digOfDigest_digestOfDig, HashCore.passes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt i (by simpa using hi))]
      simp
  rw [c, card_digest256] at k
  rw [e]
  refine (pr_unif_le_of_cnt_le (k := 2 ^ 256 - 2 ^ r) (Nat.le_sub_of_add_le k)).trans (le_of_eq ?_)
  have le : 2 ^ r ≤ 2 ^ 256 := Nat.pow_le_pow_right two_pos (by omega)
  rw [card_digest256, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by positivity),
    Nat.cast_sub le, hr]
  congr 1
  push_cast
  rw [pow_add]
  field_simp

/-- What a search may miss with. -/
def missP : ℝ≥0∞ := 1 / 2 ^ 369

/-- **The product over the tries.** -/
theorem failP_pow {b : ℕ} (hb : b ≤ 256) : failP b ^ workCap b ≤ missP := by
  have p : (0 : ℝ) < 2 ^ b := by positivity
  have nn : (0 : ℝ) ≤ 1 - 1 / 2 ^ b := by
    rw [sub_nonneg, div_le_one p]; exact one_le_pow₀ (by norm_num)
  have h1 : (1 - 1 / 2 ^ b : ℝ) ≤ Real.exp (-(1 / 2 ^ b)) := by
    have := Real.add_one_le_exp (-(1 / 2 ^ b : ℝ)); linarith
  have h2 : (1 - 1 / 2 ^ b : ℝ) ^ workCap b ≤ Real.exp (-256) := by
    refine (pow_le_pow_left₀ nn h1 _).trans ((le_of_eq ?_).trans (Real.exp_le_exp.2 (by norm_num : (-512 : ℝ) ≤ -256)))
    rw [← Real.exp_nat_mul, HashCore.workCap]
    congr 1
    push_cast
    rw [pow_add]
    field_simp
    norm_num
  have h3 : Real.exp (-256) ≤ 1 / 2 ^ 369 := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have e : Real.exp 256 = Real.exp 1 ^ 256 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) (show (2718 / 1000 : ℝ) ≤ Real.exp 1 by
      have := Real.exp_one_gt_d9; linarith) 256)
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast (by decide +kernel : 2 ^ 369 * 1000 ^ 256 ≤ 2718 ^ 256)
  refine (pow_le_pow_left₀ (zero_le) (failP_le hb) _).trans ?_
  rw [← ENNReal.ofReal_pow nn, missP]
  refine (ENNReal.ofReal_le_ofReal (h2.trans h3)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  simp

end search
end HashCore.Hide.Twin2

/-! ## 3. The same names where the twin's other pages stand -/
namespace FlashProve.Compiler.Twin2
export HashCore.Hide.Twin2 (littleEndian_eq number_eq tagged_eq digestBytes_eq le_ofLE_self length_littleEndian use_tagged unH_tagged gBind_assoc gBind_done)
namespace Proof
export HashCore.Hide.Twin2.Proof (pieceDigest digestBytes_pieceDigest evaluate_drawString digestBytes_length digestBytes_injective pieceDigest_digestBytes average_ov)
end Proof
namespace AtStart
export HashCore.Hide.Twin2.AtStart (values_lrun answer_eq lrun_made)
end AtStart
end FlashProve.Compiler.Twin2
