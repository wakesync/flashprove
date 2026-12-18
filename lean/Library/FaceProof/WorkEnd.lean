-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/WorkEnd.lean: endRule is the hash function but for 2^-250, and under it every search of 1 to 32 bits finds a number under 2^(b+9).
-/
import Face.WorkEnd
import FaceProof.Through
import FaceProof.CompilerBase_0
import HashCoreProof.FS.Main
import HashCoreProof.FS.WorkTest
import HashCoreProof.Long.Chain.Score

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
open MeasureTheory

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

/-- The test of c at the state d (use 44). -/
def testIn (d : Dig) (c : ℕ) : HashCore.Bytes := hInput 44 (d.bytes ++ le 8 c)
/-- No number below n passes b bits at d. -/
def NoneBelow (f : Fn) (b n : ℕ) (d : Dig) : Prop := ∀ c < n, (f (testIn d c)).toNat % 2 ^ b ≠ 0
/-- Every search of 1 to 32 bits finds a number under 2^(b+9). -/
def Finds (f : Fn) : Prop := ∀ b, 1 ≤ b → b ≤ 32 → ∀ d, ¬ NoneBelow f b (2 ^ (b + 9)) d

theorem nonePasses_iff (h : Hash) (b : ℕ) (d : Dig) : ∀ n c, (nonePasses b d.bytes n c).evaluate h = true ↔
    ∀ i < n, (fn h (testIn d (c + i))).toNat % 2 ^ b ≠ 0
  | 0, _ => by simp [nonePasses, pure, DeterministicOracleAlgorithm.evaluate]
  | n + 1, c => by
    have e : number ((hash (tagged 44 (d.bytes ++ littleEndian 8 c))).evaluate h) = (fn h (testIn d c)).toNat := by
      rw [evaluate_hash]; rw [number_eq, Dig.bytes, ofLE_le]; exact Nat.mod_eq_of_lt (by simpa using BitVec.isLt _)
    rw [nonePasses, evaluate_bind, e]
    split
    · next q => exact ⟨nofun, fun a => absurd q (a 0 (Nat.succ_pos _))⟩
    · next q =>
      rw [nonePasses_iff h b d n (c + 1)]
      refine ⟨fun a i hi => ?_, fun a i hi => by have := a (i + 1) (by omega); rwa [show c + (i + 1) = c + 1 + i by omega] at this⟩
      cases i with
      | zero => exact q
      | succ i => have := a i (by omega); rwa [show c + 1 + i = c + (i + 1) by omega] at this

theorem length_stateOf (x : BitString) : (stateOf x).length = 32 := by simp [stateOf]
theorem bits_getD : ∀ (s : HashCore.Bytes) (i : ℕ) (j : Fin 8), (bitsOf s).getD (8 * i + j) false = (s.getD i 0).toNat.testBit j
  | [], i, j => by simp [bitsOf]
  | a :: s, 0, j => by
    rw [bitsOf, List.flatMap_cons, List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]; simp
  | a :: s, i + 1, j => by
    rw [bitsOf, List.flatMap_cons, List.getD_append_right _ _ _ _ (by simp; omega), List.getD_cons_succ, ← bits_getD s i j]
    congr 1; simp; omega
theorem stateOf_bits (s r : HashCore.Bytes) (hs : s.length = 32) : stateOf (bitsOf (s ++ r)) = s := by
  refine List.ext_getElem (by rw [length_stateOf, hs]) fun i h1 h2 => ?_
  simp only [stateOf, List.getElem_map, List.getElem_range, bits_getD, Nat.ofBits_testBit]
  rw [List.getD_append _ _ _ _ h2, List.getD_eq_getElem _ _ h2, Nat.mod_eq_of_lt (UInt8.toNat_lt _)]; simp

theorem on_cases (h : Hash) (x : BitString) : endRule.on h x = h x ∨
    ∃ b d, 1 ≤ b ∧ b ≤ 32 ∧ NoneBelow (fn h) b (lastNumber b) d ∧ endRule.on h x = fun _ => false := by
  unfold HashRule.on endRule
  split
  · exact .inl rfl
  · next b e =>
    have m := List.mem_range'_1.1 (List.mem_of_find?_eq_some e)
    have s : stateOf x = (Dig.ofBytes (stateOf x)).bytes := (bytes_ofBytes (length_stateOf x)).symm
    rw [evaluate_bind]
    split
    · next q =>
      rw [s, nonePasses_iff] at q
      exact .inr ⟨b, _, m.1, by omega, by simpa [NoneBelow] using q, rfl⟩
    · exact .inl rfl

theorem on_last (h : Hash) {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 32) (d : Dig) (q : NoneBelow (fn h) b (lastNumber b) d) :
    endRule.on h (bitsOfBytes (testIn d (lastNumber b))) = fun _ => false := by
  have st : stateOf (bitsOfBytes (testIn d (lastNumber b))) = d.bytes := by
    obtain ⟨t, a, -⟩ := hInput_eq 44 (d.bytes ++ le 8 (lastNumber b))
    rw [testIn, a, List.append_assoc]; exact stateOf_bits _ _ (Dig.length_bytes d)
  have lt : ∀ k ≤ 32, lastNumber k < 256 ^ 8 := fun k hk => by
    have : 2 ^ (k + 9) ≤ 2 ^ 41 := Nat.pow_le_pow_right two_pos (by omega)
    unfold lastNumber; omega
  unfold HashRule.on endRule
  rw [st]
  split
  · next e => exact absurd (decide_eq_true rfl) (List.find?_eq_none.1 e b (List.mem_range'_1.2 ⟨h1, by omega⟩))
  · next k e =>
    have m := List.mem_range'_1.1 (List.mem_of_find?_eq_some e)
    have e0 := List.find?_some e
    have e1 := of_decide_eq_true e0
    have e2 : hInput 44 (d.bytes ++ le 8 (lastNumber b)) = hInput 44 (d.bytes ++ le 8 (lastNumber k)) := bitsOfBytes_injective e1
    have eq := le_inj (lt b h2) (lt k (by omega)) (List.append_cancel_left (hInput_inj (by simp [length_le]) e2))
    have : k = b := by
      have p1 : 0 < 2 ^ (b + 9) := by positivity
      have p2 : 0 < 2 ^ (k + 9) := by positivity
      have : 2 ^ (k + 9) = 2 ^ (b + 9) := by unfold lastNumber at eq; omega
      have := Nat.pow_right_injective (le_refl 2) this
      omega
    subst this
    rw [evaluate_bind, if_pos ((nonePasses_iff ..).2 (by simpa [NoneBelow] using q))]; rfl

/-- **Under the rule no search misses.** -/
theorem finds_on (h : Hash) : Finds (fn (endRule.on h)) := fun b h1 h2 d q => by
  have z : digOfDigest (fun _ => false) = 0 := by decide +kernel
  have lt : lastNumber b < 2 ^ (b + 9) := Nat.sub_lt (by positivity) one_pos
  refine q _ lt ?_
  rw [fn, on_last h h1 h2 d fun c hc => ?_, z]; · simp
  have := q c (hc.trans lt)
  rcases on_cases h (bitsOfBytes (testIn d c)) with e | ⟨_, _, _, _, _, e⟩
  · rwa [fn, e] at this
  · rw [fn, e, z] at this; simp at this

theorem none_ch {b : ℕ} (h1 : 1 ≤ b) (hb : b ≤ 32) (d : Dig) : Ch Set.univ {g | NoneBelow g b (lastNumber b) d} (1 / 2 ^ 511) := by
  have p : 2 ≤ 2 ^ b := by calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ b := Nat.pow_le_pow_right two_pos h1
  have u : 2 ^ b ≤ 2 ^ 32 := Nat.pow_le_pow_right two_pos hb
  have lt : ∀ i : Fin (2 ^ b * 511), i.1 < lastNumber b ∧ i.1 < 2 ^ 64 := fun i => by
    have := i.2; simp only [lastNumber, pow_add]; omega
  have cT : Fintype.card Dig ≤ 2 ^ b * (Finset.univ.filter fun d : Dig => d.toNat % 2 ^ b = 0).card := by
    rw [← Fintype.card_subtype, card_low (n := 256) (by omega), card_bitVec, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have af := Chain.all_fail _ cT 511
  refine (((Ch.cells (fun i : Fin (2 ^ b * 511) => testIn d i)
    (fun i j q => Fin.ext (le_inj (by norm_num; exact (lt i).2) (by norm_num; exact (lt j).2) (List.append_cancel_left (hInput_inj (by simp [length_le]) q))))
    (fun i => (length_hInput _ _).trans (by simp [Dig.length_bytes, length_le]))
    {D | ∀ i, D i ∉ Finset.univ.filter fun d : Dig => d.toNat % 2 ^ b = 0}).le (by convert! af)).mono (Set.subset_univ _)).sub fun g m i q => ?_
  exact m i (lt i).1 (Finset.mem_filter.1 q).2

theorem ch_all {ι : Type} [Fintype ι] {F : ι → Set Fn} {p : ℝ≥0∞} (h : ∀ i, Ch Set.univ (F i) p) :
    Ch Set.univ {g | ∃ i, g ∈ F i} (Fintype.card ι * p) :=
  ((Ch.list (F := F) (b := fun _ => p) Finset.univ.toList fun i _ => h i).le (by simp)).sub fun g ⟨i, m⟩ => ⟨i, by simp, m⟩

/-- **The rule is the hash function but for 2^-250.** -/
theorem endRule_rare : endRule.Rare (1 / 2 ^ 250) := by
  let E : Set Fn := {g | ∃ b ∈ List.range' 1 32, g ∈ {g | ∃ d, g ∈ {g | NoneBelow g b (lastNumber b) d}}}
  have one : ∀ b ∈ List.range' 1 32, Ch Set.univ {g | ∃ d, g ∈ {g | NoneBelow g b (lastNumber b) d}} (1 / 2 ^ 255) := fun b m =>
    have m := List.mem_range'_1.1 m
    (ch_all fun d => none_ch m.1 (by omega) d).le (by
      rw [card_bitVec, Nat.cast_pow, Nat.cast_ofNat, show (511 : ℕ) = 256 + 255 from rfl, pow_add]
      generalize hq : (2 : ℝ≥0∞) ^ 256 = q
      have q0 : q ≠ 0 := hq ▸ by simp
      have qt : q ≠ ⊤ := hq ▸ by simp
      rw [one_div, one_div, ENNReal.mul_inv (.inl q0) (.inl qt), ← mul_assoc, ENNReal.mul_inv_cancel q0 qt, one_mul])
  have all := (Ch.list (b := fun _ => 1 / 2 ^ 255) _ one).le (B' := 1 / 2 ^ 250) (by
    simp only [List.map_const', List.sum_replicate, List.length_range', nsmul_eq_mul]
    rw [show (2 : ℝ≥0∞) ^ 255 = 32 * 2 ^ 250 by norm_num, mul_one_div, Nat.cast_ofNat, ← mul_one (32 : ℝ≥0∞), mul_assoc, one_mul,
      ENNReal.mul_div_mul_left _ _ (by simp) (by simp)])
  have g := Ch.given (xs := []) (E := E) (by convert all using 1; simp) default
  have nil : ∀ h₀ h, ov [] h₀ h = h := fun _ _ => funext fun _ => by simp [ov]
  simp only [nil] at g
  have mT : Measurable fun h : Hash => if short (fn h) ∈ E then (1 : ℝ≥0∞) else 0 :=
    measurable_of_local (Set.finite_range fun y : Sh => bitsOfBytes y.1) fun a b e => by rw [short_congr fun y => e _ ⟨y, rfl⟩]
  have eq : {h : Hash | short (fn h) ∈ E} = (fun h : Hash => if short (fn h) ∈ E then (1 : ℝ≥0∞) else 0) ⁻¹' {1} := by ext h; simp
  have ms : MeasurableSet {h : Hash | short (fn h) ∈ E} := eq ▸ mT (measurableSet_singleton 1)
  refine ⟨_, ms, le_trans (le_of_eq ?_) g, fun h off => funext fun x => (on_cases h x).resolve_right fun ⟨b, d, h1, h2, q, _⟩ =>
    off ⟨b, List.mem_range'_1.2 ⟨h1, by omega⟩, d, fun c hc => ?_⟩⟩
  · rw [← lintegral_indicator_one ms]; exact lintegral_congr fun h => by simp [Set.indicator_apply]
  · rw [short_eq (y := testIn d c) ((length_hInput _ _).trans (by simp [Dig.length_bytes, length_le]))]; exact q c hc

end FlashProve.Compiler
