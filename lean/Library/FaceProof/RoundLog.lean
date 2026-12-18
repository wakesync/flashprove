-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundLog.lean: a committer's queries as a preimage function, and the law of the public random string.
-/
import FaceProof.RoundAsks

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

open MeasureTheory

theorem exists_bytes : ∀ (k : ℕ) (l : BitString), l.length = 8 * k → ∃ b, l = bitsOfBytes b
  | 0, l, e => ⟨[], List.length_eq_zero_iff.1 e⟩
  | k + 1, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l, e => by
    have one : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : Bool, [a0, a1, a2, a3, a4, a5, a6, a7] =
        (List.range 8).map (byteOfBits [a0, a1, a2, a3, a4, a5, a6, a7]).toNat.testBit := by decide +kernel
    obtain ⟨b, rfl⟩ := exists_bytes k l (by simp only [List.length_cons] at e; omega)
    exact ⟨byteOfBits [a0, a1, a2, a3, a4, a5, a6, a7] :: b, congrArg (· ++ bitsOfBytes b) (one a0 a1 a2 a3 a4 a5 a6 a7)⟩
  | k + 1, [], e | k + 1, [_], e | k + 1, [_, _], e | k + 1, [_, _, _], e | k + 1, [_, _, _, _], e
  | k + 1, [_, _, _, _, _], e | k + 1, [_, _, _, _, _, _], e | k + 1, [_, _, _, _, _, _, _], e => by
    simp only [List.length_cons, List.length_nil] at e; omega

theorem whole_iff (x : BitString) : bitsOfBytes (bytesOfBits x) = x ↔ 8 ∣ x.length :=
  ⟨fun e => ⟨_, by rw [← e, length_bitsOfBytes]⟩, fun ⟨k, e⟩ => by
    obtain ⟨b, rfl⟩ := exists_bytes k x e
    rw [bytesOfBits_bitsOfBytes]⟩

theorem getD_bits : ∀ (b : Bytes) (i : ℕ) (hi : i < b.length) (j : ℕ), j < 8 →
    (bitsOfBytes b).getD (8 * i + j) false = b[i].toNat.testBit j
  | a :: b, 0, _, j, hj => by
    have e : bitsOfBytes (a :: b) = (List.range 8).map a.toNat.testBit ++ bitsOfBytes b := rfl
    rw [e, List.getD_append _ _ _ _ (by simpa using hj)]
    simp [hj]
  | a :: b, i + 1, hi, j, hj => by
    have e : bitsOfBytes (a :: b) = (List.range 8).map a.toNat.testBit ++ bitsOfBytes b := rfl
    rw [e, List.getD_append_right _ _ _ _ (by simp; omega), List.length_map, List.length_range,
      show 8 * (i + 1) + j - 8 = 8 * i + j by omega, getD_bits b i (by simpa using hi) j hj]
    rfl

theorem read_bits (b : Bytes) : ((List.range ((bitsOfBytes b).length / 8)).map fun i =>
    (Nat.ofBits fun j : Fin 8 => (bitsOfBytes b).getD (8 * i + j) false).toUInt8) = b := by
  rw [length_bitsOfBytes, Nat.mul_div_cancel_left _ (by omega)]
  refine List.ext_getElem (by simp) fun i _ hi => ?_
  rw [List.getElem_map, List.getElem_range, funext fun j : Fin 8 => getD_bits b i hi j j.2, Nat.ofBits_testBit,
    Nat.mod_eq_of_lt b[i].toNat_lt]
  simp

theorem ofBits_digest (d : Digest) : Nat.ofBits d = (digOfDigest d).toNat := by
  rw [ofBits_eq, digOfDigest, BitVec.toNat_cast]

theorem preimage_snoc (l : QueryLog) (x : BitString) (d : Digest) (r : Dig) : preimage (l ++ [(x, d)]) r.toNat = (preimage l r.toNat).or
    (if bitsOfBytes (bytesOfBits x) = x ∧ digOfDigest d = r ∧ (l.lookup x).getD d = d then some (bytesOfBits x) else none) := by
  unfold preimage
  rw [List.find?_append, Option.map_or]
  congr 1
  · refine congrArg _ (List.find?_congr fun e m => ?_)
    obtain ⟨a, found⟩ : ∃ a, l.lookup e.1 = some a :=
      Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨e, m, by simp⟩)
    simp only [List.lookup_append, found, Option.some_or]
  rw [List.find?_singleton]
  have last : (l ++ [(x, d)]).lookup x = some d ↔ (l.lookup x).getD d = d := by
    rw [List.lookup_append]; cases l.lookup x <;> simp
  simp only [decide_eq_true_eq, ofBits_digest, BitVec.toNat_inj, ← whole_iff, last]
  split
  · next z =>
    rw [Option.map_some]
    refine congrArg some ?_
    have := read_bits (bytesOfBits x)
    rwa [z.1] at this
  · rfl

theorem lookup_mkLog {x : BitString} (whole : bitsOfBytes (bytesOfBits x) = x) : ∀ L : QueryLog,
    (L.reverse.lookup x = none → ¬ Asked (mkLog L) (bytesOfBits x)) ∧
    ∀ a, L.reverse.lookup x = some a → (bytesOfBits x, digOfDigest a) ∈ mkLog L
  | [] => ⟨fun _ ⟨_, m⟩ => (nomatch m), fun _ e => (nomatch e)⟩
  | (y, d) :: L => by
    obtain ⟨none', some'⟩ := lookup_mkLog whole L
    have sub : mkLog L ⊆ mkLog ((y, d) :: L) := by
      rw [mkLog]; split
      · unfold push; split
        · exact List.Subset.refl _
        · exact List.subset_cons_self _ _
      · exact List.Subset.refl _
    rw [List.reverse_cons, List.lookup_append]
    cases found : L.reverse.lookup x with
    | some a => exact ⟨fun e => (nomatch e), fun b e => sub (some' b (found.trans (by simpa using e)))⟩
    | none =>
      by_cases same : x = y
      · subst same
        refine ⟨fun e => by simp at e, fun b e => ?_⟩
        obtain rfl : d = b := by simpa using e
        rw [mkLog, if_pos whole, push, if_neg (none' found)]
        exact List.mem_cons_self
      · refine ⟨fun _ ⟨b, m⟩ => ?_, fun b e => by simp [List.lookup, beq_false_of_ne same] at e⟩
        rw [mkLog] at m
        split at m
        · next wholeY =>
          unfold push at m
          split at m
          · exact none' found ⟨b, m⟩
          · rcases List.mem_cons.1 m with e | m
            · exact same (whole.symm.trans ((congrArg bitsOfBytes (Prod.mk.inj e).1).trans wholeY))
            · exact none' found ⟨b, m⟩
        · exact none' found ⟨b, m⟩

theorem preimage_mkLog (r : Dig) : ∀ L : QueryLog, preimage L.reverse r.toNat = pre r (mkLog L)
  | [] => rfl
  | (x, d) :: L => by
    rw [List.reverse_cons, preimage_snoc, preimage_mkLog r L, mkLog]
    by_cases whole : bitsOfBytes (bytesOfBits x) = x
    · obtain ⟨none', some'⟩ := lookup_mkLog whole L
      rw [if_pos whole, push]
      cases found : L.reverse.lookup x with
      | none => rw [if_neg (none' found), pre]; simp only [whole, true_and, Option.getD_none, and_true]
      | some a =>
        rw [if_pos (show Asked (mkLog L) (bytesOfBits x) from ⟨_, some' a found⟩)]
        split
        · next z =>
          obtain rfl : a = d := z.2.2
          obtain ⟨y, q⟩ := Option.ne_none_iff_exists'.1 (pre_ne_none (z.2.1 ▸ some' a found))
          rw [q]; rfl
        · exact Option.or_none
    · rw [if_neg whole, if_neg fun z => whole z.1]
      exact Option.or_none

theorem preimage_eq_all (log : QueryLog) : preimage log = preAt (mkLog log.reverse) := by
  funext n
  unfold preAt
  split
  · next z => rw [← preimage_mkLog, List.reverse_reverse, BitVec.toNat_ofNat, Nat.mod_eq_of_lt z]
  · next z =>
    unfold preimage
    rw [List.find?_eq_none.2, Option.map_none]
    intro e _ q
    simp only [decide_eq_true_eq] at q
    exact z (q.2.1 ▸ Nat.ofBits_lt_two_pow _)

theorem preimage_logOf (h : Hash) (xs : Qs) : preimage (xs.map fun x => (x, h x)).reverse = preAt (logOf h xs) := by
  rw [preimage_eq_all, List.reverse_reverse, logOf]

theorem lintegral_pieces {pieces : List Bytes} (few : ∀ piece ∈ pieces, piece.length ≤ 62) (event : List Bytes → Prop) :
    ∫⁻ h, (if event (pieces.map fun piece => (short (fn h) (tagged 11 piece)).bytes) then 1 else 0) ∂μ = chance pieces event := by
  have sh : ∀ p : {name // name ∈ pieces}, (tagged 11 p.1).length ≤ 64 := fun p => by
    have := few p.1 p.2
    have := length_hInput 11 p.1
    rw [tagged_eq]; omega
  let ι : {name // name ∈ pieces} → Game.Sh := fun p => ⟨tagged 11 p.1, sh p⟩
  have inj : Function.Injective ι := fun p q e => Subtype.ext (by
    have := congrArg (fun y : Game.Sh => unH y.1) e
    simpa only [ι, tagged_eq, unH_hInput (show 11 < 128 by omega)] using this)
  let G : ({name // name ∈ pieces} → Dig) → ℝ≥0∞ := fun a => if event (pieces.attach.map fun p => (a p).bytes) then 1 else 0
  have e1 : ∀ h : Hash, (if event (pieces.map fun piece => (short (fn h) (tagged 11 piece)).bytes) then (1 : ℝ≥0∞) else 0) =
      (fun a : Game.Sh → Dig => G fun i => a (ι i)) fun y => fn h y.1 := fun h => by
    have : (pieces.map fun piece => (short (fn h) (tagged 11 piece)).bytes) =
        pieces.attach.map fun p => (fn h (tagged 11 p.1)).bytes := by
      conv_lhs => rw [← List.attach_map_subtype_val pieces, List.map_map]
      exact List.map_congr_left fun p _ => congrArg Dig.bytes (short_eq (sh p))
    rw [this]
  simp only [e1]
  rw [lintegral_short fun a => G fun i => a (ι i), avg_marginal ι inj G, chance]
  refine Eq.trans ?_ (@prob_uniform _ (_) (_) _).symm
  have key : ∀ (i : Fintype ({name // name ∈ pieces} → Digest)) (j : Fintype ({name // name ∈ pieces} → Dig)) F,
      (∀ v, G (fun p => digOfDigest (v p)) = F v) → @avg _ j G = @avg _ i F := fun i j F e =>
    (@avg_equiv _ _ i j (Equiv.arrowCongr (Equiv.refl _) digEquiv) G).symm.trans (congrArg (@avg _ i) (funext e))
  refine key _ _ _ fun v => ?_
  simp only [G, Set.mem_setOf_eq, digestBytes_eq]

end FlashProve.Compiler
