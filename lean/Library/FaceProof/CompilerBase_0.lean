-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/CompilerBase.lean: the compiler's monads evaluated at a hash function, and its bytes.
-/
import Face.CompilerProver
import HashCore.Code
import HashCore.Md.Noise
import VerifiableInference.SoundnessBindingAndZeroKnowledgeVariants
import HashCoreProof.Complete.Bridge

set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference HashCore

variable {α β : Type} (h : Hash)

local notation "Alg" => DeterministicOracleAlgorithm

@[simp] theorem evaluate_pure (a : α) : (pure a : Alg α).evaluate h = a := rfl

@[simp] theorem evaluate_bind (x : Alg α) (f : α → Alg β) : (x >>= f).evaluate h = (f (x.evaluate h)).evaluate h := by
  show (x.bind f).evaluate h = _
  induction x with
  | done a => rfl
  | query i k ih => exact ih _

instance : LawfulMonad DeterministicOracleAlgorithm := LawfulMonad.mk' _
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

@[simp] theorem evaluate_map (f : α → β) (x : Alg α) : (f <$> x).evaluate h = f (x.evaluate h) := by
  rw [map_eq_pure_bind, evaluate_bind]; rfl

@[simp] theorem evaluate_mapM (f : α → Alg β) (l : List α) : (l.mapM f).evaluate h = l.map fun a => (f a).evaluate h := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons]; simp only [evaluate_bind, evaluate_pure, ih, List.map_cons]

/-- A check under a hash function. -/
def Check.at (c : Check α) : Option α := DeterministicOracleAlgorithm.evaluate h (OptionT.run c)
/-- A reading of a file under a hash function. -/
def Reading.at (r : Reading α) (file : Bytes) : Option (α × Bytes) := Check.at h (StateT.run r file)

@[simp] theorem Check.at_pure (a : α) : Check.at h (pure a) = some a := rfl
@[simp] theorem Check.at_failure : Check.at h (failure : Check α) = none := rfl
@[simp] theorem Check.at_bind (x : Check α) (f : α → Check β) :
    Check.at h (x >>= f) = (Check.at h x).bind fun a => Check.at h (f a) := by
  unfold Check.at
  show DeterministicOracleAlgorithm.evaluate h (OptionT.run x >>= _) = _
  rw [evaluate_bind]
  cases DeterministicOracleAlgorithm.evaluate h (OptionT.run x) <;> rfl
@[simp] theorem Check.at_monadLift (x : Alg α) : Check.at h (monadLift x) = some (x.evaluate h) := by
  show DeterministicOracleAlgorithm.evaluate h (x >>= _) = _
  rw [evaluate_bind]; rfl
@[simp] theorem Check.at_liftM (x : Alg α) : Check.at h (liftM x) = some (x.evaluate h) := Check.at_monadLift h x
@[simp] theorem Check.at_guard (p : Prop) [Decidable p] : Check.at h (guard p) = if p then some () else none := by
  unfold guard; split <;> rfl
theorem Check.at_mapM (f : α → Check β) (l : List α) : Check.at h (l.mapM f) = l.mapM fun a => Check.at h (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, List.mapM_cons]; simp only [Check.at_bind, Check.at_pure, ih]; rfl

variable (file : Bytes)

@[simp] theorem Reading.at_pure (a : α) : Reading.at h (pure a) file = some (a, file) := rfl
@[simp] theorem Reading.at_failure : Reading.at h (failure : Reading α) file = none := rfl
@[simp] theorem Reading.at_bind (x : Reading α) (f : α → Reading β) :
    Reading.at h (x >>= f) file = (Reading.at h x file).bind fun r => Reading.at h (f r.1) r.2 :=
  Check.at_bind h (StateT.run x file) _
@[simp] theorem Reading.at_monadLift (x : Alg α) : Reading.at h (monadLift x) file = some (x.evaluate h, file) := by
  show Check.at h (monadLift x >>= fun a => pure (a, file)) = _
  rw [Check.at_bind, Check.at_monadLift]; rfl
@[simp] theorem Reading.at_liftM (x : Alg α) : Reading.at h (liftM x) file = some (x.evaluate h, file) :=
  Reading.at_monadLift h file x
@[simp] theorem Reading.at_guard (p : Prop) [Decidable p] : Reading.at h (guard p) file = if p then some ((), file) else none := by
  unfold guard; split <;> rfl
@[simp] theorem Reading.at_read (n : ℕ) :
    Reading.at h (read n) file = if n ≤ file.length then some (file.take n, file.drop n) else none := by
  show Check.at h (if n ≤ file.length then _ else _) = _
  split <;> rfl
@[simp] theorem Reading.at_ite (p : Prop) [Decidable p] (x y : Reading α) :
    Reading.at h (if p then x else y) file = if p then Reading.at h x file else Reading.at h y file := by
  split <;> rfl
/-- A map whose steps read nothing and never reject. -/
theorem Reading.at_mapM_of (f : α → Reading β) (g : α → β) (hf : ∀ a file, Reading.at h (f a) file = some (g a, file))
    (l : List α) : Reading.at h (l.mapM f) file = some (l.map g, file) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons]; simp only [Reading.at_bind, hf, ih, Option.bind_some, Reading.at_pure, List.map_cons]

/-- The result of a reading that left no byte. -/
def finished (r : Option (α × Bytes)) : Option α := r.bind fun r => if r.2 = [] then some r.1 else none

@[simp] theorem Reading.at_whole (r : Reading α) : Check.at h (Reading.whole file r) = finished (Reading.at h r file) := by
  unfold Reading.whole finished Reading.at
  rw [Check.at_bind]
  congr 1; funext r
  simp only [Check.at_bind, Check.at_guard, Check.at_pure]
  split <;> rfl

/-! ## Bytes -/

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

@[simp] theorem evaluate_digestOf (x : Bytes) : (digestOf x).evaluate h = h (bitsOfBytes x) := rfl
@[simp] theorem evaluate_hash (x : Bytes) : (hash x).evaluate h = (bytesHash h x).bytes := digestBytes_eq _
theorem hash_eq (x : Bytes) : hash x = .query (bitsOfBytes x) fun d => .done (digOfDigest d).bytes := by
  simp only [← digestBytes_eq]; rfl

theorem le_ofLE_self : ∀ b : Bytes, le b.length (ofLE b) = b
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

theorem ofLE_lt : ∀ b : Bytes, ofLE b < 256 ^ b.length
  | [] => Nat.one_pos
  | a :: b => by
    have ih := ofLE_lt b
    have ha := a.toNat_lt
    show a.toNat + 256 * ofLE b < _
    rw [List.length_cons, Nat.pow_succ]; omega

theorem bytes_ofBytes {b : Bytes} (hb : b.length = 32) : (Dig.ofBytes b).bytes = b := by
  have := ofLE_lt b
  rw [hb] at this
  unfold Dig.ofBytes Dig.bytes
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_eq this (by norm_num)), ← hb, le_ofLE_self]

theorem zero_bytes : littleEndian 32 0 = (0 : Dig).bytes := rfl

end FlashProve.Compiler
