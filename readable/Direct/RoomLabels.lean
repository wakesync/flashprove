-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Labels with other numbers differ. -/
import Top.Room
import KL.IndexPlain
import KL.AnyTie
namespace Readable
open KL KL.Klv KL.Bridge List FlashProve.Compiler
theorem length_hex (l : List UInt8) : (hex l).length = 2 * l.length := by induction l <;> simp_all [hex]; omega
theorem hex_digit {l y} (m : y ∈ hex l) : y ≠ 59 ∧ y ≠ 32 ∧ y ≠ 70 := by
  have nib : ∀ n < 256, let x := UInt8.ofNat n; ∀ y ∈ [nibble (x >>> 4), nibble (x &&& 15)], y ≠ 59 ∧ y ≠ 32 ∧ y ≠ 70 := by decide +kernel
  obtain ⟨b, _, m⟩ := mem_flatMap.1 m; exact nib b.toNat b.toNat_lt y (by rwa [UInt8.ofNat_toNat])
variable {files files' : ℕ → ByteArray} {n m k : ℕ} {d d' u v : List UInt8} {K K' : Key}
@[simp] theorem length_serial : (serial n).length = 64 := by simp [serial, length_hex, littleEndian]
@[simp] theorem length_freePart : (freePart files n k).length = 64 := by simp [freePart, length_hex]
@[simp] theorem Key.length_digest : (K.digest files d).length = 64 := by
  rw [Key.digest, length_hex, Hash.blake_eq, evaluate_hash, HashCore.Dig.length_bytes]
theorem serial_inj (a : n < 2 ^ 64) (b : m < 2 ^ 64) (e : serial n ++ u = serial m ++ v) : n = m := by
  have := congrArg number (Tie.hex_inj (append_cancel_left (append_inj_left e (length_serial.trans length_serial.symm))))
  rwa [CodeToy.number_littleEndian, CodeToy.number_littleEndian, Nat.mod_eq_of_lt (b := 256 ^ 8) a, Nat.mod_eq_of_lt (b := 256 ^ 8) b] at this
theorem proofNamed_inj (a : n < 2 ^ 64) (b : m < 2 ^ 64) (e : proofNamed files n d = proofNamed files' m d') : n = m :=
  serial_inj a b (by simpa only [proofNamed, append_assoc] using e)
theorem indexNamed_inj (a : n < 2 ^ 64) (b : m < 2 ^ 64) (e : indexNamed files n d = indexNamed files' m d') : n = m :=
  serial_inj a b (by simpa only [indexNamed, append_assoc] using e)
theorem digest_ne : K.digest files d ++ u ≠ proofNamed files' n d' := fun e => by
  have l := K.length_digest (files := files) (d := d); have h {y} (m : y ∈ K.digest files d) := (hex_digit m).2.2
  generalize K.digest files d = x at *; cases x; exacts [(nomatch l), h (.head _) (cons.inj e).1]
theorem around_named : let f := indexNamed files n (K.digest files d); around f = (serial n ++ K.digest files d, []) ∧ namesOnce f := by
  have a : ∀ y ∈ serial n ++ K.digest files d, y ≠ 59 := by
    simp only [serial, forall_mem_append]; exact ⟨⟨fun y m => eq_of_mem_replicate m ▸ by decide, fun _ m => (hex_digit m).1⟩, fun _ m => (hex_digit m).1⟩
  have b y (m : y ∈ freePart files n 1) := hex_digit m; have l := @length_freePart files n 1
  have s : "; indexed as ".toUTF8.toList = 59 :: " indexed as ".toUTF8.toList := by decide +kernel
  have one (c : UInt8) (l : List UInt8) (k : ∀ y ∈ l, y ≠ c) : l.splitOn c = [l] := splitOnP_eq_singleton (by simpa using k)
  unfold indexNamed; rw [s, append_assoc, cons_append]; generalize serial n ++ _ = x, freePart files n 1 = y at *
  have r : around (x ++ 59 :: (" indexed as ".toUTF8.toList ++ y)) = (x, []) := by
    rw [around, takeWhile_append_of_pos (by simpa using a), dropWhile_append_of_pos (by simpa using a)]; rw [indexedAs]; simp [l]
  have : (x ++ 59 :: (" indexed as ".toUTF8.toList ++ y)).splitOn 59 = [x, " indexed as ".toUTF8.toList ++ y] := by
    rw [← one 59 (_ ++ y) (forall_mem_append.2 ⟨by decide +kernel, fun y m => (b y m).1⟩)]
    exact splitOnP_first (by simpa using a) _ rfl _
  refine ⟨r, decide_eq_true ⟨?_, by rw [r]; rfl⟩⟩
  simp only [reindexed, r, indexNames, this, getD_cons_succ, getD_cons_zero, prefix_append, if_true, append_nil]
  rw [drop_left' (by rw [indexedAs]; rfl), one _ _ fun y m => (b y m).2.1]; rfl
namespace Room
variable (r : Room) (g : Bool)
def number : ℕ := bif g then r.safeguard else r.inputs.modelFile
def file : ℕ := bif g then r.inputs.guardFile else r.inputs.modelFile
/-- **The test on a key's numbers.** -/
def Apart : Bool := (∀ n ∈ r.safeguard :: r.circuits, n < 2 ^ 64) ∧ r.circuits.Nodup
variable {r g} {r' : Room} {g' : Bool}
attribute [local irreducible] Key.digest proofNamed indexNamed
theorem proofLabel_eq : (r.labels files K).proofLabel g = proofNamed files (r.number g) ((K.side g).alone.digest files) := by cases g <;> rfl
theorem indexLabel_eq : (r.labels files K).indexLabel g = indexNamed files (r.file g) ((K.side g).alone.digest files) := by cases g <;> rfl
theorem once_eq (n : r.number g = r'.number g) (f : r.file g = r'.file g) (e : K.side g = K'.side g) : let l (N : Labels) := (N.proofLabel g, N.indexLabel g)
    l (r.labels files K) = l (r'.labels files K') := by simp only [proofLabel_eq, indexLabel_eq, n, f, e]
theorem length_proof : ((r.labels files K).proofLabel g).length = 192 := by rw [proofLabel_eq]; unfold proofNamed; simp
theorem length_batch : (r.labels files K).batchLabel.length = 128 := by show (proofNamed ..).length = _; unfold proofNamed; simp
theorem index_ne : (r.labels files K).indexLabel g ≠ [] := by rw [indexLabel_eq]; unfold indexNamed; exact ne_nil_of_length_pos (by simp)
theorem Apart.small (a : r.Apart) : r.inputs.batchFile < 2 ^ 64 ∧ ∀ g, r.number g < 2 ^ 64 ∧ r.file g < 2 ^ 64 := by
  have := (of_decide_eq_true a).1; simp only [circuits, forall_mem_cons] at this
  exact ⟨this.2.1, Bool.rec ⟨this.2.2.1, this.2.2.1⟩ ⟨this.1, this.2.2.2.1⟩⟩
theorem Apart.differ (a : r.Apart) : r.file false ≠ r.file true ∧ ∀ g, r.file g ≠ r.inputs.batchFile := by
  have := (of_decide_eq_true a).2; simp only [circuits, nodup_cons, mem_cons, not_or] at this
  exact ⟨this.2.1.1, Bool.rec (Ne.symm this.1.1) (Ne.symm this.1.2.1)⟩
variable (a : r.Apart) (b : r'.Apart)
include a b
theorem proof_inj (e : (r.labels files K).proofLabel g = (r'.labels files' K').proofLabel g') : r.number g = r'.number g' :=
  proofNamed_inj ((Apart.small a).2 g).1 ((Apart.small b).2 g').1 (by rwa [proofLabel_eq, proofLabel_eq] at e)
theorem index_inj (e : (r.labels files K).indexLabel g = (r'.labels files' K').indexLabel g') : r.file g = r'.file g' :=
  indexNamed_inj ((Apart.small a).2 g).2 ((Apart.small b).2 g').2 (by rwa [indexLabel_eq, indexLabel_eq] at e)
theorem index_batch (e : (r.labels files K).indexLabel g = (r'.labels files' K').batchIndexLabel) : r.file g = r'.inputs.batchFile :=
  indexNamed_inj ((Apart.small a).2 g).2 (Apart.small b).1 (by rwa [indexLabel_eq] at e)
theorem batch_inj : let N := r.labels files K; let N' := r'.labels files' K'
    N.batchLabel = N'.batchLabel ∨ N.batchIndexLabel = N'.batchIndexLabel → r.inputs.batchFile = r'.inputs.batchFile :=
  Or.rec (proofNamed_inj (Apart.small a).1 (Apart.small b).1) (indexNamed_inj (Apart.small a).1 (Apart.small b).1)
omit b
theorem indexes : let N := r.labels files K; N.indexLabel false ≠ N.indexLabel true ∧ ∀ g, N.indexLabel g ≠ N.batchIndexLabel :=
  ⟨fun e => (Apart.differ a).1 (index_inj a a e), fun g e => (Apart.differ a).2 g (index_batch a a e)⟩
theorem indexesPlain : let N := r.labels files K; namesOnce N.batchIndexLabel ∧ (∀ g, namesOnce (N.indexLabel g) ∧ around (N.indexLabel g) ≠ around N.batchIndexLabel) ∧
    around (N.indexLabel false) ≠ around (N.indexLabel true) := by
  have s := Apart.small a; have f := Apart.differ a
  have k {n m K K' d d'} (x : n < 2 ^ 64) (y : m < 2 ^ 64) (z : n ≠ m) : around (indexNamed files n (Key.digest files K d)) ≠ around (indexNamed files m (Key.digest files K' d')) := by
    rw [around_named.1, around_named.1]; exact fun e => z (serial_inj x y (Prod.mk.inj e).1)
  simp only [indexLabel_eq]
  exact ⟨around_named.2, fun g => ⟨around_named.2, k (s.2 g).2 s.1 (f.2 g)⟩, k (s.2 _).2 (s.2 _).2 f.1⟩
end Room
end Readable
