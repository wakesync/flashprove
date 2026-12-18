-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WordK.lean: the transpose of the check matrix of MATRIX.md. -/
import KL.WordSort
set_option linter.unusedSectionVars false
namespace KL.Run
open Finset KL.Sorting
section
variable {F : Type} [Add F] [Mul F] [Sub F] [Zero F] [IntCast F] [Loops F]
/-- A dealing as drawn: for each place twice its slot and its flip; for each first sum its block and its 16 letters u mod A. -/
structure Deal where
  (k cubes half blocks : Nat)
  slot : ByteArray
  block : Array UInt32
  letter : ByteArray
/-- Half q of a cube holds the address. -/
@[inline] def inHalf (k a q : Nat) : Bool := if q = k then !a.testBit 0 else a.testBit q
/-- t of the first sums. -/
@[specialize] def Deal.mixed (D : Deal) (ζ : Array F) (off : Nat) : Array F :=
  let letters : Array F := pushAll (fun u => IntCast.intCast ((u : Int) - D.half)) 256 0 #[]
  pushAll (fun f => dotB D.letter letters (16 * f) 1 0 0 ζ (off + 16 * (D.block.getD f 0).toNat) 1 16) (D.cubes * (D.k + 1)) 0 #[]
@[specialize] def picked (t : Array F) (a o n : Nat) : F := let a := a.toUInt64; let o := o.toUInt64
  Loops.sum64 (fun q => Loops.keep ((a >>> q) &&& 1 = 1) (rd t (o + q) 0)) n.toUInt64
/-- For each cube, the sums of t by the low 5 bits of the address, then by the others. -/
@[specialize] def Deal.table (D : Deal) (t : Array F) : Loops.Tab F :=
  let k := D.k; let s := 32 + 2 ^ (k - 5)
  Loops.make (D.cubes * s) fun j => let o := j / s * (k + 1); let a := j % s
    if a < 32 then picked t a o 5 + Loops.keep (a % 2 = 0) (t.getD (o + k) 0) else picked t (a - 32) (o + 5) (k - 5)
@[inline] def Deal.val (k s : UInt64) (T : Loops.Tab F) (w : UInt64) : F :=
  let y := w >>> (1 : UInt64); let c := y >>> k; let o := c * s; let a := y - (c <<< k)
  Loops.sign w (Loops.get T (o + (a &&& 31)) + Loops.get T (o + 32 + (a >>> (5 : UInt64))))
@[inline] def Deal.at (slot : ByteArray) (k s : UInt64) (T : Loops.Tab F) (x : UInt64) : F := Deal.val k s T (Sorting.half slot x)
@[inline] def Deal.stride (D : Deal) : UInt64 := (32 + 2 ^ (D.k - 5) : Nat).toUInt64
structure Tables (F : Type) [Loops F] where
  (n : Nat) (A B C : Deal) (a b c : Loops.Tab F)
/-- What is made once for ζ; n places. -/
@[specialize] def tables (n : Nat) (A B C : Deal) (ζ : Array F) : Tables F :=
  let a := Task.spawn (prio := .max) fun _ => A.table (A.mixed ζ 0)
  let b := Task.spawn (prio := .max) fun _ => B.table (B.mixed ζ (16 * A.blocks))
  let c := C.table (C.mixed ζ (16 * (A.blocks + B.blocks)))
  ⟨n, A, B, C, a.get, b.get, c⟩
def Tables.at (T : Tables F) (x : UInt64) : F := Deal.at T.A.slot T.A.k.toUInt64 T.A.stride T.a x + Deal.at T.B.slot T.B.k.toUInt64 T.B.stride T.b x + Deal.at T.C.slot T.C.k.toUInt64 T.C.stride T.c x
/-- **K ζ.** -/
def Tables.get (T : Tables F) (x : Nat) : F := if x < T.n then T.at x.toUInt64 else 0
end
variable {F : Type} [Field F] [Loops F] [Loops.Ok F]

/-- The coefficient of first sum f in check sum t. -/
def Deal.mix (D : Deal) (f t : ℕ) : ℤ := if (D.block.getD f 0).toNat = t / 16 then (D.letter.get! (16 * f + t % 16)).toNat - D.half else 0
/-- The row of the place with slot w / 2 and flip w % 2. -/
def Deal.row (D : Deal) (w t : ℕ) : ℤ :=
  (1 - 2 * (w % 2 : ℕ)) * ∑ q ∈ range (D.k + 1), if inHalf D.k (w / 2 % 2 ^ D.k) q then D.mix (w / 2 / 2 ^ D.k * (D.k + 1) + q) t else 0
def Deal.sl (D : Deal) (x : ℕ) : ℕ := nat D.slot x
/-- **The plain matrix of a dealing**: place x, check sum t. -/
def Deal.entry (D : Deal) (x t : ℕ) : ℤ := D.row (D.sl x) t
/-- Sizes as in the text. -/
structure Deal.Good (D : Deal) (S : ℕ) : Prop where
  sizes : 5 ≤ D.k ∧ D.k ≤ 11 ∧ S = D.cubes * 2 ^ D.k ∧ S ≤ 2 ^ 26
  block : ∀ f, (D.block.getD f 0).toNat < D.blocks
  slot : ∀ x < S, D.sl x / 2 < S
/-- **K**: the check sums of the three dealings in turn, on n places. -/
def entryK (n : ℕ) (A B C : Deal) (x t : ℕ) : ℤ := if x < n then if t < 16 * A.blocks then A.entry x t else
  if t < 16 * (A.blocks + B.blocks) then B.entry x (t - 16 * A.blocks) else C.entry x (t - 16 * (A.blocks + B.blocks)) else 0

theorem sum_block (g : ℕ → F) {b n : ℕ} (h : b < n) : ∑ t ∈ range (16 * n), (if b = t / 16 then g t else 0) = ∑ l ∈ range 16, g (16 * b + l) := by
  rw [← sum_filter, show filter _ _ = Ico (16 * b) (16 * b + 16) by ext; simp; omega, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
variable {D A B C : Deal} {S n : ℕ}
theorem mixed_get (h : D.Good S) (ζ : Array F) (off) {f} (hf : f < D.cubes * (D.k + 1)) :
    (D.mixed ζ off).getD f 0 = ∑ t ∈ range (16 * D.blocks), D.mix f t * ζ.getD (off + t) 0 := by
  simp only [Deal.mix, Int.cast_ite, Int.cast_zero, ite_mul, zero_mul]
  rw [sum_block _ (h.block f), Deal.mixed, pushAll_get _ hf, dotB_eq]
  refine sum_congr rfl fun l hl => ?_
  rw [byteAt, zero_mul, add_zero, mul_zero, zero_add, pushAll_get _ (UInt8.toNat_lt _), Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 hl), one_mul, add_assoc]
theorem picked_eq {t : Array F} (h : t.size < 2 ^ 32) {a o m : ℕ} (ha : a < 2 ^ 62) (ho : o < 2 ^ 61) (hm : m ≤ 64) :
    picked t a o m = ∑ q ∈ range m, if a.testBit q then t.getD (o + q) 0 else 0 := by
  rw [picked, Loops.Ok.sum64 _ _ (by rw [to64] <;> omega), sumFrom_zero, to64 (by omega)]
  refine sum_congr rfl fun q hq => ?_
  have := mem_range.1 hq
  simp only [Loops.Ok.keep, rd_eq h, ← UInt64.toNat_inj, Word.odd_n, UInt64.toNat_shiftRight, UInt64.toNat_add, to64 ha, to64 (show q < _ by omega), to64 (show o < _ by omega),
    Nat.mod_eq_of_lt (show q < 64 by omega), Nat.mod_eq_of_lt (show o + q < 2 ^ 64 by omega), Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, UInt64.toNat_one]
theorem halves (t : ℕ → F) (j a : ℕ) : (∑ q ∈ range 5, if (a % 32).testBit q then t q else 0) + (if decide (a % 32 % 2 = 0) then t (5 + j) else 0) +
    ∑ q ∈ range j, (if (a / 32).testBit q then t (5 + q) else 0) = ∑ q ∈ range (5 + j + 1), if inHalf (5 + j) a q then t q else 0 := by
  rw [sum_range_succ _ (5 + j), sum_range_add _ 5, add_right_comm]
  congr 2
  · refine sum_congr rfl fun q hq => ?_
    have := mem_range.1 hq
    simp [inHalf, show q ≠ 5 + j by omega, show (a % 32).testBit q = _ from Nat.testBit_mod_two_pow a 5 q, this]
  · refine sum_congr rfl fun q hq => ?_
    simp [inHalf, (mem_range.1 hq).ne, show (a / 32).testBit q = _ from Nat.testBit_div_two_pow (n := 5) a q, add_comm]
  · simp [inHalf]
theorem val_eq (h : D.Good S) (ζ : Array F) (off) (w : UInt64) (hw : w.toNat / 2 < S) : Deal.val D.k.toUInt64 D.stride (D.table (D.mixed ζ off)) w =
    ∑ t ∈ range (16 * D.blocks), D.row w.toNat t * ζ.getD (off + t) 0 := by
  have hm := @mixed_get F _ _ _ D S h ζ off
  obtain ⟨h5, h10, hS, hS'⟩ := h.sizes
  have hx : w.toNat / 2 / 2 ^ D.k < D.cubes := (Nat.div_lt_iff_lt_mul (by positivity)).2 (hS ▸ hw)
  have hc : D.cubes ≤ 2 ^ 21 := by have := Nat.mul_le_mul_left D.cubes (Nat.pow_le_pow_right (n := 2) (by omega) h5); omega
  have hk : D.cubes * (D.k + 1) ≤ 2 ^ 21 * 12 := Nat.mul_le_mul hc (by omega)
  have ho := Nat.mul_le_mul_right (D.k + 1) hx.le
  have ht : (D.mixed ζ off).size < 2 ^ 32 := by rw [← Array.length_toList, Deal.mixed, pushAll_eq]; simp; omega
  have := Nat.mod_le (w.toNat / 2) (2 ^ D.k)
  clear hS
  simp only [Deal.val, Deal.row, Loops.Ok.sign, Deal.table]
  generalize D.mixed ζ off = t at *
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h5
  have key : let y := w >>> (1 : UInt64); let c := y >>> D.k.toUInt64; let a := y - (c <<< D.k.toUInt64); let s := 32 + 2 ^ (D.k - 5)
      let c' := w.toNat / 2 / 2 ^ D.k; let a' := w.toNat / 2 % 2 ^ D.k; let i := (c * D.stride + (a &&& 31)).toNat; let i' := (c * D.stride + 32 + (a >>> (5 : UInt64))).toNat
      D.cubes * s < 2 ^ 28 ∧ i < D.cubes * s ∧ i' < D.cubes * s ∧ i / s = c' ∧ i' / s = c' ∧ i % s = a' % 32 ∧ i' % s = 32 + a' / 32 := by
    intro y c a s c' a' i i'
    have hr : 2 ^ j ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have es : s = 32 + 2 ^ j := by simp only [s, hj, Nat.add_sub_cancel_left]
    have ha : a' < 32 * 2 ^ j := (Nat.mod_lt _ (by positivity)).trans_eq (by rw [hj, pow_add]; rfl)
    replace hk : D.k.toUInt64.toNat % 64 = D.k := by rw [to64 (by omega)]; omega
    have ey : y.toNat = w.toNat / 2 := by simp [y, Nat.shiftRight_eq_div_pow]
    have ec : c.toNat = c' := by rw [UInt64.toNat_shiftRight, hk, ey, Nat.shiftRight_eq_div_pow]
    have ea : a.toNat = a' := by
      have : c' * 2 ^ D.k + a' = _ := Nat.div_add_mod' (w.toNat / 2) (2 ^ D.k)
      rw [UInt64.toNat_sub, UInt64.toNat_shiftLeft, hk, ey, ec, Nat.shiftLeft_eq]; omega
    have h1 : c' * s + s ≤ D.cubes * s := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hx
    have h2 : D.cubes * s ≤ 2 ^ 21 * 96 := Nat.mul_le_mul hc (by omega)
    have eo : (c * D.stride).toNat = c' * s := by rw [UInt64.toNat_mul, ec, show D.stride.toNat = s from to64 (by omega)]; omega
    have ei : i = s * c' + a' % 32 := by
      rw [mul_comm, ← show a.toNat &&& 31 = a' % 32 from ea ▸ Nat.and_two_pow_sub_one_eq_mod _ 5] 
      have : a.toNat &&& 31 ≤ 31 := Nat.and_le_right
      simp only [i, UInt64.toNat_add, eo, UInt64.toNat_and, show (31 : UInt64).toNat = 31 from rfl]; omega
    have ei' : i' = s * c' + (32 + a' / 32) := by
      simp only [i', mul_comm s, UInt64.toNat_add, eo, UInt64.toNat_shiftRight, ea, show (32 : UInt64).toNat = 32 from rfl, show (5 : UInt64).toNat % 64 = 5 from rfl, Nat.shiftRight_eq_div_pow]; omega
    rw [ei, ei', Nat.mul_add_div (by omega), Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.mul_add_mod, Nat.div_eq_of_lt (b := s) (by omega), Nat.div_eq_of_lt (b := s) (by omega),
      Nat.mod_eq_of_lt (b := s) (by omega), Nat.mod_eq_of_lt (b := s) (by omega), mul_comm s]
    omega
  obtain ⟨k0, k1, k2, k3, k4, k5, k6⟩ := key
  rw [Loops.Ok.get _ _ _ k0 k1, Loops.Ok.get _ _ _ k0 k2, k3, k4, k5, k6, if_pos (Nat.mod_lt _ (by omega)), if_neg (by omega : ¬ 32 + _ < 32), Nat.add_sub_cancel_left,
    picked_eq ht (by omega) (by omega) (by omega), picked_eq ht (by omega) (by omega) (by omega), Loops.Ok.keep]
  generalize w.toNat / 2 / 2 ^ D.k = c, w.toNat / 2 % 2 ^ D.k = a at *
  have := halves (fun q => t.getD (c * (D.k + 1) + q) 0) j a
  simp only [← hj, ← add_assoc] at this
  rw [show D.k - 5 = j by omega, this]
  have e : (∑ q ∈ range (D.k + 1), if inHalf D.k a q then t.getD (c * (D.k + 1) + q) 0 else 0) =
      ∑ u ∈ range (16 * D.blocks), (∑ q ∈ range (D.k + 1), if inHalf D.k a q then D.mix (c * (D.k + 1) + q) u else 0 : ℤ) * ζ.getD (off + u) 0 := by
    simp only [Int.cast_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun q hq => ?_
    split
    · exact hm (by have := mem_range.1 hq; nlinarith)
    · simp
  simp only [e, Int.cast_mul, mul_assoc, ← mul_sum]
  rcases Nat.mod_two_eq_zero_or_one w.toNat with g | g <;> simp [g]
theorem at_eq (h : D.Good S) (ζ : Array F) (off) {x : ℕ} (hx : x < S) : Deal.at D.slot D.k.toUInt64 D.stride (D.table (D.mixed ζ off)) x.toUInt64 =
    ∑ t ∈ range (16 * D.blocks), D.entry x t * ζ.getD (off + t) 0 := by
  have := h.sizes
  have e := half_n D.slot (i := x.toUInt64) (by rw [to64] <;> omega)
  rw [to64 (by omega)] at e
  rw [Deal.at, val_eq h _ _ _ (e ▸ h.slot x hx), e]; rfl
variable (hn : n ≤ S) (hA : A.Good S) (hB : B.Good S) (hC : C.Good S)
include hn hA hB hC in
/-- **The transpose.** -/
theorem tables_get (ζ : Array F) (x : ℕ) : (tables n A B C ζ).get x = ∑ t ∈ range (16 * (A.blocks + B.blocks + C.blocks)), entryK n A B C x t * ζ.getD t 0 := by
  simp only [Tables.get, Tables.at, tables, Task.spawn, entryK]
  split
  · rename_i h
    rw [at_eq hA _ _ (by omega), at_eq hB _ _ (by omega), at_eq hC _ _ (by omega), mul_add _ _ C.blocks, sum_range_add, mul_add, sum_range_add]
    refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> refine sum_congr rfl fun t ht => ?_ <;> simp [mem_range.1 ht, add_assoc, Nat.add_sub_add_left]
  · simp

/-! ## On words -/

open KL.Word HashCore.F128
/-- Two entries are added, or their complements. -/
@[inline] def two {β : Type} (T : ByteArray) (k s w s0 s1 s2 : UInt64) (next : UInt64 → UInt64 → UInt64 → β) : β :=
  let y := w >>> (1 : UInt64); let c := y >>> k; let o := c * s; let a := y - (c <<< k); let i := o + (a &&& 31); let j := o + 32 + (a >>> (5 : UInt64)); let m := 0 - (w &&& 1)
  Word.plus s0 s1 s2 (lo T i ^^^ m) (hi T i ^^^ m) fun s0 s1 s2 => Word.plus s0 s1 s2 (lo T j ^^^ m) (hi T j ^^^ m) next
@[inline] def Tables.with {β : Type} (T : Tables W) (next : (UInt64 → W) → β) : β := match T with
  | ⟨_, A, B, C, a, b, c⟩ =>
    let ka := A.k.toUInt64; let kb := B.k.toUInt64; let kc := C.k.toUInt64; let sa := A.stride; let sb := B.stride; let sc := C.stride; let pa := A.slot; let pb := B.slot; let pc := C.slot
    next fun x => let u := half pa x; let v := half pb x; let w := half pc x
      two a ka sa u (18446744035054845953 - ((u &&& 1) + (v &&& 1) + (w &&& 1)) * 77309411324) 18446744073709551615 0 fun s0 s1 s2 => two b kb sb v s0 s1 s2 fun s0 s1 s2 => two c kc sc w s0 s1 s2 low
def touch (p T : @& ByteArray) (k s n x acc : UInt64) : UInt64 :=
  if _h : x < n then let y := half p x >>> (1 : UInt64); let c := y >>> k; let i := 16 * (c * s + (y &&& 31)); let j := 16 * (c * s + 32 + ((y - (c <<< k)) >>> (5 : UInt64)))
    touch p T k s n (x + 1) (acc + (rdB T i + rdB T (i + 15)) + (rdB T j + rdB T (j + 15))) else acc
termination_by n.toNat - x.toNat
decreasing_by exact down _h
/-- The places are inside. A loop of reads alone brings the tables' entries near. -/
def Tables.ready (T : @& Tables W) (x dx n : ℕ) : Bool := x + dx * n < T.n + dx && (dx ≠ 1 || 4096 < n ||
  touch T.B.slot T.b T.B.k.toUInt64 T.B.stride (x + n).toUInt64 x.toUInt64 (touch T.C.slot T.c T.C.k.toUInt64 T.C.stride (x + n).toUInt64 x.toUInt64 0) ≠ 4294967296)
def Tables.dot (T : Tables W) (x dx : ℕ) (e : Array W) (z dz n : ℕ) : W :=
  if T.ready x dx n then T.with fun f => dotWith (fun x _ => f x) (fun _ => slowly (fun i => T.at (x + dx * i).toUInt64 * e.getD (z + dz * i) 0) n) 0 x dx 0 0 0 e z dz n
  else slowly (fun i => T.get (x + dx * i) * e.getD (z + dz * i) 0) n
def Tables.lay (T : Tables W) (x dx n : ℕ) (acc : Array W) : Array W :=
  if T.ready x dx n then let y := x.toUInt64; let d := dx.toUInt64; T.with fun f => pushAll (fun i => f (y + d * i.toUInt64)) n 0 acc else pushAll (fun i => T.get (x + dx * i)) n 0 acc

def worth (a b c : UInt64) : ZMod p128 := (a.toNat + 2 ^ 64 * b.toNat + 2 ^ 128 * c.toNat : ℕ)
theorem two_ok {β : Type} (T : ByteArray) (k s w s0 s1 s2) (next : UInt64 → UInt64 → UInt64 → β) (h : s2.toNat < 2 ^ 62) : ∃ t0 t1 t2, two T k s w s0 s1 s2 next = next t0 t1 t2 ∧
    worth t0 t1 t2 = worth s0 s1 s2 + Word.toZ (Deal.val k s T w) + (w.toNat % 2 : ℕ) * 77309411324 ∧ t2.toNat ≤ s2.toNat + 2 := by
  simp only [two, Deal.val, Loops.Ok.sign]
  generalize _ * s + (_ &&& 31) = i, _ * s + 32 + _ = j
  obtain ⟨a0, a1, a2, e, a, a'⟩ := plus_ok s0 s1 s2 (lo T i ^^^ (0 - (w &&& 1))) (hi T i ^^^ (0 - (w &&& 1))) (fun s0 s1 s2 => Word.plus s0 s1 s2 (lo T j ^^^ (0 - (w &&& 1))) (hi T j ^^^ (0 - (w &&& 1))) next) (by omega)
  obtain ⟨b0, b1, b2, e', b, b'⟩ := plus_ok a0 a1 a2 (lo T j ^^^ (0 - (w &&& 1))) (hi T j ^^^ (0 - (w &&& 1))) next (by omega)
  refine ⟨b0, b1, b2, e.trans e', ?_, by omega⟩
  have g (i) : Word.toZ (Loops.get T i) = ((lo T i).toNat + 2 ^ 64 * (hi T i).toNat : ℕ) := by
    rw [Word.toZ, show Loops.get T i = Word.get T i from rfl, get_val, cast_mod, lo_n, hi_n, bytes_add T 8 8, show 256 ^ 8 = 2 ^ 64 by norm_num]
  rw [worth, b, a, worth]
  have gi := g i; have gj := g j; clear g a b e e'
  generalize lo T i = l1, lo T j = l2, hi T i = h1, hi T j = h2 at *
  rcases Nat.mod_two_eq_zero_or_one w.toNat with q | q
  · rw [show w &&& 1 = 0 from UInt64.toNat_inj.1 ((odd_n w).trans q), q, if_neg (by omega), toZ_add, gi, gj]; simp [add_assoc]
  · have n (x : UInt64) : ((x ^^^ (0 - 1)).toNat : ZMod p128) = 18446744073709551615 - x.toNat := by
      rw [show (0 - 1 : UInt64) = -1 from rfl, UInt64.xor_neg_one, UInt64.toNat_not, Nat.cast_sub (Nat.le_sub_one_of_lt x.toNat_lt)]; rfl
    have z : Word.toZ 0 = 0 := Nat.cast_zero
    have := cast_P
    rw [show w &&& 1 = 1 from UInt64.toNat_inj.1 ((odd_n w).trans q), q, if_pos rfl, toZ_sub, toZ_add, gi, gj, z]
    simp only [Nat.cast_add, Nat.cast_mul, n]
    push_cast at this ⊢
    linear_combination 2 * this
theorem with_eq {β : Type} (T : Tables W) (next : (UInt64 → W) → β) : T.with next = next T.at := by
  refine congrArg next (funext fun x => toZ_inj ?_)
  simp only [Tables.at, Deal.at, toZ_add]
  generalize half T.A.slot x = u, half T.B.slot x = v, half T.C.slot x = w
  obtain ⟨_, _, _, e, a, a'⟩ := two_ok T.a T.A.k.toUInt64 T.A.stride u (18446744035054845953 - ((u &&& 1) + (v &&& 1) + (w &&& 1)) * 77309411324) 18446744073709551615 0
    (fun s0 s1 s2 => two T.b T.B.k.toUInt64 T.B.stride v s0 s1 s2 fun s0 s1 s2 => two T.c T.C.k.toUInt64 T.C.stride w s0 s1 s2 low) (by decide)
  rw [UInt64.toNat_zero] at a'
  obtain ⟨_, _, _, e', b, b'⟩ := two_ok T.b T.B.k.toUInt64 T.B.stride v _ _ _ (fun s0 s1 s2 => two T.c T.C.k.toUInt64 T.C.stride w s0 s1 s2 low) (a'.trans_lt (by omega))
  obtain ⟨_, _, _, e'', c, -⟩ := two_ok T.c T.C.k.toUInt64 T.C.stride w _ _ _ low (b'.trans_lt (by omega))
  have s : (18446744035054845953 - ((u &&& 1) + (v &&& 1) + (w &&& 1)) * 77309411324 : UInt64).toNat + (u.toNat % 2 + v.toNat % 2 + w.toNat % 2) * 77309411324 = 18446744035054845953 := by
    simp only [UInt64.toNat_sub, UInt64.toNat_mul, UInt64.toNat_add, odd_n, UInt64.toNat_ofNat]; omega
  have := cast_P
  replace s := congrArg (Nat.cast (R := ZMod p128)) s
  rw [e, e', e'', Word.toZ, low_val, cast_mod, ← worth, c, b, a, worth, show (18446744073709551615 : UInt64).toNat = 18446744073709551615 from rfl, UInt64.toNat_zero]
  generalize u.toNat % 2 = u', v.toNat % 2 = v', w.toNat % 2 = w' at *
  push_cast at this s ⊢
  linear_combination this + s
theorem ready_lt {T : Tables W} {x dx n i} (h : T.ready x dx n = true) (hi : i < n) : T.get (x + dx * i) = T.at (x + dx * i).toUInt64 := by
  have := of_decide_eq_true (Bool.and_eq_true_iff.1 h).1
  have := Nat.mul_le_mul_left dx hi
  exact if_pos (by rw [Nat.mul_succ] at this; omega)
theorem dot_ok (T : Tables W) (x dx e z dz m) : T.dot x dx e z dz m = sumFrom (fun i => T.get (x + dx * i) * e.getD (z + dz * i) 0) m 0 0 := by
  unfold Tables.dot; split; swap; rfl
  rw [with_eq, sumFrom_zero, sum_congr rfl fun i hi => by rw [ready_lt ‹_› (mem_range.1 hi)]]
  exact dotWith_eq (f := fun x _ => T.at x) (g := fun x _ => T.at x.toUInt64) (s := 0) (t := 0) (fun _ _ x _ _ _ => by simp) x dx 0 0 e z dz m
theorem lay_ok (T : Tables W) (x dx n acc) : T.lay x dx n acc = pushAll (fun i => T.get (x + dx * i)) n 0 acc := by
  unfold Tables.lay; split; swap; rfl
  simp only [with_eq, ← Array.toList_inj, pushAll_eq, zero_add]
  rw [List.map_congr_left fun i hi => ready_lt ‹_› (List.mem_range.1 hi)]; simp
end KL.Run
