-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WordSort.lean: sorts of keys, found by an untrusted program and checked. -/
import KL.WordOk
import KL.Bytes
import QuickProof.RunHash
namespace KL.Sorting
open Function KL.Run KL.Word HashCore
open Quick.Run (rd8 L)

/-- The values at lo, lo + 1, .., in up to 2 ^ depth tasks. -/
@[specialize] def spread {α : Type} (f : ℕ → α) : (depth lo n : ℕ) → Array α
  | 0, lo, n => pushAll f n lo (.mkEmpty n)
  | d + 1, lo, n => if n < 4096 then pushAll f n lo (.mkEmpty n) else
    let t := Task.spawn (prio := .max) fun _ => spread f d (lo + n / 2) (n - n / 2); spread f d lo (n / 2) ++ t.get
@[specialize] def allFrom (p : UInt64 → Bool) (n i : UInt64) : Bool := if _h : i < n then p i && allFrom p n (i + 1) else true
termination_by n.toNat - i.toNat
decreasing_by exact down _h
def allTasks {α : Type} (p : α → Bool) (l : List α) : Bool := (l.map fun a => Task.spawn (prio := .max) fun _ => p a).all (·.get)
/-- Below n, in runs of m, a task for each. -/
def allPar (p : UInt64 → UInt64 → Bool) (m n : ℕ) : Bool := allTasks (fun j => p (min n ((j + 1) * m)).toUInt64 (j * m).toUInt64) (List.range (n / m + 1))
theorem room8 {b : ByteArray} {o : UInt64} (h : o >>> (3 : UInt64) + 1 < b.usize.toUInt64 >>> (3 : UInt64)) : o.toUSize.toNat = o.toNat ∧ o.toNat + 8 ≤ b.usize.toNat := by
  have h' := UInt64.lt_iff_toNat_lt.1 h
  have := b.usize.toNat_lt_size
  have := o.toNat_lt
  simp only [UInt64.toNat_add, UInt64.toNat_shiftRight, USize.toNat_toUInt64, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftRight_eq_div_pow, UInt64.toNat_one] at h'
  rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by simp only [USize.size] at *; omega)]
  omega
@[noinline] def late (b : @& ByteArray) (o : UInt64) : UInt64 := rd8 b o.toNat
/-- The word at byte o. -/
@[inline] def at8 (b : @& ByteArray) (o : UInt64) : UInt64 :=
  if h : o >>> (3 : UInt64) + 1 < b.usize.toUInt64 >>> (3 : UInt64) then Word.rd b o.toUSize (by have := room8 h; have := usize_le b; omega) else late b o
@[inline] def word (b : @& ByteArray) (i : UInt64) : UInt64 := at8 b (8 * i)
@[inline] def half (b : @& ByteArray) (i : UInt64) : UInt64 := at8 b (4 * i) &&& 0xFFFFFFFF
/-- Number i of 32 bits. -/
def nat (a : ByteArray) (i : ℕ) : ℕ := (rd8 a (4 * i)).toUInt32.toNat

@[specialize] def loop {σ : Type} (f : UInt64 → σ → σ) (n i : UInt64) (s : σ) : σ := if _h : i < n then loop f n (i + 1) (f i s) else s
termination_by n.toNat - i.toNat
decreasing_by exact down _h
@[inline] def put4 (b : ByteArray) (i w : UInt64) : ByteArray :=
  if h : (4 * i) >>> (3 : UInt64) + 1 < b.usize.toUInt64 >>> (3 : UInt64) then wr4 b (4 * i).toUSize w (by have := room8 h; have := usize_le b; omega) else b

/-! ## Untrusted. An item has 26 bits of a key below its top 10, 26 of an index and the key's lowest bit. -/

@[inline] def float (n : UInt8) : Float := n.toFloat
@[inline] def getF (a : @& FloatArray) (i : UInt64) : Float := if h : i < a.usize.toUInt64 then a.uget i.toUSize (by have := inside h; omega) else float 0
@[inline] def setF (a : FloatArray) (i : UInt64) (x : Float) : FloatArray := if h : i < a.usize.toUInt64 then a.uset i.toUSize x (by have := inside h; omega) else a
@[inline] def whole64 (x : Float) : UInt64 := x.toUInt64
def noFloats (n : ℕ) : FloatArray := n.fold (fun _ _ a => a.push (float 0)) (.emptyWithCapacity n)
/-- Counts become starts. -/
def starts (n i : UInt64) (s : Float) (c : FloatArray) : FloatArray := if _h : i < n then starts n (i + 1) (s + getF c i) (setF c i s) else c
termination_by n.toNat - i.toNat
decreasing_by exact down _h
@[specialize] def scatter (item : UInt64 → Float) (digit : UInt64 → UInt64) (n i : UInt64) (c b : FloatArray) : FloatArray × FloatArray :=
  if _h : i < n then let d := digit i; let o := getF c d; scatter item digit n (i + 1) (setF c d (o + float 1)) (setF b (whole64 o) (item i)) else (c, b)
termination_by n.toNat - i.toNat
decreasing_by exact down _h
def sinkItem (keys : @& ByteArray) (v : Float) (i : UInt64) (a : FloatArray) : FloatArray := if _h : i = 0 then setF a 0 v else
  let u := getF a (i - 1); let x := whole64 u; let y := whole64 v
  if (if x >>> 27 = y >>> 27 then word keys ((x >>> 1) &&& 67108863) ≤ word keys ((y >>> 1) &&& 67108863) else x < y) then setF a i v else sinkItem keys v (i - 1) (setF a i u)
termination_by i.toNat
decreasing_by have := mt UInt64.toNat_inj.1 _h; have := i.toNat_lt; rw [UInt64.toNat_sub]; simp at *; omega
def joinParts (n : ℕ) (l : List (Task ByteArray)) : ByteArray := l.foldl (fun a t => let b := t.get; b.copySlice 0 a a.size (b.size - 16) false) (.emptyWithCapacity (4 * n + 16)) ++ zeros 16
/-- The indices in the order of their keys. -/
def quickly (keys : ByteArray) (n : ℕ) : ByteArray := let blank := noFloats (n / 16 + 1); let few := noFloats 1024
  let parts := ((List.range 16).map fun j => Task.spawn (prio := .max) fun _ => let lo := (j * n / 16).toUInt64; let hi := ((j + 1) * n / 16).toUInt64
    scatter (fun x => let k := word keys x; ((k <<< 10 >>> 38) <<< 27 ||| x <<< 1 ||| (k &&& 1)).toInt64.toFloat) (word keys · >>> 54) hi lo
      (starts 1024 0 (float 0) (loop (fun x c => let d := word keys x >>> 54; setF c d (getF c d + float 1)) hi lo few)) blank).map (·.get)
  let w := (n / 1024).log2; let low := (53 - w).toUInt64; let counts := noFloats (2 ^ w); let upTo (q : FloatArray × FloatArray) (b : UInt64) := whole64 (getF q.1 (b - 1))
  joinParts n ((List.range 16).map fun j => Task.spawn (prio := .max) fun _ => let b0 := (64 * j).toUInt64; let base := parts.foldl (· + upTo · b0) 0
    (loop (fun b (s : FloatArray × ByteArray) => let (a, out) := s
      let c := parts.foldl (fun c q => loop (fun i c => let d := whole64 (getF q.2 i) >>> low; setF c d (getF c d + float 1)) (upTo q (b + 1)) (upTo q b) c) counts
      let a := (parts.foldl (fun (s : FloatArray × FloatArray) q => scatter (getF q.2) (fun i => whole64 (getF q.2 i) >>> low) (upTo q (b + 1)) (upTo q b) s.1 s.2) (starts ((1 : UInt64) <<< w.toUInt64) 0 (float 0) c, a)).2
      let o := parts.foldl (· + upTo · b) 0; let m := parts.foldl (· + upTo · (b + 1)) 0 - o
      let a := loop (fun i a => sinkItem keys (getF a i) i a) m 0 a
      (a, loop (fun i out => put4 out (o - base + i) (whole64 (getF a i) &&& 134217727)) m 0 out))
      (b0 + 64) b0 (noFloats (n / 512 + 1024), zeros (4 * (parts.foldl (· + upTo · (b0 + 64)) 0 - base).toNat + 16))).2)

/-! ## Checked -/

def undo (a : @& ByteArray) (n : ℕ) : ByteArray := loop (fun y b => put4 b (half a y >>> (1 : UInt64)) (2 * y + (half a y &&& 1))) n.toUInt64 0 (zeros (4 * n + 16))
def pack4 (l : List ℕ) : ByteArray := (l.flatMap (le 4)).toByteArray
def key (b : ByteArray) (i : ℕ) : ℕ := (rd8 b (8 * i)).toNat
/-- Reads alone, which bring the keys near. -/
def touch (keys a : @& ByteArray) (n i s : UInt64) : UInt64 := loop (fun y s => s + word keys (half a y >>> (1 : UInt64))) n i s
@[specialize] def blocks (warm : UInt64 → UInt64 → Bool) (p : UInt64 → Bool) (n i : UInt64) : Bool :=
  if _h : 512 < n - i ∧ i < n then warm (i + 512) i && allFrom p (i + 512) i && blocks warm p n (i + 512) else allFrom p n i
termination_by n.toNat - i.toNat
decreasing_by have := n.toNat_lt; simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.toNat_add] at *; simp at *; omega
def rising (keys a : ByteArray) (m n i : UInt64) : Bool := blocks (touch keys a · · 0 ≠ 1) (fun y => let w := half a y; let x := w >>> (1 : UInt64); let k := word keys x
  let x' := half a (y + 1) >>> (1 : UInt64); let k' := word keys x'; x < m && k &&& 1 = w &&& 1 && (k < k' || m ≤ y + 1 || (k = k' && x < x'))) n i
@[noinline] def plainly {n : ℕ} (keys : ByteArray) (σ : Equiv.Perm (Fin n)) : ByteArray × ByteArray :=
  (pack4 (.ofFn fun y => 2 * σ y + key keys (σ y) % 2), pack4 (.ofFn fun x => 2 * σ.symm x + key keys x % 2))
/-- **The sort**: twice the index in each rank and twice the rank of each index, with the lowest bit of the key. -/
def sorted (keys : ByteArray) (n : ℕ) : ByteArray × ByteArray :=
  let a := quickly keys n; if allPar (rising keys a n.toUInt64) 1048576 n then (a, undo a n) else plainly keys (Tuple.sort fun x : Fin n => key keys x)
def unsorted (keys : ByteArray) (n : ℕ) : ByteArray × ByteArray :=
  let a := loop (fun x b => put4 b x (2 * x + (word keys x &&& 1))) n.toUInt64 0 (zeros (4 * n + 16)); (a, a)

theorem spread_eq {α : Type} (f : ℕ → α) : ∀ d lo n, (spread f d lo n).toList = (List.range n).map fun i => f (lo + i)
  | 0, _, _ => by simp [spread, pushAll_eq]
  | d + 1, lo, n => by
    rw [spread]; split; simp [pushAll_eq]
    simp only [Task.spawn, Array.toList_append, spread_eq f d]
    conv_rhs => rw [show n = n / 2 + (n - n / 2) by omega]
    simp [List.range_add, comp_def, add_assoc]
theorem spread_size {α : Type} (f : ℕ → α) (d lo n) : (spread f d lo n).size = n := by rw [← Array.length_toList, spread_eq]; simp
theorem spread_get {α : Type} (f : ℕ → α) (d n i z) : (spread f d 0 n).getD i z = if i < n then f i else z := by
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, spread_eq]; split <;> simp [*]
theorem allFrom_iff (p n i) : allFrom p n i = true ↔ ∀ j, i.toNat ≤ j → j < n.toNat → p j.toUInt64 = true := by
  fun_induction allFrom p n i with
  | case1 i h ih =>
    have := succ_n h
    rw [Bool.and_eq_true, ih]
    exact ⟨fun g j a b => if e : j = i.toNat then by simpa [e] using g.1 else g.2 j (by omega) b, fun g => ⟨by simpa using g _ le_rfl this.2, fun j a b => g j (by omega) b⟩⟩
  | case2 i h => exact iff_of_true rfl fun j a b => (h (UInt64.lt_iff_toNat_lt.2 (by omega))).elim
theorem blocks_all {w p n i} (h : blocks w p n i = true) : allFrom p n i = true := by
  fun_induction blocks w p n i with
  | case1 i l ih =>
    simp only [Bool.and_eq_true] at h
    have a := h.1.2; have b := ih h.2
    rw [allFrom_iff] at *
    exact fun j c d => if g : j < (i + 512).toNat then a j c g else b j (by omega) d
  | case2 => exact h
theorem allTasks_iff {α : Type} {p : α → Bool} {l : List α} : allTasks p l = true ↔ ∀ a ∈ l, p a = true := by simp [allTasks, Task.spawn]
theorem allPar_iff (p) {m n} (hm : 0 < m) (hn : n ≤ 2 ^ 26) : allPar (fun n i => allFrom p n i) m n = true ↔ ∀ j < n, p j.toUInt64 = true := by
  simp only [allPar, allTasks_iff, allFrom_iff, List.mem_range, to64 ((min_le_left n _).trans_lt (hn.trans_lt (by omega)))]
  refine ⟨fun h j hj => h (j / m) (Nat.lt_succ_of_le (Nat.div_le_div_right hj.le)) j ?_ (lt_min hj (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hm)), fun h _ _ j _ b => h j (by omega)⟩
  have := Nat.div_mul_le_self j m
  rwa [to64 (by omega)]
theorem bytes_eq (b : ByteArray) : ∀ n o, bytes b n o = ofLE ((L b).drop o) % 256 ^ n
  | 0, _ => (Nat.mod_one _).symm
  | n + 1, o => by
    have := ((L b).getD o 0).toNat_lt
    rw [bytes, bytes_eq b n, Quick.Run.ofLE_drop_step _ o, byte, Quick.Run.get!_eq, pow_succ', Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega),
      Nat.mod_eq_of_lt (b := 256) this, Nat.div_eq_of_lt this, zero_add]
theorem at8_eq (b o) : at8 b o = rd8 b o.toNat := by
  unfold at8; split; swap; rfl
  have := room8 ‹_›
  rw [← UInt64.toNat_inj, rd_n _ _ _ (by omega), this.1, bytes_eq, Quick.Run.rd8_toNat]; rfl
theorem word_n (b) {i : UInt64} (h : i.toNat < 2 ^ 60) : (word b i).toNat = key b i.toNat := by
  rw [word, at8_eq, UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega), key]
theorem half_n (b) {i : UInt64} (h : i.toNat < 2 ^ 60) : (half b i).toNat = nat b i.toNat := by
  rw [half, at8_eq, lo32_n, UInt64.toNat_mul, show (4 : UInt64).toNat = 4 from rfl, Nat.mod_eq_of_lt (a := 4 * _) (by omega), nat, UInt64.toNat_toUInt32]
theorem nat_lt (a i) : nat a i < 2 ^ 32 := UInt32.toNat_lt _
theorem nat_pack {n} (f : Fin n → ℕ) (i : Fin n) (h : f i < 2 ^ 32) : nat (pack4 (.ofFn f)) i = f i := by
  have := chunk_at (Quick.Run.le_length 4) [] (List.ofFn f) i (a := f i) (by simp)
  rw [nat, UInt64.toNat_toUInt32, Quick.Run.rd8_toNat, Nat.mod_mod_of_dvd _ (by norm_num), ← Quick.Run.ofLE_take _ 4, pack4, Quick.Run.L_toByteArray, ← List.append_nil (List.flatMap ..), this,
    Quick.Run.ofLE_le, Nat.mod_eq_of_lt h]
theorem shr1 (w : UInt64) : (w >>> (1 : UInt64)).toNat = w.toNat / 2 := by simp [Nat.shiftRight_eq_div_pow]

structure Sorts {n : ℕ} (σ : Equiv.Perm (Fin n)) (keys : ByteArray) (q : ByteArray × ByteArray) : Prop where
  index : ∀ y : Fin n, nat q.1 y = 2 * σ y + key keys (σ y) % 2
  rank : ∀ x : Fin n, nat q.2 x = 2 * σ.symm x + key keys x % 2
variable (keys : ByteArray) {n : ℕ} (hn : n ≤ 2 ^ 26)
include hn
theorem plainly_ok (σ : Equiv.Perm (Fin n)) : Sorts σ keys (plainly keys σ) := ⟨fun y => nat_pack _ y (by omega), fun y => nat_pack _ y (by omega)⟩
theorem twice_n {y : ℕ} (hy : y < n) (w : UInt64) : (2 * y.toUInt64 + (w &&& 1)).toNat = 2 * y + w.toNat % 2 := by
  rw [UInt64.toNat_add, UInt64.toNat_mul, odd_n, to64 (by omega), show (2 : UInt64).toNat = 2 from rfl]; omega
theorem put_n {b : ByteArray} (hb : b.size = 4 * n + 16) {i : UInt64} (hi : i.toNat < n) (w) : (put4 b i w).size = 4 * n + 16 ∧ ∀ j, nat (put4 b i w) j = if j = i.toNat then w.toNat % 256 ^ 4 else nat b j := by
  have e : b.usize.toNat = b.size := USize.toNat_ofNat_of_lt_32 (by omega)
  have e4 : (4 * i).toNat = 4 * i.toNat := by rw [UInt64.toNat_mul, show (4 : UInt64).toNat = 4 from rfl]; omega
  have four (a j) : nat a j = bytes a 4 (4 * j) := by rw [nat, UInt64.toNat_toUInt32, Quick.Run.rd8_toNat, Nat.mod_mod_of_dvd _ (by norm_num), bytes_eq]; rfl
  unfold put4; split <;> rename_i h
  · have := room8 h
    refine ⟨(size_wr4 ..).trans hb, fun j => ?_⟩
    rw [four, four]; split
    · exact bytes_digits _ _ _ _ fun k _ => by rw [byte_wr4 (v := b.usize) (this.1.trans e4) (by omega), if_pos (by omega), show 4 * j + k - _ = k by omega]
    · exact bytes_congr _ _ fun k _ _ => by rw [byte_wr4 (v := b.usize) (this.1.trans e4) (by omega), if_neg (by omega)]
  · simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_shiftRight, USize.toNat_toUInt64, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftRight_eq_div_pow, UInt64.toNat_one, e, e4] at h; omega
theorem placed {pos val : UInt64 → UInt64} (h : ∀ y < n, (pos y.toUInt64).toNat < n ∧ ∀ y' < y, (pos y'.toUInt64).toNat ≠ (pos y.toUInt64).toNat) :
    ∀ y < n, nat (loop (fun y b => put4 b (pos y) (val y)) n.toUInt64 0 (zeros (4 * n + 16))) (pos y.toUInt64).toNat = (val y.toUInt64).toNat % 256 ^ 4 := by
  have e : n.toUInt64.toNat = n := to64 (by omega)
  suffices ∀ i b, b.size = 4 * n + 16 → (∀ y < i.toNat, nat b (pos y.toUInt64).toNat = (val y.toUInt64).toNat % 256 ^ 4) → ∀ y < n,
    nat (loop (fun y b => put4 b (pos y) (val y)) n.toUInt64 i b) (pos y.toUInt64).toNat = (val y.toUInt64).toNat % 256 ^ 4 from this _ _ (size_zeros _) (by simp)
  intro i b hb g
  fun_induction loop (fun y b => put4 b (pos y) (val y)) n.toUInt64 i b with
  | case1 i b l ih =>
    have := succ_n l
    have q := h i.toNat (by omega)
    rw [show i.toNat.toUInt64 = i by simp] at q
    refine ih (put_n hn hb q.1 _).1 fun y hy => ((put_n hn hb q.1 _).2 _).trans ?_
    rcases (by omega : y < i.toNat ∨ y = i.toNat) with c | rfl
    · rw [if_neg (q.2 y c), g y c]
    · simp
  | case2 i b l => exact fun y hy => g y (by have := mt UInt64.lt_iff_toNat_lt.2 l; omega)
theorem unsorted_ok : Sorts (1 : Equiv.Perm (Fin n)) keys (unsorted keys n) := by
  have (y : Fin n) : nat (unsorted keys n).1 y = 2 * y + key keys y % 2 := by
    have e : y.1.toUInt64.toNat = y := to64 (by omega)
    have := placed hn (pos := fun x => x) (val := fun x => 2 * x + (word keys x &&& 1)) (fun y _ => ⟨by rw [to64] <;> omega, fun _ _ => by rw [to64, to64] <;> omega⟩) y y.2
    rw [twice_n hn y.2, word_n _ (by omega), e] at this
    exact this.trans (by omega)
  exact ⟨this, this⟩
theorem sorted_ok : Sorts (Tuple.sort fun x : Fin n => key keys x) keys (sorted keys n) := by
  simp only [sorted]; split; swap; exact plainly_ok keys hn _
  rename_i g
  generalize quickly keys n = a at *
  replace g : allPar (fun n i => allFrom _ n i) _ _ = true := allTasks_iff.2 fun j hj => blocks_all (allTasks_iff.1 g j hj)
  simp only [Bool.and_eq_true, allPar_iff _ (by omega : 0 < 1048576) hn, decide_eq_true_eq, Bool.or_eq_true, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, odd_n] at g
  have h (y) (hy : y < n) : (nat a y / 2 < n ∧ key keys (nat a y / 2) % 2 = nat a y % 2) ∧ ((key keys (nat a y / 2) < key keys (nat a (y + 1) / 2) ∨ n ≤ y + 1) ∨
      key keys (nat a y / 2) = key keys (nat a (y + 1) / 2) ∧ nat a y / 2 < nat a (y + 1) / 2) := by
    have e : y.toUInt64.toNat = y := to64 (by omega)
    have e' : (y.toUInt64 + 1).toNat = y + 1 := by rw [UInt64.toNat_add, e]; simp; omega
    have s (i : UInt64) (hi : i.toNat < 2 ^ 60) : (half a i >>> (1 : UInt64)).toNat < 2 ^ 60 := by have := nat_lt a i.toNat; rw [shr1, half_n _ hi]; omega
    have := g y hy
    rwa [word_n _ (s _ (by omega)), word_n _ (s _ (by omega)), shr1, shr1, half_n _ (by omega), half_n _ (by omega), e, e', to64 (by omega)] at this
  let π (y : Fin n) : Fin n := ⟨nat a y / 2, (h y y.2).1.1⟩
  have mono : StrictMono fun y => toLex (key keys (π y), π y) := by
    cases n with
    | zero => exact fun a => a.elim0
    | succ n => exact Fin.strictMono_iff_lt_succ.2 fun y => Prod.Lex.toLex_lt_toLex.2 ((h y (by omega)).2.imp_left (·.resolve_right (by omega)))
  let σ := Equiv.ofBijective π (Finite.injective_iff_bijective.1 fun a b e => mono.injective (by simp only [e]))
  obtain e : σ = Tuple.sort fun x : Fin n => key keys x := Tuple.eq_sort_iff'.2 fun a b hab => mono hab
  rw [← e]
  refine ⟨fun y => ?_, σ.surjective.forall.2 fun y => ?_⟩ <;> have := h y y.2
  · show _ = 2 * (nat a y / 2) + key keys (nat a y / 2) % 2; dsimp only; omega
  · have e (y) (hy : y < n) : (half a y.toUInt64).toNat = nat a y := by rw [half_n _ (by rw [to64] <;> omega), to64 (by omega)]
    have q := placed hn (pos := fun y => half a y >>> (1 : UInt64)) (val := fun y => 2 * y + (half a y &&& 1)) (fun y hy => ⟨by rw [shr1, e y hy]; exact (h y hy).1.1, fun y' c => by
      rw [shr1, shr1, e y hy, e y' (c.trans hy)]; exact fun g => c.ne (congrArg Fin.val (σ.injective (a₁ := ⟨y', c.trans hy⟩) (a₂ := ⟨y, hy⟩) (Fin.ext g)))⟩) y y.2
    rw [shr1, twice_n hn y.2, e _ y.2] at q
    rw [σ.symm_apply_apply]; refine q.trans ?_; show _ = _ + key keys (nat a y / 2) % 2; omega
end KL.Sorting
