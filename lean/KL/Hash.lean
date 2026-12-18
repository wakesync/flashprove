-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Hash.lean: BLAKE2b on arrays, under the rule on work, and coins by number or as bytes. -/
import KL.Top
import KL.FileRun
import KL.WordOk
namespace KL.Hash
open KL.File FlashProve FlashProve.Compiler VerifiableInference Function
open Quick.Run (L push32 pushLE hIn rd8 rd32 short toDig hashW L_length L_push32 L_pushLE L_hIn L_toByteArray)

def pack : ℕ → BitString → Array UInt8 → Array UInt8
  | 0, _, acc => acc
  | n + 1, l, acc => pack n (l.drop 8) (acc.push (HashCore.byteOfBits l))
theorem pack_eq : ∀ n l acc, (pack n l acc).toList = acc.toList ++ (List.range n).map fun i => HashCore.byteOfBits (l.drop (8 * i))
  | 0, _, _ => by simp [pack]
  | n + 1, l, acc => by simp [pack, pack_eq n, List.range_succ_eq_map, comp_def, mul_add, add_comm]
@[noinline] def digest (d : HashCore.Dig) : Digest := HashCore.digestOfDig d
/-- The result under BLAKE2b, with the number of queries and of their bits. -/
def runBlake {α : Type} : DeterministicOracleAlgorithm α → ℕ × ℕ → α × ℕ × ℕ
  | .done result, n => (result, n)
  | .query input next, n => let len := input.length; runBlake (next (digest (HashCore.blake2b (pack (len / 8) input #[]).toList))) (n.1 + 1, n.2 + len)
theorem runBlake_eq {α : Type} (a : DeterministicOracleAlgorithm α) (n) : (runBlake a n).1 = a.evaluate blake2b := by
  induction a generalizing n with
  | done => rfl
  | query input next ih => simp only [runBlake, ih, pack_eq, DeterministicOracleAlgorithm.evaluate, blake2b_eq hashIsReference]; rfl

/-- How the tests of last numbers end. -/
def ends : List Bytes := (List.range' 1 32).map fun bits => littleEndian 8 (lastNumber bits) ++ [44]
def blake (rule : Bool) (x : ByteArray) : ByteArray :=
  if rule ∧ x.size = 41 ∧ L (cut x 32 9) ∈ ends then (runBlake ((Compiler.hash (L x)).underRule endRule) (0, 0)).1.toByteArray else push32 (.emptyWithCapacity 32) (hashW 2 x)
@[noinline] def blank32 : ByteArray := Word.zeros 32
@[inline] def written (d : HashCore.Dig4) : ByteArray := Word.write (Word.write (blank32.copySlice 0 (.emptyWithCapacity 32) 0 32) 0 d.w0 d.w1) 1 d.w2 d.w3
theorem written_eq (d) : written d = push32 (.emptyWithCapacity 32) d := by
  have s : (blank32.copySlice 0 (.emptyWithCapacity 32) 0 32).size = 32 := by decide +kernel
  have z : (written d).size = 32 := by rw [written, Word.size_put, Word.size_put, s]
  have e (b : ByteArray) (o) (h : o < (L b).length) : (L b)[o].toNat = Word.byte b o := by rw [Word.byte, Quick.Run.get!_eq, List.getD_eq_getElem _ _ h]
  refine Quick.Run.L_inj (List.ext_getElem (by rw [L_push32, L_length, z]; simp) fun o k _ => UInt8.toNat_inj.1 ((e _ o k).trans ?_))
  have h : o < 32 := k.trans_eq ((L_length _).trans z)
  have := d.w0.toNat_lt; have := d.w1.toNat_lt; have := d.w2.toNat_lt; have := d.w3.toNat_lt
  rw [written, Word.byte_put _ _ _ _ (by rw [Word.size_put, s]; decide) (by rw [Word.size_put, s]; decide), Word.byte_put _ _ _ _ (by rw [s]; decide) (by rw [s]; decide)]
  simp only [L_push32, show L (.emptyWithCapacity 32) = [] from rfl, List.nil_append, HashCore.Dig.bytes, ← littleEndian_eq, littleEndian, List.getElem_map, List.getElem_range, Quick.Run.toDig_toNat,
    Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, UInt64.toNat_zero, UInt64.toNat_one]
  interval_cases o <;> norm_num <;> omega
noncomputable def hashBy (rule : Bool) : Hash := if rule then endRule.on blake2b else blake2b
theorem under {α : Type} (h : Hash) (a : DeterministicOracleAlgorithm α) : (a.underRule endRule).evaluate h = a.evaluate (endRule.on h) := by
  induction a with
  | done => rfl
  | query input next ih => exact (evaluate_bind h _ _).trans (ih _)
theorem off {rule : Bool} {x : Bytes} (no : ¬ (rule ∧ x.length = 41 ∧ (x.drop 32).take 9 ∈ ends)) : (Compiler.hash x).evaluate (hashBy rule) = (HashCore.blake2b x).bytes := by
  have : hashBy rule (HashCore.bitsOfBytes x) = blake2b (HashCore.bitsOfBytes x) := by
    cases rule; rfl
    simp only [hashBy, if_true, HashRule.on, endRule]
    split; rfl
    rename_i bits e
    have e' := List.find?_some e
    replace e' : x = _ := HashCore.bitsOfBytes_injective (of_decide_eq_true e')
    generalize hs : stateOf _ = s at e'
    have : s.length = 32 := by simp [← hs, stateOf]
    refine (no ⟨rfl, ?_, List.mem_map.2 ⟨bits, List.mem_of_find?_eq_some e, ?_⟩⟩).elim <;> simp [e', tagged, this, List.take_of_length_le]
  rw [Compiler.hash_eq]; show (HashCore.digOfDigest (hashBy rule _)).bytes = _
  simp only [this, blake2b_eq hashIsReference, HashCore.digOfDigest_digestOfDig, HashCore.bytesOfBits_bitsOfBytes]
theorem blake_eq (rule x) : L (blake rule x) = (Compiler.hash (L x)).evaluate (hashBy rule) := by
  unfold blake; split <;> rename_i c
  · rw [L_toByteArray, runBlake_eq, under, hashBy, if_pos c.1]
  · rw [off (by rwa [L_length, ← L_cut]), L_push32, Quick.Run.hashW_eq]; rfl
/-- One of so many numbers from first on passes at the state h. -/
def found (h : @& HashCore.Dig4) (m : UInt64) : ℕ → ℕ → Bool
  | 0, _ => false
  | n + 1, first => if (short h first.toUInt64 44 41).w0 % m = 0 then true else found h m n (first + 1)
theorem found_eq {h : HashCore.Dig4} {bits : ℕ} (low : bits ≤ 32) : ∀ n first, (nonePasses bits (toDig h).bytes n first).evaluate blake2b = !found h (2 ^ bits : ℕ).toUInt64 n first
  | 0, _ => rfl
  | n + 1, first => by
    have a : number ((Compiler.hash (tagged 44 ((toDig h).bytes ++ littleEndian 8 first))).evaluate blake2b) = (toDig (short h first.toUInt64 44 41)).toNat := by
      rw [Quick.Run.short8 _ _ _ 44 first rfl rfl]
      exact (congrArg number (off (rule := false) (by simp))).trans ((Quick.Run.ofLE_le ..).trans (Nat.mod_eq_of_lt (BitVec.isLt _)))
    have b : (2 ^ bits : ℕ).toUInt64.toNat = 2 ^ bits := Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (show bits < 64 by omega))
    have c (w : HashCore.Dig4) : (toDig w).toNat % 2 ^ bits = 0 ↔ w.w0 % (2 ^ bits : ℕ).toUInt64 = 0 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_mod, b, ← Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show bits ≤ 64 by omega)), show (toDig w).toNat % 2 ^ 64 = w.w0.toNat by have := w.w0.toNat_lt; rw [Quick.Run.toDig_toNat]; omega]; rfl
    refine (evaluate_bind ..).trans ?_
    simp only [a, c, found]; split
    exacts [rfl, found_eq low n _]
/-- A smaller number passes, if this is the test of a last one. -/
def beaten (x : ByteArray) : Bool := ∀ bits ∈ List.range' 1 32, L (cut x 32 9) = littleEndian 8 (lastNumber bits) ++ [44] → found (rd32 x 0) (2 ^ bits : ℕ).toUInt64 (lastNumber bits) 0
theorem beaten_eq {rule x} (yes : beaten x) : blake rule x = push32 (.emptyWithCapacity 32) (hashW 2 x) := by
  refine Quick.Run.L_inj ((blake_eq rule x).trans (.trans ?_ (blake_eq false x).symm))
  cases rule; rfl
  rw [Compiler.hash_eq]; refine congrArg (fun d => (HashCore.digOfDigest d).bytes) (show (endRule _).evaluate blake2b = blake2b _ from ?_)
  unfold endRule; split; rfl
  rename_i bits e
  have e' := List.find?_some e
  replace e' : L x = _ := HashCore.bitsOfBytes_injective (of_decide_eq_true e')
  generalize hs : stateOf _ = s at e' ⊢
  have : s.length = 32 := by simp [← hs, stateOf]
  have m := List.mem_of_find?_eq_some e
  have k := of_decide_eq_true yes bits m (by simp [L_cut, e', tagged, this, List.take_of_length_le])
  obtain rfl : (toDig (rd32 x 0)).bytes = s := by rw [Quick.Run.rd32_eq, show List.take 32 _ = s by simp [e', tagged, this], Quick.Run.bytes_ofBytes _ this]
  refine (evaluate_bind ..).trans ?_
  rw [found_eq (by have := List.mem_range'_1.1 m; omega), k]; rfl
/-- All ends begin with the byte 255. -/
def blakeFast (rule : Bool) (x : ByteArray) : ByteArray :=
  if x.size = 64 then written (Quick.Run.nodeW 2 (rd32 x 0) (rd32 x 32)) else if x.size = 41 ∧ x.get! 32 = 255 then if rule && beaten x then written (hashW 2 x) else blake rule x else written (hashW 2 x)
@[csimp] theorem blake_fast : @blake = @blakeFast := by
  funext rule x
  simp only [blakeFast, written_eq]; split_ifs with a b c; swap; exact beaten_eq (Bool.and_eq_true_iff.1 c).2; swap; rfl
  · rw [blake, if_neg (by omega)]
    refine Quick.Run.L_inj ?_
    rw [← L_length] at a
    rw [L_push32, L_push32, Quick.Run.nodeW_eq, Quick.Run.hashW_eq, Quick.Run.rd32_eq, Quick.Run.rd32_eq, HashCore.nodeInput, Quick.Run.bytes_ofBytes _ (by simp only [List.length_take, List.length_drop]; omega),
      Quick.Run.bytes_ofBytes _ (by simp only [List.length_take, List.length_drop]; omega), List.take_of_length_le (l := List.drop 32 _) (by simp only [List.length_drop]; omega), List.drop_zero, List.take_append_drop]
  · refine if_neg fun c => b ⟨c.2.1, ?_⟩
    have := (by decide +kernel : ∀ e ∈ ends, e[0]? = some 255) _ c.2.2
    rw [Quick.Run.get!_eq, List.getD_eq_getElem?_getD, show (L x)[32]? = _ by simpa [L_cut] using this]; rfl
def coin (rule : Bool) (state : ByteArray) (count i : ℕ) : ℕ :=
  if i < count then if state.size = 32 then (toDig (short (rd32 state 0) i.toUInt64 8 41)).toNat else number (L (blake rule (hIn 8 (pushLE state 8 i)))) else 0
theorem coin_eq (rule state count i) : coin rule state count i = if i < count then number ((Cell.value (L state) (.place i)).evaluate (hashBy rule)) else 0 := by
  unfold coin; refine if_congr .rfl ?_ rfl; split <;> rename_i c
  · rw [← L_length] at c
    rw [Quick.Run.short8 _ _ _ 8 i rfl rfl, Quick.Run.rd32_eq, List.drop_zero, List.take_of_length_le c.le, Quick.Run.bytes_ofBytes _ c, Cell.value, off]
    · exact ((Quick.Run.ofLE_le ..).trans (Nat.mod_eq_of_lt (BitVec.isLt _))).symm
    · simp [ends, tagged, c, List.take_of_length_le]
  · rw [blake_eq, L_hIn, L_pushLE]; rfl

/-! ## Tables -/

/-- The values at lo, lo + 1, .., in up to 2 ^ depth tasks. -/
def fillC (h : @& HashCore.Dig4) : (n lo : ℕ) → ByteArray → ByteArray
  | 0, _, acc => acc
  | n + 1, lo, acc => fillC h n (lo + 1) (push32 acc (short h lo.toUInt64 8 41))
def fillQ (h : HashCore.Dig4) (n lo : ℕ) (acc : ByteArray) : ByteArray := Quick.Run.cellsGoQ 2 .places h 0 n lo acc
@[csimp] theorem fillQ_eq : @fillC = @fillQ := by
  funext h n lo acc; rw [fillQ, Quick.Run.cellsGoQ_eq]
  induction n generalizing lo acc with
  | zero => rfl
  | succ n ih => exact ih ..
def bulkC (h : HashCore.Dig4) : (depth lo n : ℕ) → ByteArray → ByteArray
  | d + 1, lo, n, acc => if n < 4096 then fillC h n lo acc else
    let m := n / (d + 2); let t := Task.spawn (prio := .max) fun _ => fillC h m (lo + (n - m)) (.emptyWithCapacity (32 * m)); bulkC h d lo (n - m) acc ++ t.get
  | 0, lo, n, acc => fillC h n lo acc
theorem L_fillC (h) : ∀ n lo acc, L (fillC h n lo acc) = L acc ++ (List.range' lo n).flatMap fun i => (toDig (short h i.toUInt64 8 41)).bytes
  | 0, _, _ => (List.append_nil _).symm
  | n + 1, _, _ => by rw [fillC, L_fillC h n, L_push32, List.range'_succ, List.flatMap_cons, List.append_assoc]
theorem L_bulkC (h) : ∀ d lo n acc, L (bulkC h d lo n acc) = L (fillC h n lo acc)
  | 0, _, _, _ => rfl
  | d + 1, lo, n, acc => by
    rw [bulkC]; split; rfl
    simp only [Task.spawn, Quick.Run.L_append, L_bulkC h d, L_fillC]
    conv_rhs => rw [← Nat.sub_add_cancel (Nat.div_le_self n (d + 2)), ← List.range'_append_1, List.flatMap_append, ← List.append_assoc]
    rfl
@[inline] def digit (d r w : UInt64) : UInt64 := (((r <<< 32 + w >>> 32) % d) <<< 32 + (w &&& 0xFFFFFFFF)) % d
/-- String i of an array, mod d. -/
@[inline] def rem (b : @& ByteArray) (i d : ℕ) : ℕ := let w := rd32 b (32 * i)
  if 0 < d ∧ d < 4294967296 then let e := d.toUInt64; (digit e (digit e (digit e (digit e 0 w.w3) w.w2) w.w1) w.w0).toNat else (toDig w).toNat % d
theorem digit_n {d r : UInt64} (w) (h : 0 < d.toNat ∧ d.toNat < 4294967296) (hr : r.toNat < d.toNat) {x} (e : r.toNat = x % d.toNat) :
    (digit d r w).toNat < d.toNat ∧ (digit d r w).toNat = (w.toNat + 2 ^ 64 * x) % d.toNat := by
  have := w.toNat_lt; have m := Nat.mod_lt (r.toNat * 2 ^ 32 + w.toNat / 2 ^ 32) h.1
  have : (digit d r w).toNat = ((r.toNat * 2 ^ 32 + w.toNat / 2 ^ 32) % d.toNat * 2 ^ 32 + w.toNat % 2 ^ 32) % d.toNat := by
    simp only [digit, UInt64.toNat_mod, UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, Word.lo32_n, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (a := r.toNat * _) (by omega), Nat.mod_eq_of_lt (a := r.toNat * _ + _) (by omega), Nat.mod_eq_of_lt (a := _ % _ * _) (by omega), Nat.mod_eq_of_lt (a := _ % _ * _ + _) (by omega)]
  refine ⟨this ▸ Nat.mod_lt _ h.1, this.trans ?_⟩
  rw [e, show w.toNat + 2 ^ 64 * x = (x * 2 ^ 32 + w.toNat / 2 ^ 32) * 2 ^ 32 + w.toNat % 2 ^ 32 by omega]
  exact ((Nat.mod_modEq ..).trans (((Nat.mod_modEq ..).mul_right _).add_right _)).mul_right _ |>.add_right _
theorem rem_eq (b i d) : rem b i d = (toDig (rd32 b (32 * i))).toNat % d := by
  simp only [rem]; split; swap; rfl
  have e : d.toUInt64.toNat = d := KL.Run.to64 (by omega)
  generalize rd32 b _ = w, d.toUInt64 = D at *; subst e
  have h0 := digit_n w.w3 ‹_› (r := 0) (x := 0) (by simp; omega) rfl
  have h1 := digit_n w.w2 ‹_› h0.1 h0.2; have h2 := digit_n w.w1 ‹_› h1.1 h1.2
  rw [(digit_n w.w0 ‹_› h2.1 h2.2).2, toDig, Quick.Run.digOf_toNat]
  refine congrArg (· % _) ?_; simp only [Nat.shiftLeft_eq]; omega
@[noinline, never_extract] def kD : UInt64 := 38654705665
@[noinline] def slowCoin (w : HashCore.Dig4) : Word.W := coinW (toDig w).toNat
open Word in
/-- The coin of a string, on words but for rare carries. -/
@[inline] def coinOfWords (w : HashCore.Dig4) : W := let k := macH w.w2 kD w.w0 0; let u := macH w.w3 kD w.w1 k; let a := macL w.w2 kD w.w0 0; let b := macL w.w3 kD w.w1 k
  if h : b < 0xFFFFFFFFFFFF0000 then ⟨macL u kD a 2, b + (macH u kD a 2 &&& 0xFFF), by
    have := UInt64.lt_iff_toNat_lt.1 h; have := (macL u kD a 2).toNat_lt; have := Nat.and_le_right (n := (macH u kD a 2).toNat) (m := 0xFFF)
    rw [UInt64.toNat_add, UInt64.toNat_and]; simp at *; omega⟩ else slowCoin w
open Word in
theorem coinOfWords_eq (w) : coinOfWords w = coinW (toDig w).toNat := by
  simp only [coinOfWords]; split; swap; rfl
  rename_i h
  have h := UInt64.lt_iff_toNat_lt.1 h
  have := w.w0.toNat_lt; have := w.w1.toNat_lt; have := w.w2.toNat_lt; have := w.w3.toNat_lt
  have h1 := mac_n w.w2 kD w.w0 0; have h2 := mac_n w.w3 kD w.w1 (macH w.w2 kD w.w0 0); have h3 := mac_n (macH w.w3 kD w.w1 (macH w.w2 kD w.w0 0)) kD (macL w.w2 kD w.w0 0) 2
  refine W.ext ?_
  rw [coinW, val_ofNat, toDig, Quick.Run.digOf_toNat, W.val, UInt64.toNat_add, UInt64.toNat_and, show (0xFFF : UInt64).toNat = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.shiftLeft_eq, show kD.toNat = 38654705665 from rfl, UInt64.toNat_zero, show (2 : UInt64).toNat = 2 from rfl, show (0xFFFFFFFFFFFF0000 : UInt64).toNat = 0xFFFFFFFFFFFF0000 from rfl] at *
  generalize (macH (macH w.w3 kD w.w1 _) kD _ 2).toNat = i, (macL (macH w.w3 kD w.w1 _) kD _ 2).toNat = g, (macH w.w3 kD w.w1 _).toNat = e, (macL w.w3 kD w.w1 _).toNat = c at *
  have : e < 2 ^ 37 := by omega
  have : i < 2 ^ 12 := by omega
  rw [show w.w0.toNat + _ + _ + _ = g + 2 ^ 64 * (c + i) - 2 + 340282366920938463463374607393113505791 * (w.w2.toNat + 2 ^ 64 * w.w3.toNat + e) by omega, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (a := _ - 2) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega
def drawn (rule : Bool) (state : ByteArray) (count : ℕ) : Drawn where
  num := coin rule state count
  bytes lo n := if state.size = 32 ∧ lo + n ≤ count then bulkC (rd32 state 0) 15 lo n (.emptyWithCapacity (32 * n)) else ({ num := coin rule state count } : Drawn).bytes lo n
  ok lo n := by
    split <;> rename_i c
    · rw [L_bulkC, L_fillC]
      refine List.flatMap_congr fun i hi => ?_
      rw [coin, if_pos (by have := List.mem_range'_1.1 hi; omega), if_pos c.1, HashCore.Dig.bytes, littleEndian_eq]
    · exact L_toByteArray _
  rems lo n d := if state.size = 32 ∧ lo + n ≤ count then let b := bulkC (rd32 state 0) 15 lo n (.emptyWithCapacity (32 * n)); KL.Run.pushAll (fun i => rem b i (d i)) n 0 (.mkEmpty n)
    else ({ num := coin rule state count } : Drawn).rems lo n d
  rems_ok lo n d := by
    split; swap; rfl
    rename_i c
    rw [← Array.toList_inj, KL.Run.pushAll_eq]
    simp only [Array.toList_map, Array.toList_range, zero_add]
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    have := chunk_at (f := fun i : ℕ => (toDig (short (rd32 state 0) i.toUInt64 8 41)).bytes) (k := 32) (fun _ => Quick.Run.le_length ..) [] (List.range' lo n) i (a := lo + i) (by rw [List.getElem?_range' hi]; simp)
    rw [rem_eq, Quick.Run.rd32_eq, L_bulkC, L_fillC, coin, if_pos (by omega), if_pos c.1]
    rw [List.append_nil] at this
    erw [List.nil_append, this]
    generalize toDig _ = x
    rw [HashCore.Dig.ofBytes, HashCore.Dig.bytes, Quick.Run.ofLE_le, BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt x.isLt]
  coins lo n := if state.size = 32 ∧ lo + n ≤ count then let h := rd32 state 0; KL.Run.pushAll (fun i => coinOfWords (short h (lo + i).toUInt64 8 41)) n 0 (.mkEmpty n)
    else ({ num := coin rule state count } : Drawn).coins lo n
  coins_ok lo n := by
    split; swap; rfl
    rename_i c
    rw [← Array.toList_inj, KL.Run.pushAll_eq]
    simp only [Array.toList_map, Array.toList_range, zero_add, coinOfWords_eq]
    exact List.map_congr_left fun i hi => by rw [coin, if_pos (by have := List.mem_range.1 hi; omega), if_pos c.1]
end KL.Hash
