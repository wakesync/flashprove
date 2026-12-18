-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ThirdWord.lean: G on two words, its products, and powers of T by tables. -/
import KL.ThirdClmul
import KL.ThirdField
import KL.RunNest
namespace KL.Third
open HashCore Clmul Finset Function Run

/-- An element of G. -/
structure Y where
  (lo hi : UInt64) (ok : hi.toNat < 2 ^ 63)
deriving DecidableEq
@[noinline, never_extract] def low63 : UInt64 := 0x7FFFFFFFFFFFFFFF
theorem low63_nat (a : UInt64) : (a &&& low63).toNat = a.toNat % 2 ^ 63 := by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 63
/-- Two words, without bit 127. -/
@[inline] def Y.of (a b : UInt64) : Y := ⟨a, b &&& low63, by rw [low63_nat]; omega⟩
@[inline] def Y.add (a b : Y) : Y := ⟨a.lo ^^^ b.lo, a.hi ^^^ b.hi, by rw [UInt64.toNat_xor]; exact Nat.xor_lt_two_pow a.ok b.ok⟩
@[inline] def Y.mulIn (a b : Y) : Y :=
  let p := Late.cl a.lo b.lo; let q := Late.cl a.hi b.hi; let m := (Late.cl (a.lo ^^^ a.hi) (b.lo ^^^ b.hi)).add (p.add q)
  let p1 := p.hi ^^^ m.lo; let p2 := q.lo ^^^ m.hi
  let h1 := (p2 >>> 63) ^^^ (q.hi <<< 1); let s := (p1 >>> 63) ^^^ (p2 <<< 1) ^^^ h1
  .of (p.lo ^^^ s ^^^ (s <<< 63)) (p1 ^^^ h1 ^^^ (s >>> 1))
@[noinline] def Y.mul (a b : @& Y) : Y := a.mulIn b
@[always_inline] instance : Add Y := ⟨Y.add⟩
@[always_inline] instance : Sub Y := ⟨Y.add⟩
@[always_inline] instance : Mul Y := ⟨Y.mul⟩
instance : Zero Y := ⟨⟨0, 0, by decide⟩⟩
instance : One Y := ⟨⟨1, 0, by decide⟩⟩
instance : IntCast Y := ⟨fun z => if z % 2 = 1 then 1 else 0⟩
theorem xor_ok {h : UInt64} (ok : h.toNat < 2 ^ 63) (a : Y) : (h ^^^ a.hi).toNat < 2 ^ 63 := by rw [UInt64.toNat_xor]; exact Nat.xor_lt_two_pow ok a.ok
/-- Sums whose running total stays in words. -/
@[specialize] def gather {ι : Type} (next : ι → ι) (g : ι → Y) : ℕ → ι → (l h : UInt64) → h.toNat < 2 ^ 63 → Y
  | 0, _, l, h, ok => ⟨l, h, ok⟩
  | n + 1, i, l, h, ok => let a := g i; gather next g n (next i) (l ^^^ a.lo) (h ^^^ a.hi) (xor_ok ok a)
@[always_inline] instance : Loops Y := { Loops.plain with
  sum g n lo := gather (· + 1) g n lo 0 0 (by decide)
  dot g h n := gather (· + 1) (fun i => (g i).mulIn (h i)) n 0 0 0 (by decide)
  sum64 g n := gather (· + 1) g n.toNat 0 0 0 (by decide)
  dot64 g h n := gather (· + 1) (fun i => (g i).mulIn (h i)) n.toNat 0 0 0 (by decide) }
theorem gather_nat (g : ℕ → Y) : ∀ n i l h ok, gather (· + 1) g n i l h ok = sumFrom g n i ⟨l, h, ok⟩
  | 0, _, _, _, _ => rfl
  | n + 1, _, _, _, _ => gather_nat g n ..
theorem gather_word (g : UInt64 → Y) : ∀ n (i : ℕ) l h ok, gather (· + 1) g n i.toUInt64 l h ok = sumFrom (g ·.toUInt64) n i ⟨l, h, ok⟩
  | 0, _, _, _, _ => rfl
  | n + 1, i, _, _, _ => by rw [gather, show i.toUInt64 + 1 = (i + 1).toUInt64 by simp]; exact gather_word g n ..
theorem loops : Loops.Ok Y := have p : @Loops.Ok Y _ _ _ _ .plain := inferInstance
  ⟨fun _ _ _ => gather_nat .., fun _ _ _ => gather_nat .., fun _ _ _ => rfl, fun g _ _ => gather_word g _ 0 .., fun _ _ _ _ => gather_word _ _ 0 .., fun _ _ => rfl, fun _ _ => rfl, p.get, fun _ _ _ _ => rfl⟩
@[inline] def Y.word (a : Y) (h : ℕ) : UInt64 := if h = 0 then a.lo else a.hi
def Y.T : Y := ⟨2, 0, by decide⟩
def Y.g (a : Y) : Gf := .ofNat (a.lo.toNat + 2 ^ 64 * a.hi.toNat)
theorem Y.g_nat (a : Y) : a.g.toNat = a.lo.toNat + 2 ^ 64 * a.hi.toNat := by
  have := a.lo.toNat_lt; have := a.ok; rw [g, Gf.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
theorem Y.g_inj : Injective Y.g := fun a b h => by
  have := a.lo.toNat_lt; have := b.lo.toNat_lt; have e := congrArg Gf.toNat h
  rw [g_nat, g_nat] at e
  cases a; cases b; simp only [Y.mk.injEq, ← UInt64.toNat_inj] at *; omega
theorem Y.of_g (a b : UInt64) : (Y.of a b).g = Gf.ofWords a.toNat b.toNat := by rw [g, Gf.ofWords, Nat.mod_eq_of_lt a.toNat_lt, ← low63_nat]; rfl
theorem Y.g_pv (a : Y) : a.g = uv Gf.T a.lo + Gf.T ^ 64 * uv Gf.T a.hi := by
  have := a.lo.toNat_lt; have := a.ok
  rw [g, Gf.ofNat_bits, ← pv_bits, Nat.mod_eq_of_lt (by omega), add_comm, pv_split _ _ _ _ a.lo.toNat_lt, add_comm]; rfl
theorem Y.g_add (a b : Y) : (a + b).g = a.g + b.g := by
  rw [g_pv, g_pv, g_pv]; show uv _ (_ ^^^ _) + _ * uv _ (_ ^^^ _) = _; rw [uv_xor, uv_xor]; ring
theorem shr (x k : UInt64) (n : ℕ) (h : k.toNat % 64 = n) : (x >>> k).toNat = x.toNat / 2 ^ n := by rw [UInt64.toNat_shiftRight, h, Nat.shiftRight_eq_div_pow]
theorem reduced {t a0 a1 b0 b1 p0 p1 q0 q1 m0 m1 x1 x2 x1h x2l x2h q1l h s sl sh r : Gf} (root : t ^ 127 = t ^ 63 + 1) (e1 : p0 + t ^ 64 * p1 = a0 * b0) (e2 : q0 + t ^ 64 * q1 = a1 * b1)
    (e3 : m0 + t ^ 64 * m1 = (a0 + a1) * (b0 + b1)) (l2 : t ^ 1 * x2 = x2l + t ^ 64 * x2h) (l3 : t ^ 1 * q1 = q1l + t ^ 64 * 0) (l4 : t ^ 63 * s = sl + t ^ 64 * sh)
    (k1 : p1 + (m0 + (p0 + q0)) = x1) (k2 : q0 + (m1 + (p1 + q1)) = x2) (k3 : x2h + q1l = h) (k4 : x1h + x2l + h = s) (t1 : x1 + h + sh = r + t ^ 63 * (x1h + 0 + 0)) :
    p0 + s + sl + t ^ 64 * r = (a0 + t ^ 64 * a1) * (b0 + t ^ 64 * b1) := by
  have two : (2 : Gf) = 0 := CharTwo.two_eq_zero
  have n (x : Gf) : -x = x := CharTwo.neg_eq x
  subst k1 k2 k3 k4
  have a := eq_sub_of_add_eq l2.symm; have b := eq_sub_of_add_eq l3.symm; have c := eq_sub_of_add_eq l4.symm; have d := eq_sub_of_add_eq t1.symm
  have e := eq_sub_of_add_eq e1; have f := eq_sub_of_add_eq e2; have g := eq_sub_of_add_eq e3
  subst a b c d e f g
  grind
theorem Y.g_mulIn (a b : Y) : (a.mulIn b).g = a.g * b.g := by
  have hq := cl_hi a.ok b.ok
  have e1 := wv_cl Gf.T a.lo b.lo; have e2 := wv_cl Gf.T a.hi b.hi; have e3 := wv_cl Gf.T (a.lo ^^^ a.hi) (b.lo ^^^ b.hi)
  rw [g_pv a, g_pv b, g_pv, mulIn]
  generalize Late.cl a.lo b.lo = p, Late.cl a.hi b.hi = q, Late.cl (a.lo ^^^ a.hi) (b.lo ^^^ b.hi) = m at *
  simp only [wv, uv_xor] at e1 e2 e3
  have left (x : UInt64) := uv_shift Gf.T x 1 63 1 rfl rfl (by omega)
  have top (x : UInt64) : uv Gf.T x = uv Gf.T (x &&& low63) + Gf.T ^ 63 * uv Gf.T (x >>> 63) := by
    rw [uv, uv, uv, low63_nat, shr x 63 63 rfl, add_comm, ← pv_split _ _ _ _ (Nat.mod_lt _ (by positivity))]
    exact congrArg _ (Nat.div_add_mod _ _).symm
  have none (x : UInt64) (h : x.toNat < 2 ^ 63) : x >>> 63 = 0 := UInt64.toNat_inj.1 (by rw [shr x 63 63 rfl]; exact Nat.div_eq_of_lt h)
  have z : uv Gf.T 0 = 0 := pv_zero _
  simp only [Y.of, Bf.Wd.add]
  generalize e4 : p.hi ^^^ (m.lo ^^^ (p.lo ^^^ q.lo)) = p1, e5 : q.lo ^^^ (m.hi ^^^ (p.hi ^^^ q.hi)) = p2
  have k1 := congrArg (uv Gf.T) e4; have k2 := congrArg (uv Gf.T) e5
  have l2 := left p2; have l3 := left q.hi
  rw [none q.hi (by omega), z] at l3
  have b1 : ((p2 >>> 63) ^^^ (q.hi <<< 1)).toNat < 2 ^ 63 := by
    have := p2.toNat_lt
    rw [UInt64.toNat_xor, shr p2 63 63 rfl, UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, show (1 : UInt64).toNat % 64 = 1 from rfl]
    exact Nat.xor_lt_two_pow (by omega) (by omega)
  generalize e6 : (p2 >>> 63) ^^^ (q.hi <<< 1) = h1 at *
  generalize e7 : (p1 >>> 63) ^^^ (p2 <<< 1) ^^^ h1 = s
  have k3 := congrArg (uv Gf.T) e6; have k4 := congrArg (uv Gf.T) e7
  have l4 := uv_shift Gf.T s 63 1 63 rfl rfl (by omega)
  have t1 := top (p1 ^^^ h1 ^^^ (s >>> 1))
  have b2 : (s >>> 1).toNat < 2 ^ 63 := by have := s.toNat_lt; rw [shr s 1 1 rfl]; omega
  rw [UInt64.shiftRight_xor, UInt64.shiftRight_xor, none h1 b1, none _ b2] at t1
  simp only [uv_xor, z] at k1 k2 k3 k4 t1 ⊢
  exact reduced Gf.T_root e1 e2 e3 l2 l3 l4 k1 k2 k3 k4 t1
@[simp] theorem Y.g_mul (a b : Y) : (a * b).g = a.g * b.g := g_mulIn a b
@[simp] theorem Y.mulIn_eq (a b : Y) : a.mulIn b = a * b := rfl
@[simp] theorem Y.g_zero : (0 : Y).g = 0 := by decide
@[simp] theorem Y.g_one : (1 : Y).g = 1 := by decide
@[simp] theorem Y.g_T : Y.T.g = Gf.T := by decide
theorem odd_cast (z : ℤ) : (if z % 2 = 1 then 1 else 0 : Gf) = z := by
  conv_rhs => rw [← Int.emod_add_mul_ediv z 2]
  rcases Int.emod_two_eq_zero_or_one z with h | h <;> simp [h, CharTwo.two_eq_zero]
noncomputable instance ring : CommRing Y :=
  letI : Neg Y := ⟨id⟩; letI : SMul ℕ Y := ⟨fun n a => if n % 2 = 1 then a else 0⟩; letI : SMul ℤ Y := ⟨fun n a => if n % 2 = 1 then a else 0⟩
  letI : Pow Y ℕ := ⟨fun a n => npowRec n a⟩; letI : NatCast Y := ⟨fun n => ((n : ℤ) : Y)⟩
  have c (z : ℤ) : (z : Y).g = z := (apply_ite Y.g ..).trans (by rw [Y.g_one, Y.g_zero]; exact odd_cast z)
  have s (z : ℤ) (a : Y) : (if z % 2 = 1 then a else 0).g = z • a.g := by rw [zsmul_eq_mul, ← odd_cast]; split <;> simp
  Injective.commRing Y.g Y.g_inj Y.g_zero Y.g_one Y.g_add Y.g_mul (fun _ => rfl) Y.g_add (fun n a => by rw [← natCast_zsmul, ← s]; exact congrArg _ (if_congr (by omega) rfl rfl)) s
    (fun a n => by show (npowRec n a).g = _; induction n with | zero => exact Y.g_one | succ n ih => rw [npowRec, Y.g_mul, ih, pow_succ]) (fun n => (c n).trans (Int.cast_natCast n)) c
noncomputable def same : Y →+* Gf := ⟨⟨⟨Y.g, Y.g_one⟩, Y.g_mul⟩, Y.g_zero, Y.g_add⟩

/-- T ^ (b 256 ^ i) at 256 i + b, i < 16. -/
def steps : Array Y := (Nat.fold 16 (fun _ _ (s : Array Y × Y) => (geo s.2 256 1 s.1, power s.2 256)) (#[], Y.T)).1
@[inline] def byte (a : UInt64) (i : UInt64) (o : UInt64) (acc : Y) : Y := let b := (a >>> i) &&& 255; if b = 0 then acc else acc * rd steps (o + b) 1
@[inline] def eight (a : UInt64) (o : UInt64) (acc : Y) : Y := if a = 0 then acc else
  byte a 56 (o + 1792) (byte a 48 (o + 1536) (byte a 40 (o + 1280) (byte a 32 (o + 1024) (byte a 24 (o + 768) (byte a 16 (o + 512) (byte a 8 (o + 256) (byte a 0 o acc)))))))
/-- T ^ (a + 2 ^ 64 b). -/
def powT (a b : UInt64) : Y := eight b 2048 (eight a 0 1)
theorem g_power (a : Y) (n) : (power a n).g = a.g ^ n := (congrArg Y.g (@power_eq Y _ _ loops a n)).trans (map_pow same a n)
theorem geo_list (b : Y) : ∀ n x acc, (geo b n x acc).toList.map Y.g = acc.toList.map Y.g ++ (List.range n).map (x.g * b.g ^ ·)
  | 0, _, _ => by simp [geo]
  | n + 1, x, acc => by rw [geo, geo_list b n, List.range_succ_eq_map]; simp [pow_succ', mul_assoc]
theorem steps_list : steps.toList.map Y.g = (List.range (256 * 16)).map fun j => Gf.T ^ (j % 256 * 256 ^ (j / 256)) := by
  have (n : ℕ) : let s := Nat.fold n (fun _ _ (s : Array Y × Y) => (geo s.2 256 1 s.1, power s.2 256)) (#[], Y.T)
      s.1.toList.map Y.g = (List.range (256 * n)).map (fun j => Gf.T ^ (j % 256 * 256 ^ (j / 256))) ∧ s.2.g = Gf.T ^ 256 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.fold_succ]
      generalize Nat.fold n _ _ = s at ih ⊢
      refine ⟨?_, by rw [g_power, ih.2, ← pow_mul, pow_succ]⟩
      rw [geo_list, ih.1, ih.2, mul_add, mul_one, List.range_add, List.map_append, List.map_map]
      refine congrArg _ (List.map_congr_left fun j h => ?_)
      have := List.mem_range.1 h
      rw [comp, Y.g_one, one_mul, Nat.mul_add_mod, Nat.mul_add_div (show 0 < 256 by decide), Nat.mod_eq_of_lt this, Nat.div_eq_of_lt this, add_zero, ← pow_mul, mul_comm]
  exact (this 16).1
theorem rd_list {S : Array Y} {N : ℕ} {f : ℕ → Gf} (h : S.toList.map Y.g = (List.range N).map f) (small : N < 2 ^ 32) (j : UInt64) (lt : j.toNat < N) : (rd S j 1).g = f j.toNat := by
  have size : S.size = N := by simpa using congrArg List.length h
  have := congrArg (·[j.toNat]?) h
  simp only [List.getElem?_map, Array.getElem?_toList, List.getElem?_range lt, Array.getElem?_eq_getElem (size ▸ lt), Option.map_some, Option.some.injEq] at this
  rw [rd_eq (by omega), Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (size ▸ lt), Option.getD_some, this]
theorem byte_g (a i o : UInt64) (acc : Y) (n k : ℕ) (hi : i.toNat % 64 = n) (ho : o.toNat = 256 * k) (hk : k < 16) : (byte a i o acc).g = acc.g * Gf.T ^ (a.toNat / 2 ^ n % 256 * 256 ^ k) := by
  have b : ((a >>> i) &&& 255).toNat = a.toNat / 2 ^ n % 256 := by rw [UInt64.toNat_and, shr a i n hi]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
  simp only [byte]
  split
  · rename_i z; rw [← b, z]; simp
  · have e : (o + ((a >>> i) &&& 255)).toNat = 256 * k + a.toNat / 2 ^ n % 256 := by rw [UInt64.toNat_add, b, ho]; omega
    rw [Y.g_mul, rd_list steps_list (by decide) _ (by omega), e]
    generalize a.toNat / 2 ^ n = x
    rw [show (256 * k + x % 256) % 256 = x % 256 by omega, show (256 * k + x % 256) / 256 = k by omega]
theorem digits8 (x y : ℕ) (h : x < 2 ^ 64) : x / 2 ^ 0 % 256 * y + (x / 2 ^ 8 % 256 * (y * 256 ^ 1) + (x / 2 ^ 16 % 256 * (y * 256 ^ 2) + (x / 2 ^ 24 % 256 * (y * 256 ^ 3) + (x / 2 ^ 32 % 256 * (y * 256 ^ 4) +
    (x / 2 ^ 40 % 256 * (y * 256 ^ 5) + (x / 2 ^ 48 % 256 * (y * 256 ^ 6) + x / 2 ^ 56 % 256 * (y * 256 ^ 7))))))) = x * y := by
  have e : x / 2 ^ 0 % 256 + (x / 2 ^ 8 % 256 * 256 ^ 1 + (x / 2 ^ 16 % 256 * 256 ^ 2 + (x / 2 ^ 24 % 256 * 256 ^ 3 + (x / 2 ^ 32 % 256 * 256 ^ 4 +
    (x / 2 ^ 40 % 256 * 256 ^ 5 + (x / 2 ^ 48 % 256 * 256 ^ 6 + x / 2 ^ 56 % 256 * 256 ^ 7)))))) = x := by omega
  refine Eq.trans ?_ (congrArg (· * y) e)
  generalize x / 2 ^ 0 % 256 = a, x / 2 ^ 8 % 256 = b, x / 2 ^ 16 % 256 = c, x / 2 ^ 24 % 256 = d, x / 2 ^ 32 % 256 = f, x / 2 ^ 40 % 256 = g, x / 2 ^ 48 % 256 = i, x / 2 ^ 56 % 256 = j
  ring
attribute [local irreducible] byte steps in
theorem eight_g (a o : UInt64) (acc : Y) (k : ℕ) (ho : o.toNat = 256 * k) (hk : k ≤ 8) : (eight a o acc).g = acc.g * Gf.T ^ (a.toNat * 256 ^ k) := by
  have p (d : UInt64) (j) (h : d.toNat = 256 * j) (hj : j < 8) : (o + d).toNat = 256 * (k + j) := by rw [UInt64.toNat_add]; omega
  unfold eight
  split; · rename_i z; rw [z, UInt64.toNat_zero, zero_mul, pow_zero, mul_one]
  rw [byte_g _ _ _ _ 56 _ rfl (p _ 7 rfl (by omega)) (by omega), byte_g _ _ _ _ 48 _ rfl (p _ 6 rfl (by omega)) (by omega), byte_g _ _ _ _ 40 _ rfl (p _ 5 rfl (by omega)) (by omega),
    byte_g _ _ _ _ 32 _ rfl (p _ 4 rfl (by omega)) (by omega), byte_g _ _ _ _ 24 _ rfl (p _ 3 rfl (by omega)) (by omega), byte_g _ _ _ _ 16 _ rfl (p _ 2 rfl (by omega)) (by omega),
    byte_g _ _ _ _ 8 _ rfl (p _ 1 rfl (by omega)) (by omega), byte_g _ _ _ _ 0 _ rfl ho (by omega)]
  rw [← digits8 _ (256 ^ k) a.toNat_lt]
  simp only [pow_add 256 k, pow_add Gf.T, mul_assoc acc.g, mul_assoc (Gf.T ^ _)]
theorem powT_g (a b : UInt64) : (powT a b).g = Gf.T ^ (a.toNat + 2 ^ 64 * b.toNat) := by
  rw [powT, eight_g _ _ _ 8 rfl le_rfl, eight_g _ _ _ 0 rfl (by omega), Y.g_one, one_mul, ← pow_add]; congr 1; omega
theorem Y.word_bit (a : Y) {h i : ℕ} (hh : h ≤ 1) (hi : i < 64) : (a.word h).toNat.testBit i = a.g.bit (64 * h + i) := by
  rw [Gf.bit, g_nat, add_comm, Nat.testBit_two_pow_mul_add _ a.lo.toNat_lt, word]
  interval_cases h <;> simp [hi]
theorem Y.word_nat (a : Y) {h : ℕ} (hh : h ≤ 1) : (a.word h).toNat = a.g.toNat / 2 ^ (64 * h) % 2 ^ 64 := by
  have := a.lo.toNat_lt; have := a.ok
  rw [g_nat, word]; interval_cases h <;> simp <;> omega
end KL.Third
