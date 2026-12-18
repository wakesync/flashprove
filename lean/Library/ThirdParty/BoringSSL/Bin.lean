/-
Copyright (c) 2019, Google Inc.
Copyright (c) 2016 Thomas Pornin <pornin@bolet.org>
-/
/-
Adapted from BoringSSL 14.0.0+r11, file crypto/fipsmodule/modes/gcm_nohw.c, and BearSSL 0.6, file src/hash/ghash_ctmul64.c.
Licence: ISC; MIT, see ThirdParty/BoringSSL/LICENSE.
Modified by Anthropic, December 2026 (the carry-less product written in Lean; the fields and the code around it are ours). Changes are under this file's licence.
-/
/-
ThirdParty/BoringSSL/Bin.lean: the binary fields B and K and the code over B. Bf.cl32 is gcm_mul32_nohw of BoringSSL's crypto/fipsmodule/modes/gcm_nohw.c retyped statement by statement, names changed, and Bf.wide follows gcm_mul64_nohw's form for 32-bit platforms closely (Copyright (c) 2019, Google Inc., ISC license); the method and the four masks of Bf.cl32 are those of bmul64 in BearSSL 0.6's src/hash/ghash_ctmul64.c (Copyright (c) 2016 Thomas Pornin, MIT license).
-/
import HashCore.Fast.Defs
namespace HashCore

/-- B = GF(2)[T] / (T^64 + T^4 + T^3 + T + 1); bit b is the coefficient of T^b. -/
structure Bf where
  v : UInt64
  deriving DecidableEq, Inhabited

namespace Bf
/-- The product by T. -/
def mulT (a : Bf) : Bf := ⟨(a.v <<< 1) ^^^ (if a.v >>> 63 = 1 then 27 else 0)⟩
/-- The sum over the set bits i below n of b, counted from bit 63 down, by Horner's rule. -/
def horner (a b : Bf) : Nat → Bf
  | 0 => ⟨0⟩
  | n + 1 => ⟨(horner a b n).mulT.v ^^^ (if b.v.toNat.testBit (63 - n) then a.v else 0)⟩
/-- The carry-less product of two words below 2 ^ 32, by integer products. The bits of each word are split into four classes by their place mod 4, so that a class's product has digits in base 16 that count pairs of bits. At most 15 pairs share a digit, so no digit carries, and the digit's low bit is the sum in GF(2). -/
@[inline] def cl32 (x y : UInt64) : UInt64 :=
  let x0 := x &&& 0x11111111
  let x1 := x &&& 0x22222222
  let x2 := x &&& 0x44444444
  let x3 := x &&& 0x88888888
  let y0 := y &&& 0x11111111
  let y1 := y &&& 0x22222222
  let y2 := y &&& 0x44444444
  let y3 := y &&& 0x88888888
  let z0 := (x0 * y0) ^^^ (x1 * y3) ^^^ (x2 * y2) ^^^ (x3 * y1)
  let z1 := (x0 * y1) ^^^ (x1 * y0) ^^^ (x2 * y3) ^^^ (x3 * y2)
  let z2 := (x0 * y2) ^^^ (x1 * y1) ^^^ (x2 * y0) ^^^ (x3 * y3)
  let z3 := (x0 * y3) ^^^ (x1 * y2) ^^^ (x2 * y1) ^^^ (x3 * y0)
  (z0 &&& 0x1111111111111111) ^^^ (z1 &&& 0x2222222222222222) ^^^
    (z2 &&& 0x4444444444444444) ^^^ (z3 &&& 0x8888888888888888)
/-- A polynomial of degree below 128: lo + T^64 hi. -/
structure Wd where
  lo : UInt64
  hi : UInt64
/-- The sum of two wide values. -/
@[inline] def Wd.add (a b : Wd) : Wd := ⟨a.lo ^^^ b.lo, a.hi ^^^ b.hi⟩
/-- The carry-less product of two words, by Karatsuba over their halves. -/
@[inline] def wide (a b : UInt64) : Wd :=
  let a0 := a &&& 0xffffffff
  let a1 := a >>> 32
  let b0 := b &&& 0xffffffff
  let b1 := b >>> 32
  let l := cl32 a0 b0
  let h := cl32 a1 b1
  let m := cl32 (a0 ^^^ a1) (b0 ^^^ b1) ^^^ l ^^^ h
  ⟨l ^^^ (m <<< 32), h ^^^ (m >>> 32)⟩
/-- A wide value reduced: T^64 = T^4 + T^3 + T + 1, and the bits that leave are folded first. -/
@[inline] def Wd.red (w : Wd) : UInt64 :=
  let h := w.hi ^^^ (w.hi >>> 60) ^^^ (w.hi >>> 61) ^^^ (w.hi >>> 63)
  w.lo ^^^ h ^^^ (h <<< 1) ^^^ (h <<< 3) ^^^ (h <<< 4)
/-- The product by integer products on machine words. -/
def mulWord (a b : Bf) : Bf := ⟨(wide a.v b.v).red⟩
/-- The product. -/
def mul (a b : Bf) : Bf := horner a b 64
instance : Zero Bf := ⟨⟨0⟩⟩
instance : One Bf := ⟨⟨1⟩⟩
instance : Add Bf := ⟨fun a b => ⟨a.v ^^^ b.v⟩⟩
instance : Mul Bf := ⟨mul⟩
/-- a ^ (2 ^ n). -/
def frob (a : Bf) : Nat → Bf
  | 0 => a
  | n + 1 => let b := frob a n; b * b
/-- The product of acc and of s ^ 2, s ^ 4, .., in n factors. -/
def invLoop (acc s : Bf) : Nat → Bf
  | 0 => acc
  | n + 1 => invLoop (acc * (s * s)) (s * s) n
/-- The inverse, each square made once. -/
def invFast (a : Bf) : Bf := invLoop 1 a 63
/-- The inverse is the power 2 ^ 64 - 2, so 0 has inverse 0. -/
def inv (a : Bf) : Bf := prodTo 63 fun i => a.frob (i + 1)
instance : Inv Bf := ⟨inv⟩
/-- The symbol with the low 64 bits of n. -/
def ofNat (n : Nat) : Bf := ⟨n.toUInt64⟩
/-- The symbol as a number. -/
def toNat (a : Bf) : Nat := a.v.toNat
end Bf

end HashCore
