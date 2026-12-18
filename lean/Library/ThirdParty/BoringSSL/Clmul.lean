/-
Copyright (c) 2019, Google Inc.
Copyright (c) 2016 Thomas Pornin <pornin@bolet.org>
-/
/-
Adapted from BoringSSL 14.0.0+r11, file crypto/fipsmodule/modes/gcm_nohw.c, and BearSSL 0.6, file src/hash/ghash_ctmul64.c.
Licence: ISC; MIT, see ThirdParty/BoringSSL/LICENSE.
Modified by Anthropic, December 2026 (the carry-less product written in Lean; the products around it are ours). Changes are under this file's licence.
-/
/-
ThirdParty/BoringSSL/Clmul.lean: products in B and K by whole-word integer products (Quick/Word.mulHi); laws in QuickProof/Clmul.lean. clWide follows the 64-bit form of gcm_mul64_nohw in BoringSSL's crypto/fipsmodule/modes/gcm_nohw.c closely, names changed (Copyright (c) 2019, Google Inc., ISC license); its method and four masks are those of bmul64 in BearSSL 0.6's src/hash/ghash_ctmul64.c (Copyright (c) 2016 Thomas Pornin, MIT license).
-/
import Quick.Word
import Lean
import ThirdParty.BoringSSL.Bin
namespace Quick
open HashCore

/-- The masks of the factors. -/
@[noinline, never_extract] def kB0 : UInt64 := 0x1111111111111111
@[noinline, never_extract] def kB1 : UInt64 := 0x2222222222222222
@[noinline, never_extract] def kB2 : UInt64 := 0x4444444444444444
@[noinline, never_extract] def kB3 : UInt64 := 0x8888888888888888
@[noinline, never_extract] def kBe : UInt64 := 0xF

/-- The integer product in two words. -/
@[inline] def clM (x y : UInt64) : Bf.Wd := ⟨x * y, mulHi x y⟩
/-- The exclusive or of four products. -/
@[inline] def clM4 (x0 y0 x1 y1 x2 y2 x3 y3 : UInt64) : Bf.Wd := (((clM x0 y0).add (clM x1 y1)).add (clM x2 y2)).add (clM x3 y3)
/-- s plus the bits of w under the mask k. -/
@[inline] def clAdd (s w : Bf.Wd) (k : UInt64) : Bf.Wd := ⟨s.lo ^^^ (w.lo &&& k), s.hi ^^^ (w.hi &&& k)⟩

/-- The carry-less product. The bits are split in four classes by place mod 4; a's low four bits go apart, so that a class of a
has 15 bits and no digit in base 16 of a product of classes carries. -/
@[inline] def clWide (a b : UInt64) : Bf.Wd :=
  let e := a &&& kBe
  let c := a ^^^ e
  let x0 := c &&& kB0
  let x1 := c &&& kB1
  let x2 := c &&& kB2
  let x3 := c &&& kB3
  let y0 := b &&& kB0
  let y1 := b &&& kB1
  let y2 := b &&& kB2
  let y3 := b &&& kB3
  let s := clM4 e y0 e y1 e y2 e y3
  let s := clAdd s (clM4 x0 y0 x1 y3 x2 y2 x3 y1) kB0
  let s := clAdd s (clM4 x0 y1 x1 y0 x2 y3 x3 y2) kB1
  let s := clAdd s (clM4 x0 y2 x1 y1 x2 y0 x3 y3) kB2
  clAdd s (clM4 x0 y3 x1 y2 x2 y1 x3 y0) kB3

end Quick
