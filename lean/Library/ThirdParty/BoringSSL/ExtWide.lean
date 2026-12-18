/-
Copyright (c) 2019, Google Inc.
Copyright (c) 2016 Thomas Pornin <pornin@bolet.org>
-/
/-
Adapted from BoringSSL 14.0.0+r11, file crypto/fipsmodule/modes/gcm_nohw.c, and BearSSL 0.6, file src/hash/ghash_ctmul64.c.
Licence: ISC; MIT, see ThirdParty/BoringSSL/LICENSE.
Modified by Anthropic, December 2026 (the carry-less product written in Lean, with masks that are read plainly). Changes are under this file's licence.
-/
/- Library/ThirdParty/BoringSSL/ExtWide.lean: the carry-less product of words. It is clWide of ThirdParty/BoringSSL/Clmul.lean (see there for its origin), with masks that are read plainly. -/
import QuickProof.Clmul
namespace KL.Late
open HashCore Quick
@[noinline, never_extract] def mask0 : UInt64 := 0x1111111111111111
@[noinline, never_extract] def mask1 : UInt64 := 0x2222222222222222
@[noinline, never_extract] def mask2 : UInt64 := 0x4444444444444444
@[noinline, never_extract] def mask3 : UInt64 := 0x8888888888888888
@[noinline, never_extract] def maskLow : UInt64 := 0xF
@[inline] def cl (a b : UInt64) : Bf.Wd :=
  let e := a &&& maskLow; let c := a ^^^ e
  let x0 := c &&& mask0; let x1 := c &&& mask1; let x2 := c &&& mask2; let x3 := c &&& mask3
  let y0 := b &&& mask0; let y1 := b &&& mask1; let y2 := b &&& mask2; let y3 := b &&& mask3
  let s := clM4 e y0 e y1 e y2 e y3
  let s := clAdd s (clM4 x0 y0 x1 y3 x2 y2 x3 y1) mask0
  let s := clAdd s (clM4 x0 y1 x1 y0 x2 y3 x3 y2) mask1
  let s := clAdd s (clM4 x0 y2 x1 y1 x2 y0 x3 y3) mask2
  clAdd s (clM4 x0 y3 x1 y2 x2 y1 x3 y0) mask3
end KL.Late
