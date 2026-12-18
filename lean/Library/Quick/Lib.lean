-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Quick/Lib.lean: shared fast pieces for the twins; laws in QuickProof.
  fill n f = (Array.range n).map f.  pushN a n f appends f 0 .. f (n - 1).  loop n f s = Nat.fold.
  fresh (chain of inline operations): one new object.
  Acc: sums with one reduction at the end: zero, macU, fin.
-/
import Quick.Word
namespace Quick
open HashCore HashCore.F

@[specialize] def loopGo {σ : Type} (f : Nat → σ → σ) : Nat → Nat → σ → σ
  | 0, _, s => s
  | k + 1, i, s => loopGo f k (i + 1) (f i s)
/-- f (n - 1) (.. (f 0 s)). -/
@[inline] def loop {σ : Type} (n : Nat) (f : Nat → σ → σ) (s : σ) : σ := loopGo f n 0 s

/-- a, then f 0, .., f (n - 1). -/
@[inline] def pushN {α : Type} (a : Array α) (n : Nat) (f : Nat → α) : Array α := loop n (fun i r => r.push (f i)) a
/-- The array of f 0, .., f (n - 1). -/
@[inline] def fill {α : Type} (n : Nat) (f : Nat → α) : Array α := pushN (Array.emptyWithCapacity n) n f
@[noinline] def fresh3 (a b c : UInt64) (h : a.toNat < 2 ^ 54 ∧ b.toNat < 2 ^ 54 ∧ a.toNat + 2 ^ 54 * b.toNat + 2 ^ 108 * c.toNat < p) : F := ⟨a, b, c, h⟩
/-- a, as a new object: around a chain of inline operations on table entries. -/
@[inline] def fresh (a : F) : F := match a with | ⟨a, b, c, h⟩ => fresh3 a b c h

/-- 2 ^ 10. -/
@[noinline] def kR : UInt64 := 1024

namespace Acc
/-- The field word that the sum stands for (for statements; fin computes it). -/
def val (s : Acc) : F := F.ofNat s.n
@[inline] def zero : Acc := ⟨0, 0, 0, 0, 0, 0⟩
@[inline] def rawU (s : Acc) (a0 a1 a2 u : UInt64) : Acc :=
  match s with
  | ⟨c0, c1, c2, c3, c4, c5⟩ =>
    let x := u * kR
    ⟨c0 + mulLo x a0, c1 + (mulHi x a0 + mulLo x a1), c2 + (mulHi x a1 + mulLo x a2), c3 + mulHi x a2, c4, c5⟩
/-- s + a (u mod 2 ^ 54): three products. -/
@[inline] def macU (s : Acc) (a : F) (u : UInt64) : Acc := match a with | ⟨a0, a1, a2, _⟩ => s.room.rawU a0 a1 a2 u
@[noinline] def fin6 (c0 c1 c2 c3 c4 c5 : UInt64) : F := redJ (room ⟨c0, c1, c2, c3, c4, c5⟩) (room_ok _).1
/-- The field word. -/
@[inline] def fin (s : Acc) : F := match s with | ⟨c0, c1, c2, c3, c4, c5⟩ => fin6 c0 c1 c2 c3 c4 c5
end Acc

end Quick
