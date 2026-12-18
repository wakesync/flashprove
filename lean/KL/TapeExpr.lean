-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TapeExpr.lean: expressions over cells, with a mark that equal shapes share. -/
import KL.WordOk
namespace KL.Tape
open KL.Word

inductive Ex | const (w : W) | cell (a : ℕ) (h k : UInt64) | mul (x y : Ex) (h k : UInt64) | add (x y : Ex) (h k : UInt64)
instance : Inhabited Ex := ⟨.const 0⟩
@[inline] def Ex.h : Ex → UInt64 | .const _ => 0 | .cell _ h _ | .mul _ _ h _ | .add _ _ h _ => h
@[inline] def Ex.k : Ex → UInt64 | .const _ => 0 | .cell _ _ k | .mul _ _ _ k | .add _ _ _ k => k
/-- The mark ends in about the depth. -/
@[inline] def Ex.deep (x : Ex) : UInt64 := x.k &&& 65535
@[inline] def stir (a : UInt64) : UInt64 := let a := (a ^^^ a >>> 32) * 0xD6E8FEB86659FD93; let a := (a ^^^ a >>> 29) * 0xBF58476D1CE4E5B9; a ^^^ a >>> 32
@[inline] def mix (t a b : UInt64) : UInt64 := stir (stir (a + t) + b * 0x9E3779B97F4A7C15)
/-- Where input r lies, and the cell that holds an expression, if any. -/
structure Seats where
  spot : ℕ → ℕ
  seat : Ex → Ex
  same : Ex → Ex → Bool
  /-- A setting of the search for steps. -/
  thrift : ℕ := 0
section
variable (S : Seats)
@[inline] def Seats.input (r : ℕ) : Ex := .cell (S.spot r) (mix 1 r.toUInt64 0) (mix 2 r.toUInt64 0 <<< 16)
def times (x y : Ex) : Ex := let d := max x.deep y.deep + 1
  S.seat (if x.h ≤ y.h then .mul x y (mix 3 x.h y.k) (mix 4 x.k y.h <<< 16 ||| d) else .mul y x (mix 3 y.h x.k) (mix 4 y.k x.h <<< 16 ||| d))
def plus (x y : Ex) : Ex := let d := if x.deep = y.deep then x.deep + 1 else max x.deep y.deep
  S.seat (if x.h ≤ y.h then .add x y (mix 5 x.h y.k) (mix 6 x.k y.h <<< 16 ||| d) else .add y x (mix 5 y.h x.k) (mix 6 y.k x.h <<< 16 ||| d))
/-- The bytes of n times the inputs from r on. -/
def spell : (fuel n r : ℕ) → Ex
  | 0, _, _ => S.input 0
  | fuel + 1, n, r => let b := n % 256
    if b = 0 then spell fuel (n / 256) (r + 1) else let x := if b = 1 then S.input r else times S (S.input b) (S.input r)
      if n < 256 then x else plus S x (spell fuel (n / 256) (r + 1))
@[inline] def whole (w : W) : ℕ := if w.hi = 0 then w.lo.toNat else w.val
theorem whole_eq (w) : whole w = w.val := by unfold whole; split <;> simp [W.val, *]
def cast (z : ℤ) : W := let n := z.natAbs; if n < 2147483648 then let w := low n.toUInt64 0 0; if z < 0 then 0 - w else w else z
/-- A constant from the inputs 0 to 255, 256 ^ i and -256 ^ i. -/
def wired (w : W) : Ex := if w.hi = 0 ∧ w.lo < 256 then S.input w.lo.toNat else if w.hi < 2 ^ 63 then spell S 16 (whole w) 256 else spell S 16 (whole (0 - w)) 272
def Seats.prod : Ex → Ex → Ex
  | .const a, .const b => .const (a * b)
  | .const a, x | x, .const a => if a = 0 then .const a else if a = 1 then x else times S (wired S a) x
  | x, y => times S x y
def Seats.sum : Ex → Ex → Ex
  | .const a, .const b => .const (a + b)
  | .const a, x | x, .const a => if a = 0 then x else plus S (wired S a) x
  | x, y => plus S x y
def Seats.less : Ex → Ex → Ex
  | x, .const b => S.sum x (.const (0 - b))
  | x, y => S.sum x (times S (S.input 272) y)
end
/-- What the compiler does with expressions. -/
structure Ops where
  input : ℕ → Ex
  int : ℤ → Ex
  (prod sum less : Ex → Ex → Ex)
  same : Ex → Ex → Bool
  thrift : ℕ
/-- With a way to make it anew. -/
structure Alg extends Ops where
  again : Unit → Ops
  alike : again () = toOps
def Alg.of (f : Unit → Ops) : Alg := ⟨f (), f, rfl⟩
@[noinline] def Alg.copy (S : Alg) : Alg := .of S.again
@[simp] theorem Alg.copy_eq (S : Alg) : S.copy = S := by obtain ⟨_, _, rfl⟩ := S; rfl
def Seats.ops (S : Seats) : Ops := ⟨S.input, (.const <| cast ·), S.prod, S.sum, S.less, S.same, S.thrift⟩
@[macro_inline] def Seats.alg (S : Seats) : Alg := .of fun _ => S.ops
variable (S : Alg)
@[inline] def Ex.prod (x y : Ex) : Ex := S.prod x y
@[inline] def Ex.sum (x y : Ex) : Ex := S.sum x y
@[inline] def Ex.less (x y : Ex) : Ex := S.less x y
@[inline] def Ex.nil : Ex → Bool | .const a => a = 0 | _ => false
/-- Sums of so many at a time. -/
def sixteens : List Ex → ℕ → Ex → List Ex
  | [], _, s => [s]
  | x :: l, 0, s => s :: sixteens l 15 x
  | x :: l, n + 1, s => sixteens l n (s.sum S x)
def tree : ℕ → List Ex → Ex
  | _, [x] => x
  | 0, l => l.foldl (.sum S) (.const 0)
  | fuel + 1, l => tree fuel (sixteens S l 16 (.const 0))
/-- The two flattest first. -/
def flattest (f : Ex → Ex → Ex) (unit : Ex) : ℕ → List Ex → Ex
  | n + 1, x :: y :: l => flattest f unit n (l.orderedInsert (·.deep < ·.deep) (f x y))
  | _, l => l.foldl f unit
def total (fuel : ℕ) : List Ex → Ex
  | [x] => x
  | [x, y] => x.sum S y
  | l => let l := l.mergeSort (·.deep ≤ ·.deep); let n := l.length; let m := if n ≤ 16 then 0 else (n - 1) / 16 * 16
    flattest (.sum S) (.const 0) 16 ((l.drop m).orderedInsert (·.deep < ·.deep) (tree S fuel (l.take m)))
def raised (b : Ex) (n : ℕ) : Ex := if n = 0 then .const 1 else if n = 1 then b else let h := raised b (n / 2); if n % 2 = 1 then b.prod S (h.prod S h) else h.prod S h
decreasing_by omega
end KL.Tape
