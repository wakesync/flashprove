-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KindRun.lean: check matrices by a table of kinds, drawn into arrays. -/
import KL.WordK
namespace KL.Run
open Finset KL.Sorting KL.Word FlashProve.Compiler HashCore.F128
open Quick.Run (rd8)

/-- What a draw depends on. -/
structure Shape where
  (S A tries sides : ℕ) (a b c : ℕ × ℕ)
deriving DecidableEq
/-- K on the places (table, side, place), or its offsets d. -/
structure MatKind where
  (offsets : Bool) (slots : ℕ) (dealings : List (ℕ × ℕ)) (range width tries sides : ℕ) (places : List ℕ)
  /-- The matrices of the label that are passed over, and the places of further shelves, which read the matrices that follow. -/
  skip : ℕ := 0
  more : List (List ℕ) := []
abbrev Kinds := List (ℕ × MatKind)
/-- Strings lo .. lo + n - 1 of a label. -/
abbrev Strings := (lo n : ℕ) → ByteArray
def bytesOf (x : ℕ → ℕ) : Strings := fun lo n => ((List.range' lo n).flatMap fun i => littleEndian 32 (x i)).toByteArray

def blocksOf (S : ℕ) (q : ℕ × ℕ) : ℕ := (S / 2 ^ q.1 * (q.1 + 1) + q.2 - 1) / q.2
def spots (S : ℕ) (q : ℕ × ℕ) : ℕ := blocksOf S q * q.2
def strings (S : ℕ) (q : ℕ × ℕ) : ℕ := S / 4 + 5 * (spots S q / 4)
def fair (S : ℕ) (q : ℕ × ℕ) : Prop := 5 ≤ q.1 ∧ q.1 ≤ 11 ∧ S % 2 ^ q.1 = 0 ∧ 0 < q.2 ∧ q.2 % 4 = 0 ∧ spots S q ≤ 2 ^ 26
def Shape.ok (h : Shape) : Prop := 0 < h.S ∧ h.S ≤ 2 ^ 26 ∧ 2 ≤ h.A ∧ h.A ≤ 256 ∧ 0 < h.tries ∧ 0 < h.sides ∧ h.sides ≤ 64 ∧ fair h.S h.a ∧ fair h.S h.b ∧ fair h.S h.c
instance (S q) : Decidable (fair S q) := by unfold fair; infer_instance
instance (h : Shape) : Decidable h.ok := by unfold Shape.ok; infer_instance
def Shape.strings (h : Shape) : ℕ := Run.strings h.S h.a + Run.strings h.S h.b + Run.strings h.S h.c
def Shape.sums (h : Shape) : ℕ := 16 * (blocksOf h.S h.a + blocksOf h.S h.b + blocksOf h.S h.c)
def Shape.bound (h : Shape) : ℕ := let w (q : ℕ × ℕ) := q.2 * (2 ^ (q.1 - 1) * (h.A / 2)); h.sides * max (w h.a) (max (w h.b) (w h.c))
def MatKind.shelves (k : MatKind) : List (List ℕ) := k.places :: k.more
/-- Its sides count the matrices of the stack. -/
def MatKind.shape (k : MatKind) : Shape := ⟨k.slots, k.range, k.tries, k.sides * k.shelves.length, k.dealings.getD 0 0, k.dealings.getD 1 0, k.dealings.getD 2 0⟩
/-- A kind that makes sense. The others give 0. -/
def Kinds.find (kinds : Kinds) (kind : ℕ) : Option MatKind := (kinds.lookup kind).filter fun k => k.shape.ok ∧ ∀ ns ∈ k.shelves, ns.sum ≤ k.slots

/-! ## The draw -/

/-- The flips of n slots at stride d. -/
def flips (place : @& ByteArray) (d : UInt64) : ℕ → UInt64 → ℕ → ℕ
  | 0, _, s => s
  | n + 1, o, s => flips place d n (o + d) (s + (half place o &&& 1).toNat)
def Deal.offsets (D : Deal) (place : ByteArray) (c : ℕ) (order : ByteArray) : Array ℤ := let k := D.k; let r := 2 ^ (k - 5); let mid : ℤ := 2 ^ (k - 2); let all := 2 ^ k
  let count : Array ℤ := spread (fun i => let o := i / 96 * all; let j := i % 96
    (if j < 32 then flips place 32 r (o + j).toUInt64 0 else if j < 32 + r then flips place 1 32 (o + (j - 32) * 32).toUInt64 0 else 0 : ℕ)) 4 0 (D.cubes * 96)
  let zero := spread (fun f => let o := f / (k + 1) * 96; let q := f % (k + 1); (if q < 5 ∨ q = k then sumFrom (fun j => if inHalf k j q then count.getD (o + j) 0 else 0) 32 0 0
    else sumFrom (fun i => if inHalf k (i * 32) q then count.getD (o + (32 + i)) 0 else 0) r 0 0) - mid) 4 0 (D.cubes * (k + 1))
  spread (fun t => sumFrom (fun i => let f := nat order i / 2; (((D.letter.get! (16 * f + t % 16)).toNat : ℤ) - D.half) * zero.getD f 0) c (t / 16 * c) 0) 2 0 (16 * D.blocks)
/-- A dealing, from the string lo on, and its offsets. -/
def deal (x : Strings) (S A : ℕ) (q : ℕ × ℕ) (first : Bool) (lo : ℕ) : Deal × Array ℤ :=
  let keys := x lo (S / 4); let cubes := if first then unsorted keys S else sorted keys S
  let N := spots S q; let b := x (lo + S / 4) (5 * (N / 4)); let mix := sorted b N; let F := S / 2 ^ q.1 * (q.1 + 1)
  let D : Deal := ⟨q.1, S / 2 ^ q.1, A / 2, blocksOf S q, cubes.2, spread (fun f => (nat mix.2 f / 2 / q.2).toUInt32) 2 0 F,
    ⟨spread (fun j => ((rd8 b (8 * N + 32 * (nat mix.2 (j / 16) / 2) + 2 * (j % 16)) &&& 65535).toNat % A).toUInt8) 4 0 (16 * F)⟩⟩
  (D, D.offsets cubes.1 q.2 mix.1)
structure Side where
  (A B C : Deal) (d : Array ℤ)
@[noinline] def gather (a b : Task (Deal × Array ℤ)) (c : Deal × Array ℤ) : Side := ⟨a.get.1, b.get.1, c.1, a.get.2 ++ b.get.2 ++ c.2⟩
def attempt (x : Strings) (h : Shape) (lo : ℕ) : Side :=
  let a := Task.spawn (prio := .max) fun _ => deal x h.S h.A h.a true lo
  let b := Task.spawn (prio := .max) fun _ => deal x h.S h.A h.b false (lo + strings h.S h.a)
  let c := deal x h.S h.A h.c false (lo + strings h.S h.a + strings h.S h.b)
  gather a b c
/-- No value of h comes four times. -/
@[specialize] def seldom (h : UInt64 → UInt64) (n i : UInt64) (c : ByteArray) : Bool :=
  if _h : i < n then let v := h i
    if g : v < c.usize.toUInt64 then have g : v.toUSize.toNat < c.size := by have := inside g; omega
      let m := c.uget v.toUSize g; m < 3 && seldom h n (i + 1) (c.uset v.toUSize (m + 1) g) else false
  else true
termination_by n.toNat - i.toNat
decreasing_by exact down _h
@[noinline] def never (h : UInt64 → UInt64) (n i : UInt64) : Bool := ∀ x ∈ Ico i.toNat n.toNat, #{y ∈ Ico i.toNat n.toNat | h y.toUInt64 = h x.toUInt64} < 4
@[inline] def cubes (a b c : ByteArray) (ka kb kc x : UInt64) : UInt64 := ((half a x >>> ka) * 2097152 + (half b x >>> kb)) * 2097152 + (half c x >>> kc)
def hashed (a b c : @& ByteArray) (ka kb kc odd n i : UInt64) (blank : ByteArray) : Bool := seldom (fun x => (cubes a b c ka kb kc x * odd) >>> 48) n i blank
/-- No four places share their cubes. -/
def Side.passes (z : Side) (S : ℕ) : Bool :=
  let ka := (z.A.k + 1).toUInt64; let kb := (z.B.k + 1).toUInt64; let kc := (z.C.k + 1).toUInt64; let blank : ByteArray := ⟨.replicate 65536 0⟩; let m := S.toUInt64
  let a := z.A.slot; let b := z.B.slot; let c := z.C.slot
  allPar (fun n i => allFrom (fun j => let i := 2048 * j; let n := if i + 2048 < m then i + 2048 else m
    hashed a b c ka kb kc 11400714819323198485 n i blank || hashed a b c ka kb kc 14029467366897019727 n i blank ||
    hashed a b c ka kb kc 6364136223846793005 n i blank || never (cubes a b c ka kb kc) n i) n i) 2048 (S / 2048 + 1)
def tried (x : Strings) (h : Shape) : (left lo : ℕ) → Side
  | 0, lo => attempt x h lo
  | left + 1, lo => let z := attempt x h lo; if z.passes h.S then z else tried x h left (lo + h.strings)
def Shape.one (h : Shape) : Shape := { h with sides := 1 }
/-- Matrix j of the label. -/
def Shape.matrix (h : Shape) (x : Strings) (j : ℕ) : Side := tried x h.one (h.tries - 1) (j * (h.tries * h.strings))
def MatKind.draw (k : MatKind) (x : Strings) (s : ℕ) : Side := k.shape.matrix x (k.skip + s)

def Shape.deal (h : Shape) : ℕ → ℕ × ℕ | 0 => h.a | 1 => h.b | _ => h.c
def Shape.firsts (h : Shape) (j : ℕ) : ℕ := h.S / 2 ^ (h.deal j).1 * ((h.deal j).1 + 1)
def Side.deal (z : Side) : ℕ → Deal | 0 => z.A | 1 => z.B | _ => z.C

/-! ## The leaves -/

/-- The side and place of row i, and how many rows are left in its run. -/
def seat (sides : ℕ) : List ℕ → (off i : ℕ) → ℕ × ℕ × ℕ
  | [], _, _ => (0, 0, 0)
  | n :: ns, off, i => if i < sides * n then (i / n, off + i % n, n - i % n) else seat sides ns (off + n) (i - sides * n)
/-- The same on shelves, with the matrix in place of the side. -/
def shelved (sides : ℕ) : List (List ℕ) → (first i : ℕ) → ℕ × ℕ × ℕ
  | [], _, _ => (0, 0, 0)
  | ns :: more, first, i => let n := sides * ns.sum; if i < n then let q := seat sides ns 0 i; (first + q.1, q.2) else shelved sides more (first + sides) (i - n)
namespace MatKind
variable (k : MatKind) (z : ℕ → Side)
def count : ℕ := k.sides * (k.shelves.map List.sum).sum
def rows : ℕ := if k.offsets then 1 else k.count
def bound : ℕ := k.shape.bound + if k.offsets then 2 ^ (k.width - 1) else 0
def d (t : ℕ) : ℤ := 2 ^ (k.width - 1) + ∑ s ∈ Finset.range k.shape.sides, (z s).d.getD t 0
def K (i t : ℕ) : ℤ := let q := shelved k.sides k.shelves 0 i; let s := z q.1; entryK k.slots s.A s.B s.C q.2.1 t
def entry (i t : ℕ) : ℤ := if i < k.rows ∧ t < k.shape.sums then if k.offsets then k.d z t else k.K z i t else 0
/-- A plane of dealing j: signs and slots by place, letters and blocks (two runs, each in its room) by first sum, the halves of a cube. -/
def plane (code i t : ℕ) : ℤ := let j := code / 8 % 4; let F := k.shape.firsts j; let w := ((z (i / k.slots)).deal j).sl (i % k.slots); let D := (z (i / F)).deal j
  let b := (D.block.getD (i % F) 0).toNat
  match code % 8 with
  | 1 => 1 - 2 * (w % 2 : ℕ) | 2 => if t = w / 2 then 1 else 0 | 3 => (D.letter.get! (16 * (i % F) + t)).toNat - D.half
  | 4 => if t = code / 32 * (b / (D.blocks / 2)) + b % (D.blocks / 2) then 1 else 0 | _ => if inHalf (k.shape.deal j).1 i t then 1 else 0
end MatKind
/-- A kind that isn't listed names a listed one and, from 2 ^ 24 on, a plane of it. -/
def Kinds.plane (kinds : Kinds) (kind : ℕ) (x : Strings) (l : List ℕ) : ℤ := (kinds.find (kind % 2 ^ 24)).elim 0 fun k => k.plane (k.draw x) (kind / 2 ^ 24) (l.headD 0) (l.getD 1 0)
/-- **The matrices.** -/
def Kinds.gen (kinds : Kinds) (p : ℕ) (kind : ℕ) (x : ℕ → ℕ) : List ℕ → ZMod p := match kinds.find kind with
  | some k => fun l => k.entry (k.draw (bytesOf x)) (l.headD 0) (l.getD 1 0)
  | none => fun l => kinds.plane kind (bytesOf x) l
/-- The first values of f are held. -/
@[noinline] def held {α : Type} (a : Array α) (f : ℕ → α) (s : ℕ) : α := if h : s < a.size then a[s] else f s
theorem held_eq {α : Type} {n} {f g : ℕ → α} (e : ∀ s < n, g s = f s) : held ((List.range n).map g).toArray f = f := funext fun s => by
  unfold held; split
  · rename_i h; simpa using e s (by simpa using h)
  · rfl

/-! ## K ζ on words -/

structure Both where
  (sides : ℕ) (shelves : List (List ℕ)) (T : ℕ → Tables W)
namespace Both
variable (b : Both)
def get (i : ℕ) : W := let q := shelved b.sides b.shelves 0 i; if q.2.2 = 0 then 0 else (b.T q.1).get q.2.1
/-- How many of n rows at stride dx lie in the run. -/
def most (left dx n : ℕ) : ℕ := if dx = 0 then n else min n ((left - 1) / dx + 1)
def dot (dx : ℕ) (e : Array W) (dz : ℕ) : (fuel x z n : ℕ) → W
  | 0, x, z, n => slowly (fun i => b.get (x + dx * i) * e.getD (z + dz * i) 0) n
  | fuel + 1, x, z, n => let q := shelved b.sides b.shelves 0 x; if n = 0 ∨ q.2.2 = 0 then dot dx e dz 0 x z n else
    let m := most q.2.2 dx n; (b.T q.1).dot q.2.1 dx e z dz m + dot dx e dz fuel (x + dx * m) (z + dz * m) (n - m)
def lay (dx : ℕ) : (fuel x n : ℕ) → Array W → Array W
  | 0, x, n, acc => pushAll (fun i => b.get (x + dx * i)) n 0 acc
  | fuel + 1, x, n, acc => let q := shelved b.sides b.shelves 0 x; if n = 0 ∨ q.2.2 = 0 then lay dx 0 x n acc else
    let m := most q.2.2 dx n; lay dx fuel (x + dx * m) (n - m) ((b.T q.1).lay q.2.1 dx m acc)
end Both
def MatKind.times (k : MatKind) (z : ℕ → Side) (ζ : Array W) : Both :=
  let one (s : ℕ) := let y := z s; tables k.slots y.A y.B y.C ζ
  ⟨k.sides, k.shelves, held (((List.range k.shape.sides).map fun s => Task.spawn (prio := .max) fun _ => one s).map Task.get).toArray one⟩
end KL.Run
