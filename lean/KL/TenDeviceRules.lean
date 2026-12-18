-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenDeviceRules.lean: the devices' rules, as functions/ints/rules.py builds them without a frame. -/
import KL.Ten
import KL.LlamaRules
import KL.SoftAttend
namespace KL.Ten
open Finset Spec Ints
open Nemotron (tok each earlier Axis.tile Axis.key Axis.keyspan)
@[simps] def channel [Dims] : Var := ⟨Dims.width - 1, 6⟩
@[simps] def gA [Dims] : Var := ⟨Dims.queries - 1, 11⟩
@[simps] def hA [Dims] : Var := ⟨Dims.heads - 1, 12⟩
@[simps] def expert [Dims] : Var := ⟨Dims.experts - 1, 15⟩
section
variable [Dims]
theorem channel_size : channel.top + 1 = Dims.width := Nat.sub_add_cancel (by have := Dims.sizes; omega)
theorem gA_size : gA.top + 1 = Dims.queries := Nat.sub_add_cancel Dims.sizes.2.1.1
theorem hA_size : hA.top + 1 = Dims.heads := Nat.sub_add_cancel Dims.sizes.2.2.1.1
theorem expert_size : expert.top + 1 = Dims.experts := Nat.sub_add_cancel Dims.sizes.2.2.2.2.1
variable {e : Env} (h : Ok e)
include h
theorem channel_lt : e channel < Dims.width := (Nat.lt_succ_of_le (h _)).trans_eq channel_size
theorem gA_lt : e gA < Dims.queries := (Nat.lt_succ_of_le (h _)).trans_eq gA_size
theorem hA_lt : e hA < Dims.heads := (Nat.lt_succ_of_le (h _)).trans_eq hA_size
theorem expert_lt : e expert < Dims.experts := (Nat.lt_succ_of_le (h _)).trans_eq expert_size
end

/-! ## Norms, with codes of b bits -/
namespace Norm
variable [Dims] (N : Norm) (B : Batch) (i b : ℕ) (name key : String)
def roots : Cell := cell i (name ++ "/length") (tok B [])
def scale : Cell := cell i (name ++ "/scale") (tok B [])
def divisor : Ex := (roots B i name).number 0 N.root + 1
def times : Ex := (scale B i name).number 0 N.m
def words (more : ℕ) : Rules :=
  let V := held i key (tok B [channel]); let r := roots B i name; let s := scale B i name; let n := N.root
  { bits := [(r, 3 * n + 2), (s, N.m + 2 * n + more)]
    zero := [r.number 0 n * r.number 0 n + r.number n (n + 1) - .sum channel (V * V) - .num N.eps, r.number n (n + 1) + r.number (2 * n + 1) (n + 1) - 2 * r.number 0 n,
      N.times B i name * N.divisor B i name + s.number N.m n - .num N.target, s.number N.m n + s.number (N.m + n) n + 1 - N.divisor B i name] }
/-- The clamp's planes lie at top, and the excess at first. -/
def clamps (t : Cell) (top first : ℕ) : List Ex := let up := t.plane (top + (N.top - 1))
  if N.unsigned then [(.upTo (N.excess + 1) fun k => t.plane (first + k) + up - 1) * .upTo (N.top - 1) fun k => up - t.plane (top + k)] else clampRules t top N.top first N.excess
def past (t : Cell) (top first : ℕ) : Ex := if N.unsigned then t.number first (N.excess + 1) - .num (2 ^ (N.excess + 1) - 1) * (1 - t.plane (top + (N.top - 1))) else beyond t first N.excess
def stream : Cell := cell i "stream" (tok B [channel])
def rest : Tab :=
  let t := cell i "stream/rest" (tok B [channel]); let b := b - N.less
  let past := pow2 (b - N.top) * (t.number N.shift N.top + N.past t N.shift (N.shift + N.top)) - pow2 (b - 1) - pow2 (2 - N.less)
  tab t (N.shift + N.top + N.excess + 1) [] (N.clamps t N.shift (N.shift + N.top) ++ [
    N.times B i "outer" * held i key t.ixs - (t.number 0 N.shift + pow2 N.shift * past) - pow2 N.shift * (stream B i).number 0 (b - N.top)])
def capped : Ex := .upTo N.spill fun k => (scale B i "outer").plane (N.m + 2 * N.root + (56 - N.lower) + k)
def outer : Rules :=
  let s := scale B i "outer"; let f := N.m + 2 * N.root; let carry := s.number (f + 32) (24 - N.lower); let spill := s.number (f + (56 - N.lower)) N.spill; let n := b - N.less
  .all [N.words B i "outer" key (56 - N.lower + N.spill), (N.rest B i b key).own, {
    bits := [(stream B i, n)]
    zero := [spill * (pow2 (24 - N.lower) - 1 - carry), .num N.gain * N.divisor B i "outer" + pow2 31 - s.number f 32 - pow2 32 * (carry + spill),
      held i "carry" (tok B []) - carry, held i "stream/x" (tok B [channel]) - (2 * (stream B i).number 0 n - pow2 n - .num (2 ^ (3 - N.less) - 1)),
      (cell i "stream/rest" (tok B [channel])).number N.shift N.top - (stream B i).number (n - N.top) N.top] }]
/-- With a router's share, further planes hold its product with x, of which so many are cut and so many kept. -/
def inner (share : Option (Ex × ℕ × ℕ)) : Tab :=
  let t := cell i "inner" (tok B [channel]); let b := b - N.less; let last := N.shift + b + N.excess + 1; let x := held i "inner/x" t.ixs
  let whole := t.number N.shift b + pow2 (b - N.top) * N.past t (N.shift + (b - N.top)) (N.shift + b) - pow2 (b - 1) - pow2 (2 - N.less)
  tab t (last + share.elim 0 fun q => q.2.1 + q.2.2) (share.elim [] fun _ => ["inner/x"]) (N.clamps t (N.shift + (b - N.top)) (N.shift + b) ++
    (N.times B i "inner" * held i "middle" t.ixs - (t.number 0 N.shift + pow2 N.shift * whole)) ::
    share.elim [] fun q => [x - (2 * t.number N.shift b - pow2 b - .num (2 ^ (3 - N.less) - 1)), q.1 * x + (pow2 q.2.2 + 1) * pow2 (q.2.1 - 1) - t.number last (q.2.1 + q.2.2)])
/-- Enough for inputs up to 2^57. -/
def ok : Bool := N.root ≤ 55 ∧ N.m ≤ 40 ∧ N.spill ≤ 50 ∧ 0 ≤ N.target ∧ N.target ≤ 2 ^ 60 ∧ 0 < N.shift ∧ N.shift ≤ 41 ∧ N.top ≤ b ∧
  N.excess ≤ 20 ∧ 4 ≤ b ∧ b ≤ 14 ∧ 0 ≤ N.eps ∧ N.eps ≤ 2 ^ 120 ∧ 0 ≤ N.gain ∧ N.gain ≤ 2 ^ 62 ∧ 2 ≤ N.top ∧ N.less ≤ 2 ∧ N.top + N.less ≤ b ∧ N.lower ≤ 24
end Norm

variable (B : Batch) (i : ℕ)
/-- The code of v lies at shift + v.shift. -/
def keys (K : List Var) (shift : ℕ) (v : Value) (y x : Ex) : Tab :=
  let t := cell i "keys" (tok B K); let f := shift + v.shift
  tab t (f + v.bits + v.excess + 1) ["k"] (rounded i t "k" shift y :: (x + pow2 (v.shift - 1) - (t.number shift v.shift + pow2 v.shift *
      (t.number f v.bits + pow2 (v.bits - v.top) * beyond t (f + v.bits) v.excess - pow2 (v.bits - 1)))) ::
    clampRules t (f + (v.bits - v.top)) v.top (f + v.bits) v.excess) [whole i "k" t.ixs]
def Value.ok (v : Value) : Bool := 0 < v.shift ∧ v.shift ≤ 20 ∧ 0 < v.bits ∧ v.bits ≤ 16 ∧ v.top ≤ v.bits ∧ v.excess ≤ 20

namespace Steps
variable (S : Steps)
def planes : ℕ := S.left + 1 + (S.stages.map (·.1)).sum
def size (z : ℤ) (k : ℕ) : ℤ := if k < S.left then bit (Ints.left S.stages z) k else if k = S.left then 0 else stepBit S.stages z (k - (S.left + 1))
/-- The bits of what is left, the sign, and the stages' bits. A negative x has those of -1 - x, turned over. -/
def plane (x : ℤ) (k : ℕ) : ℤ := if x < 0 then 1 - S.size (-1 - x) k else S.size x k
/-- A form has a constant and a coefficient for each plane. -/
def form (c : ℕ → ℤ) (p : ℕ → ℤ) : ℤ := c 0 + ∑ k ∈ range S.planes, c (k + 1) * p k
def product (coef : ℕ → ℕ → ℤ) (p : ℕ → ℤ) : ℤ := S.form (coef 0) p * S.form (coef 1) p + S.form (coef 2) p
def curve (coef : ℕ → ℕ → ℤ) (x : ℤ) : ℤ := S.product coef (S.plane x)
def neuron (coef : ℕ → ℕ → ℤ) (x up : ℤ) : ℤ := round (S.curve coef x * up) S.shift
end Steps
/-- The sign lies at n. -/
def stepRules (t : Cell) (n : ℕ) : ℕ → List (ℕ × ℕ) → List Ex
  | _, [] => []
  | first, (bits, step) :: more =>
    let next := more.headD (0, n)
    (Ex.upTo next.1 (fun k => t.plane (first + bits + k) - t.plane n) + .upTo (next.2 - step) fun k => t.plane (step + k) - t.plane n) *
      (.upTo bits fun k => 1 - t.plane n - t.plane (first + k)) :: stepRules t n (first + bits) more
def stepValue (t : Cell) (n : ℕ) : ℕ → List (ℕ × ℕ) → Ex
  | _, [] => t.number 0 n - pow2 n * t.plane n
  | first, (bits, step) :: more => pow2 step * (t.number first bits - .num (2 ^ bits - 1) * t.plane n) + stepValue t n (first + bits) more
/-- The neurons of a half, by group and number in it. Their up sums are stored as u. -/
def neurons (half : String) (g j : Ix) (gate : Ex) (S : Steps) (coef : ℕ → ℕ → Ex) (times : Ex) : Tab :=
  let t := cell i (half ++ "neurons") (B.token ++ [g, j]); let on key := held i (half ++ key) t.ixs
  let form f := coef f 0 + .upTo S.planes fun k => coef f (k + 1) * t.plane k
  tab t (S.planes + S.shift) (["a", "b", "s", "h"].map (half ++ ·)) ((96 * gate - (1 + times) * stepValue t S.left (S.left + 1) S.stages) ::
    (on "a" - form 0) :: (on "b" - form 1) :: (on "s" - (on "a" * on "b" + form 2)) ::
    (pow2 S.shift * on "h" - (on "s" * on "u" + pow2 (S.shift - 1) - t.number S.planes S.shift)) :: stepRules t S.left (S.left + 1) S.stages) [whole i (half ++ "h") t.ixs]
def fits (n last : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | first, [] => first = last
  | first, (bits, step) :: more => 0 < bits ∧ bits + step ≤ 30 ∧ step ≤ (more.headD (0, n)).2 ∧ first + bits + (more.headD (0, n)).1 ≤ last ∧ (more.headD (0, n)).2 ≤ n ∧ fits n last (first + bits) more
def Steps.ok (S : Steps) : Bool := S.left ≤ 40 ∧ S.planes ≤ 100 ∧ S.stages.length ≤ 64 ∧ 0 < S.shift ∧ S.shift ≤ 31 ∧ fits S.left S.planes (S.left + 1) S.stages
end KL.Ten
