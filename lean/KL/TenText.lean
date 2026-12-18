-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenText.lean: the settings' text, which is untrusted, and their bytes. -/
import KL.Ten
import KL.Parse
import KL.LayoutBytes
namespace KL.Ten
open Parse Ints Bridge
set_option linter.unusedVariables false
text_of Coding Ten.Heads Plane Curve Cells Steps
/-- A number behind the word "more", or else 0. -/
def more : P ℕ := fun s => match Parse.word s with | .ok k s' => if k = keyOf "more" then nat s' else .ok 0 s | .error .. => .ok 0 s
/-- What is behind the word "lean", if it comes. -/
def lean {α : Type} [Text α] (x : α) : P α := fun s => match Parse.word s with | .ok k s' => if k = keyOf "lean" then Text.get s' else .ok x s | .error .. => .ok x s
instance : Text Norm := ⟨do let N : Norm := ⟨← int, ← int, ← int, ← nat, ← nat, ← nat, ← nat, ← nat, ← nat, 0, 0, false⟩; let (less, lower, unsigned) ← lean (0, 0, false); pure { N with less, lower, unsigned },
  fun x => s!"{x.eps} {x.target} {x.gain} {x.shift} {x.top} {x.excess} {x.root} {x.m} {x.spill} lean {put (x.less, x.lower, x.unsigned)}"⟩
instance : Text Group := ⟨do let G : Group := ⟨← nat, ← nat, ← int, ← int, ← Text.get, ← Text.get, ← Text.get, [], []⟩; let (long, spread) ← lean ([], []); pure { G with long, spread },
  fun x => s!"{x.gate} {x.cut} {x.half} {x.base} {put (x.lag, x.slope, x.lift)} lean {put (x.long, x.spread)}"⟩
/-- Behind the word "more": the cells, the output's bits, and whether the divisor is rounded down. -/
instance : Text Soft := ⟨do
    let x : Soft := ⟨← Text.get, ← Text.get, ← Text.get, ← nat, ← int, ← int, ← nat, ← nat, ← nat, ← nat, ← nat, none, 0, false⟩
    fun s => match Parse.word s with | .ok k s' => if k = keyOf "more" then (do pure { x with cells := ← Text.get, bits := ← nat, down := ← Text.get } : P Soft) s' else .ok x s | .error .. => .ok x s,
  fun x => s!"{put (x.exp, x.coarse, x.fine, x.shift, x.bound, x.ceiling, x.top, x.far, x.mask, x.m, x.rest)} more {put (x.cells, x.bits, x.down)}"⟩
instance : Text Value := ⟨do pure ⟨← nat, ← nat, ← nat, ← nat, ← more⟩, fun x => s!"{x.shift} {x.bits} {x.top} {x.excess} more {x.finer}"⟩
instance : Text Half := ⟨do let H : Half := ⟨← Text.get, ← Text.get, ← int, ← int, ← nat, ← more, 0, 0⟩; let (gates, column) ← lean (0, 0); pure { H with gates, column },
  fun x => s!"{put x.toSteps} {put x.groups} {x.weight} {x.loud} {x.bits} more {x.own} lean {x.gates} {x.column}"⟩
instance : Text Router := ⟨do let (a, b, c, d, e, f, g, h) ← Text.get; pure ⟨a, b, c, d, e, f, g, h, ← more⟩, fun ⟨a, b, c, d, e, f, g, h, i⟩ => s!"{put (a, b, c, d, e, f, g, h)} more {i}"⟩
instance : Text Block := ⟨do let (a, b, c, d, e, f, g, h, i, j, k, l, m, n, o) ← Text.get; let (p, q) ← lean (0, 0); pure ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q⟩,
  fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q⟩ => s!"{put (a, b, c, d, e, f, g, h, i, j, k, l, m, n, o)} lean {p} {q}"⟩
text_of Join Longer
instance : Text Dims := ⟨fun s => (do
    if (← Parse.word) ≠ keyOf "sized" then fault "sized" s.pos else match Dims.make (← nat) (← nat) (← nat) (← nat) (← nat) (← nat) (← nat) with | .ok D => pure D | .error why => fault why s.pos : P Dims) s,
  fun D => " ".intercalate ("sized" :: D.list.map toString)⟩
instance : Text Settings := ⟨do
    let (a, b, c, d, e, f, g, h, i, D) ← Text.get; let x : Settings := ⟨a, b, c, d, e, f, g, h, i, D, none⟩
    fun s => match Parse.word s with | .ok k s' => if k = keyOf "longer" then (do pure { x with longer := some (← Text.get) } : P Settings) s' else .ok x s | .error .. => .ok x s,
  fun ⟨a, b, c, d, e, f, g, h, i, D, j⟩ => put (a, b, c, d, e, f, g, h, i, D) ++ j.elim "" (" longer " ++ put ·)⟩
/-- 0 leaves no bytes. -/
def unlessZero (α : Type) [NatCast α] (n : ℕ) : List α := if n = 0 then [] else [n]
instance : Coded Bool := .via Bool.toNat (by decide)
instance {α : Type} [Coded α] : Coded (Array α) := .via (·.toList) fun _ _ => Array.toList_inj.1
instance {α : Type} [Coded α] : Coded (Option α) := .via (·.toList) fun a b h => by cases a <;> cases b <;> simp_all
@[simp] theorem unlessZero_inj {α : Type} [AddMonoidWithOne α] [CharZero α] {a b} : unlessZero α a = unlessZero α b ↔ a = b := by unfold unlessZero; split_ifs <;> simp_all; omega
local macro "apart" : term => `(fun a b h => by cases a <;> cases b <;> simp_all)
local macro "apart'" : term => `(fun a b h => by cases a; cases b; simp only [unlessZero] at h; split_ifs at h <;> simp_all [show ∀ a b : Bool, a.toNat = b.toNat ↔ a = b by decide])
instance : Coded Coding := .via (β := ℕ) (fun | .two => 0 | .three => 1 | .fine => 2 | .finest => 3 | .split => 4) apart
instance : Coded Norm := .via (fun x => ([x.eps, x.target, x.gain], [x.shift, x.top, x.excess, x.root, x.m, x.spill] ++ if (x.less, x.lower, x.unsigned) = (0, 0, false) then [] else [x.less, x.lower, x.unsigned.toNat])) apart'
instance : Coded Heads := .via (fun x => (x.scale, x.shift, x.reach)) apart
instance : Coded Value := .via (fun x => [x.shift, x.bits, x.top, x.excess] ++ unlessZero ℕ x.finer) apart
instance : Coded Plane := .via (β := List ℕ) (fun | .low i => [0, i] | .above => [1] | .below => [2] | .gate i => [3, i]) apart
instance : Coded Curve := .via (fun x => (x.low, x.offset, x.gates)) apart
instance : Coded Cells := .via (fun x => ([x.cell, x.pins], x.units, [x.lengths, x.coarse, x.low, x.high], x.rule, x.gates, x.one, x.direct)) apart
/-- The usual value leaves no bytes. -/
def unusual {α : Type} [Coded α] (usual x : α) : List ℕ := if code x = code usual then [] else 0 :: (code x).map (·.toNat)
@[simp] theorem unusual_inj {α : Type} [Coded α] {u a b : α} : unusual u a = unusual u b ↔ a = b := ⟨fun h => code_inj (by
  unfold unusual at h; split_ifs at h with p q; exacts [p.trans q.symm, List.map_injective_iff.2 (fun _ _ => UInt8.toNat_inj.1) (List.cons.inj h).2]), congrArg _⟩
instance : Coded Soft := .via (fun x => (x.exp, [x.coarse, x.fine], [x.bound, x.ceiling], [x.shift, x.top, x.far, x.mask, x.m, x.rest] ++ unusual (none, 0, false) (x.cells, x.bits, x.down))) apart
instance : Coded Group := .via (fun x => ([x.gate, x.cut], [[x.half, x.base] ++ x.long, x.lag, x.slope, x.lift] ++ if x.spread = [] then [] else [x.spread])) apart'
instance : Coded Steps := .via (fun x => (x.left, x.stages, x.shift)) apart
instance : Coded Half := .via (fun x => (x.toSteps, x.groups, [x.weight, x.loud] ++ unlessZero ℤ x.own ++ if (x.gates, x.column) = (0, 0) then [] else [(x.gates : ℤ), x.column], x.bits)) apart'
instance : Coded Router := .via (fun x => (x.sigmoid, x.share, x.half, [x.bits, x.weightBits, x.far, x.under, x.gap] ++ unlessZero ℕ x.less)) apart
instance : Coded Block := .via (fun x => (x.rotary, [x.q, x.k], [x.boost, x.weight, x.keep] ++ if (x.before, x.column) = (0, 0) then [] else [(x.before : ℤ), x.column], x.v, x.soft, x.scale, x.bits, [x.inner, x.outer], x.code, x.plain, x.router)) apart'
instance : Coded Join := .via (fun x => ([x.live, x.finer], x.weights)) apart
instance : Coded Longer := .via (fun x => ([x.chunk, x.keys, x.bits, x.offset], x.warmth, x.joins)) apart
instance : Coded Dims := .via (·.list) fun a b h => by cases a; cases b; simp_all [Dims.list]
instance : Coded Settings := .via (fun x => (x.code, [x.sum, x.logit, x.unit, x.embedding] ++ unusual none x.longer, x.start, [x.cos, x.sin], x.layers, x.dims)) apart
end KL.Ten
