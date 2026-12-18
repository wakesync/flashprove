-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- BLAKE2b for the kernel: words as numbers, evaluated at once. Cf. the BLAKE2 reference code (Copyright 2012, Samuel Neves; CC0-1.0) for a part. -/
import Consts.Turns.Base
import Consts.Digest.Unfolded
open Run.Blake2b
namespace Consts.Digest
noncomputable section
def word (k : ℕ) : UInt64 := ⟨⟨⟨Nat.mod k 18446744073709551616, Nat.mod_lt _ (by decide)⟩⟩⟩
def worth (a : UInt64) : ℕ := a.1.1.1
@[simp] theorem word_worth (a) : word (worth a) = a := UInt64.toNat_inj.1 (Nat.mod_eq_of_lt a.toNat_lt)
@[reducible] def addWords : Add UInt64 := ⟨fun a b => word (Nat.add (worth a) (worth b))⟩
@[swift] theorem addWords_eq : @instAddUInt64 = @addWords := congrArg Add.mk (funext₂ fun a b => UInt64.toNat_inj.1 (UInt64.toNat_add a b))
@[reducible] def xorWords : XorOp UInt64 := ⟨fun a b => word (Nat.xor (worth a) (worth b))⟩
@[swift] theorem xorWords_eq : @instXorOpUInt64 = @xorWords := congrArg XorOp.mk (funext₂ fun a b => (word_worth _).symm.trans (congrArg word (UInt64.toNat_xor a b)))
@[reducible] def orWords : OrOp UInt64 := ⟨fun a b => ⟨⟨⟨Nat.lor (worth a) (worth b), (UInt64.toNat_or a b).ge.trans_lt (UInt64.toNat_lt _)⟩⟩⟩⟩
@[swift] theorem orWords_eq : @instOrOpUInt64 = @orWords := congrArg OrOp.mk (funext₂ fun a b => UInt64.toNat_inj.1 (UInt64.toNat_or a b))
@[reducible] def rightWords : ShiftRight UInt64 := ⟨fun a b => ⟨⟨⟨Nat.shiftRight (worth a) (Nat.mod (worth b) 64), (Nat.shiftRight_le ..).trans_lt a.toNat_lt⟩⟩⟩⟩
@[swift] theorem rightWords_eq : @instShiftRightUInt64 = @rightWords := congrArg ShiftRight.mk (funext₂ fun a b => UInt64.toNat_inj.1 (UInt64.toNat_shiftRight a b))
@[reducible] def leftWords : ShiftLeft UInt64 := ⟨fun a b => word (Nat.shiftLeft (worth a) (Nat.mod (worth b) 64))⟩
@[swift] theorem leftWords_eq : @instShiftLeftUInt64 = @leftWords := congrArg ShiftLeft.mk (funext₂ fun a b => UInt64.toNat_inj.1 (UInt64.toNat_shiftLeft a b))
def now {α : Type} (a : UInt64) (f : UInt64 → α) : α := forceN (worth a) fun k => f (word k)
@[simp] theorem now_eq {α} (a) (f : UInt64 → α) : now a f = f a := by simp [now]
#copy rotr64
def turn := methods% Words.Run.Blake2b.rotr64.swift
@[swift] theorem turn_eq : @rotr64 = @turn := Words.Run.Blake2b.rotr64.swift.eq
#copy G
def stir := methods% Words.Run.Blake2b.G.swift
theorem stir_eq : @G = @stir := Words.Run.Blake2b.G.swift.eq
def mix (s t a b c d : UInt64) : Quad := match stir s t a b c d with | ⟨a, b, c, d⟩ => now a fun a => now d fun d => now c fun c => now b fun b => ⟨a, b, c, d⟩
@[swift] theorem mix_eq : @G = @mix := by funext s t a b c d; simp only [mix, now_eq, stir_eq]
/-- The block at the low end of a number. -/
def blockOf (n : ℕ) : MessageBlock := (unfolded% HashCore.Blake.blockPlain load64Plain) (fun _ k => word (Nat.shiftRight n (8 * k))) .empty 0
def settled {α : Type} (S : State) (f : State → α) : α := match S with
  | ⟨⟨a, b, c, d, e, g, h, i⟩, t, u, v, w⟩ => now a fun a => now b fun b => now c fun c => now d fun d => now e fun e => now g fun g => now h fun h => now i fun i =>
    now t fun t => now u fun u => f ⟨⟨a, b, c, d, e, g, h, i⟩, t, u, v, w⟩
/-- updateBlocks, with the state evaluated ahead of each of the first steps. -/
def blocks (steps : ℕ) : type_of% @updateBlocks := Nat.rec updateBlocks (fun _ ih blk n i S => settled S ((unfolded% updateBlocks updateBlocks) ih blk n i)) steps
theorem blocks_eq : ∀ steps, blocks steps = updateBlocks := Nat.rec rfl fun n ih => by
  funext blk k i S; unfold blocks at *; simp only [ih]; simp only [settled, now_eq]; exact (updateBlocks.eq_def ..).symm
#copy blocks finalBlock
end
end Consts.Digest
