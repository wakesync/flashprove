-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From FlashProve 0.16.0, lean/Run/Blake2b/ResumeThm.lean, unchanged but for this line and the imports. Paths and line numbers in comments are that release's. Cf. the BLAKE2 reference code (Copyright 2012, Samuel Neves; CC0-1.0) for a part.
import HashCore.Blake2b.WordsThm
/-!
# The loop over whole blocks

* updateBlocks_congr, updateBlocks_shift: which blocks the loop reads.

Source. updateBlocks_succ and updateBlocks_one write out again the step of updateBlocks (Hash.lean):
incrementCounter, then compress. They follow, at one remove, what Hash.lean names as its source.
Hash.lean's head says (its lines 10 to 13, copied here):
The definitions of sections 2 to 5 are adapted from blake2b-ref.c, blake2.h and blake2-impl.h of the
BLAKE2 reference source code package (reference C implementations), Copyright 2012, Samuel Neves.
The files' head offers "the CC0, the OpenSSL Licence, or the Apache Public License 2.0, at your
option"; they are used here under CC0 1.0 Universal (SPDX: CC0-1.0).
-/
namespace Run.Blake2b

theorem updateBlocks_zero (blk : Nat → MessageBlock) (i : Nat) (S : State) :
    updateBlocks blk 0 i S = S := rfl

theorem updateBlocks_succ (blk : Nat → MessageBlock) (n i : Nat) (S : State) :
    updateBlocks blk (n + 1) i S =
      updateBlocks blk n (i + 1) (compress (incrementCounter S 128) (blk i)) := rfl

/-- One block: the two equations above, one after the other. -/
theorem updateBlocks_one (blk : Nat → MessageBlock) (i : Nat) (S : State) :
    updateBlocks blk 1 i S = compress (incrementCounter S 128) (blk i) :=
  (updateBlocks_succ blk 0 i S).trans (updateBlocks_zero blk (i + 1) _)

/-- The loop reads the blocks i, .., i + n - 1 only. -/
theorem updateBlocks_congr {blk blk' : Nat → MessageBlock} (n i : Nat) (S : State)
    (e : ∀ j, i ≤ j → j < i + n → blk j = blk' j) :
    updateBlocks blk n i S = updateBlocks blk' n i S := by
  induction n generalizing i S with
  | zero => rfl
  | succ n ih =>
    rw [updateBlocks_succ, updateBlocks_succ, e i (Nat.le_refl _) (by omega)]
    exact ih _ _ (fun j h1 h2 => e j (by omega) (by omega))

/-- The loop from block k + i on is the loop from block i on of the blocks numbered from k. -/
theorem updateBlocks_shift (blk : Nat → MessageBlock) (k n i : Nat) (S : State) :
    updateBlocks blk n (k + i) S = updateBlocks (fun j => blk (k + j)) n i S := by
  induction n generalizing i S with
  | zero => rfl
  | succ n ih =>
    rw [updateBlocks_succ, updateBlocks_succ]
    exact ih (i + 1) _

end Run.Blake2b
