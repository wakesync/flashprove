-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MontRun.lean: sums modulo q whose running total stays in words. -/
import KL.RunCore
import KL.Mont
namespace KL.Word.Mont
open KL.Run
variable {c : Modulus}
@[specialize] def gather {ι : Type} (next : ι → ι) (g : ι → Mont c) : ℕ → ι → (l h : UInt64) → (ok : _) → W.val ⟨l, h, ok⟩ < c.q.val → Mont c
  | 0, _, l, h, ok, lt => ⟨⟨l, h, ok⟩, lt⟩
  | n + 1, i, l, h, ok, lt => let x : Mont c := ⟨⟨l, h, ok⟩, lt⟩; let a := x + g i; gather next g n (next i) a.1.lo a.1.hi a.1.ok a.2
@[always_inline] instance : Loops (Mont c) := { Loops.plain with
  sum g n lo := gather (· + 1) g n lo 0 0 (by decide) (pos c)
  dot g h n := gather (· + 1) (fun i => g i * h i) n 0 0 0 (by decide) (pos c)
  sum64 g n := gather (· + 1) g n.toNat 0 0 0 (by decide) (pos c)
  dot64 g h n := gather (· + 1) (fun i => g i * h i) n.toNat 0 0 0 (by decide) (pos c) }
theorem gather_nat (g : ℕ → Mont c) : ∀ n i l h ok lt, gather (· + 1) g n i l h ok lt = sumFrom g n i ⟨⟨l, h, ok⟩, lt⟩
  | 0, _, _, _, _, _ => rfl
  | n + 1, _, _, _, _, _ => gather_nat g n ..
theorem gather_word (g : UInt64 → Mont c) : ∀ n (i : ℕ) l h ok lt, gather (· + 1) g n i.toUInt64 l h ok lt = sumFrom (g ·.toUInt64) n i ⟨⟨l, h, ok⟩, lt⟩
  | 0, _, _, _, _, _ => rfl
  | n + 1, i, _, _, _, _ => by rw [gather, show i.toUInt64 + 1 = (i + 1).toUInt64 by simp]; exact gather_word g n ..
instance : Loops.Ok (Mont c) := have p : @Loops.Ok (Mont c) _ _ _ _ .plain := inferInstance
  { p with sum _ _ _ := gather_nat .., dot _ _ _ := gather_nat .., sum64 g _ _ := gather_word g _ 0 .., dot64 _ _ _ _ := gather_word _ _ 0 .. }
end KL.Word.Mont
