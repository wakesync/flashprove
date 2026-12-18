-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BinWord.lean: products in the binary fields on words. -/
import KL.ExtWord
import KL.RunCore
import HashCore.HashPts
namespace KL.Late
open HashCore Quick Finset

@[noinline] def mul (a b : @& Ef) : Ef := mulIn a b
@[simp] theorem mul_eq (a b : Ef) : mul a b = a * b := mulIn_eq a b

def invLoop (acc s : Ef) : ℕ → Ef
  | 0 => acc
  | n + 1 => let t := mul s s; invLoop (mul acc t) t n
def inv (a : Ef) : Ef := invLoop 1 a (64 * extTop + 63)

/-- The sum of f i for i below n, added to s. -/
@[specialize] def total (f : ℕ → Ef) (s : Ef) : ℕ → Ef
  | 0 => s
  | n + 1 => total f (add s (f n)) n
@[simp] theorem total_eq (f : ℕ → Ef) (n) : ∀ s, total f s n = s + ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => intro s; rw [total, ih, sum_range_succ, add_eq]; ring
open Run Function
/-- E with the quick product. -/
def X := Ef
@[always_inline] instance : Add X := ⟨add⟩
@[always_inline] instance : Sub X := ⟨add⟩
@[always_inline] instance : Mul X := ⟨mul⟩
instance : Zero X := ⟨(0 : Ef)⟩
instance : One X := ⟨(1 : Ef)⟩
instance : IntCast X := ⟨fun z => if z % 2 = 1 then 1 else 0⟩
instance : DecidableEq X := inferInstanceAs (DecidableEq Ef)
theorem cast_odd (z : ℤ) : (if z % 2 = 1 then 1 else 0 : Ef) = z := by
  conv_rhs => rw [← Int.emod_add_mul_ediv z 2]
  rcases Int.emod_two_eq_zero_or_one z with h | h <;> simp [h, Ef.two_eq_zero]
@[specialize] def gather {ι : Type} (next : ι → ι) (g h : ι → X) : ℕ → ι → (x y : UInt64) → X
  | 0, _, x, y => ⟨⟨x⟩, ⟨y⟩⟩
  | n + 1, i, x, y => let a := h i; if a.c0.v ||| a.c1.v = 0 then gather next g h n (next i) x y else let b := g i; if b.c0.v ||| b.c1.v = 0 then gather next g h n (next i) x y else
    let c := mulIn b a; gather next g h n (next i) (x ^^^ c.c0.v) (y ^^^ c.c1.v)
@[always_inline] instance : Loops X := { Loops.plain with
  dot g h n := gather (· + 1) g h n 0 0 0
  dot64 g h n := gather (· + 1) g h n.toNat 0 0 0 }
theorem gather_eq {ι : Type} (next) (f : ℕ → ι) (step : ∀ i, next (f i) = f (i + 1)) (g h : ι → X) : ∀ n i x y, gather next g h n (f i) x y = sumFrom (fun i => g (f i) * h (f i)) n i ⟨⟨x⟩, ⟨y⟩⟩
  | 0, _, _, _ => rfl
  | n + 1, i, x, y => by
    simp only [gather, sumFrom, step, gather_eq next f step g h n]
    have z {a : Ef} (h : a.c0.v ||| a.c1.v = 0) : a = 0 := have := UInt64.or_eq_zero_iff.1 h; Ef.ext (congrArg Bf.mk this.1) (congrArg Bf.mk this.2)
    split_ifs with a b; rotate_right; · rfl
    all_goals exact congrArg _ ((congrArg _ ((mul_eq ..).trans (mul_eq_zero.2 (by first | exact .inl (z b) | exact .inr (z a))))).trans (add_zero (M := Ef) _)).symm
theorem loops : Loops.Ok X := have p : @Loops.Ok X _ _ _ _ .plain := inferInstance
  ⟨fun _ _ _ => rfl, fun g h _ => gather_eq _ id (fun _ => rfl) g h _ 0 .., fun _ _ _ => rfl, fun _ _ _ => rfl, fun g h _ _ => gather_eq _ Nat.toUInt64 (by simp) g h _ 0 .., fun _ _ => rfl, fun _ _ => rfl, p.get, fun _ _ _ _ => rfl⟩
noncomputable instance field : Field X :=
  letI : Neg X := inferInstanceAs (Neg Ef); letI : Inv X := inferInstanceAs (Inv Ef); letI : Div X := inferInstanceAs (Div Ef)
  letI : SMul ℕ X := inferInstanceAs (SMul ℕ Ef); letI : SMul ℤ X := inferInstanceAs (SMul ℤ Ef)
  letI : SMul ℚ≥0 X := inferInstanceAs (SMul ℚ≥0 Ef); letI : SMul ℚ X := inferInstanceAs (SMul ℚ Ef)
  letI : Pow X ℕ := inferInstanceAs (Pow Ef ℕ); letI : Pow X ℤ := inferInstanceAs (Pow Ef ℤ)
  letI : NatCast X := inferInstanceAs (NatCast Ef); letI : NNRatCast X := inferInstanceAs (NNRatCast Ef); letI : RatCast X := inferInstanceAs (RatCast Ef)
  Injective.field (K := X) (L := Ef) (fun a : X => a) (fun _ _ h => h) rfl rfl add_eq mul_eq (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) cast_odd (fun _ => rfl) (fun _ => rfl)
def toK (a : X) : Ef := a
theorem toK_mul (a b : X) : toK (@HMul.hMul X X X (@instHMul X field.toMul) a b) = toK a * toK b := by rw [show field.toMul = instMulX from rfl]; exact mul_eq a b
noncomputable def same : X →+* Ef := ⟨⟨⟨toK, rfl⟩, toK_mul⟩, rfl, fun _ _ => rfl⟩
end KL.Late
