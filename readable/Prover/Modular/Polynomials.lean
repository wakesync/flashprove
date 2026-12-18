-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Prover/Polynomials modulo the prime of a late claim. -/
import Modular.Twins.Summand
import Prover.Modular.Mind
import Prover.Polynomials
noncomputable section
namespace Readable.Direct.Mod.Sumcheck
open KL Finset Function
variable [Setting]
def Shallow (d : ℕ) (f : F → F) : Prop := ∃ P : Polynomial F, P.natDegree ≤ d ∧ ∀ x, f x = P.eval x
theorem Shallow.const {d} (a : F) : Shallow d fun _ => a := ⟨.C a, by simp, by simp⟩
theorem Shallow.add {d} {f g : F → F} : Shallow d f → Shallow d g → Shallow d fun x => f x + g x
  | ⟨P, a, b⟩, ⟨Q, c, d⟩ => ⟨P + Q, Polynomial.natDegree_add_le_of_degree_le a c, by simp [*]⟩
theorem Shallow.mul {d d'} {f g : F → F} : Shallow d f → Shallow d' g → Shallow (d + d') fun x => f x * g x
  | ⟨P, a, b⟩, ⟨Q, c, d⟩ => ⟨P * Q, Polynomial.natDegree_mul_le_of_le a c, by simp [*]⟩
/-- What a definition holds. -/
def _root_.Readable.Direct.Mod.ArrV.held (a : ArrV) : ArrV := ⟨a.shape, clip (tops a.shape) a⟩
def constantsF (xs : List ℤ) : ArrV :=
  ArrV.held ⟨[xs.length], onFirst fun i => onNone ((xs.map (Int.cast : ℤ → F)).mapIdx fun j x => x * if i = j then 1 else 0).sum⟩
/-- The coins as a point, 0 behind the last. -/
def pointOf (r : List CoinV) (a : ℕ) : F := (r.map (·.val 0)).getD a 0
def corner (v b : ℕ) : F := (v / 2 ^ b % 2 : ℕ)
def cubeOf (n : ℕ) (G : (ℕ → F) → F) : F := ∑ v ∈ range (2 ^ n), G (corner v)
/-- Degree at most d a in variable a, for the first n. -/
def Low (n : ℕ) (d : ℕ → ℕ) (G : (ℕ → F) → F) : Prop := ∀ a < n, ∀ ρ, Shallow (d a) fun x => G (update ρ a x)
/-- eq at the n coordinates from first on. -/
def eqOn (ρ : ℕ → F) (first n i : ℕ) : F := ∏ b ∈ range n, if i / 2 ^ b % 2 = 1 then ρ (first + b) else 1 - ρ (first + b)
def laneF (ρ : ℕ → F) (v : ℕ) : F := eqOn ρ 0 5 v

end Readable.Direct.Mod.Sumcheck
namespace Readable.Direct.Mod.Summand.V
open KL Finset Sumcheck
variable [Setting]
variable (s : Summand.V) (ρ : ℕ → F)
def sizes (axes : List ℕ) : List ℕ := axes.map (s.dims[·]!.size)
def eq (a i : ℕ) : F := eqOn ρ s.dims[a]!.first (log2 s.dims[a]!.size) i
/-- The weights on an axis that the sum-check returns. -/
def weight (a i : ℕ) : F := if s.lanes = some a then laneF ρ i else s.eq ρ a i
/-- The inner product of an operand and weights on its axes. -/
def under (axes : List ℕ) (x : Values) (w : ℕ → ℕ → F) : F := overAll (s.sizes axes) fun is => x is * (axes.zipWith w is).prod
/-- The missing coins and the known operands. -/
def factor (n : ℕ) : F := (∏ a ∈ range n with a ∉ Summand.bound.V s, ρ a) * if s.kept then 1 else
  (s.known.map fun q => s.under q.1 q.2 fun a i => if Summand.alongNodes.V s q.1 a then laneF ρ i else s.eq ρ a i).prod
/-- The product, with these numbers for the unknown operands. -/
def product (n : ℕ) (x : ℕ → F) : F := s.factor ρ n * ∏ i ∈ range s.unknown.length, x i ^ s.unknown[i]!.2
/-- Unknown operand i, of these values, at the point. -/
def operand (Y : ℕ → Values) (i : ℕ) : F := s.under s.unknown[i]!.1 (Y i) (s.weight ρ)
/-- **The value of a summand**, with these values of its unknown operands. -/
def value (Y : ℕ → Values) : F := overAll (s.dims.map (·.size)) fun is =>
  (s.known.map fun q => q.2 (q.1.map (is[·]!))).prod * ∏ i ∈ range s.unknown.length, Y i (s.unknown[i]!.1.map (is[·]!)) ^ s.unknown[i]!.2
end Readable.Direct.Mod.Summand.V
namespace Readable.Direct.Mod.Sumcheck
open KL Finset Function
variable [Setting]
variable (g : Degrees)
/-- The exponent of entry i of a round's message. -/
def exponent (i : ℕ) : ℕ := if i = 0 then 0 else i + 1
def blocks : List (ℕ × ℕ × ℕ × ℕ) := let steep := if g.E > g.D then steepRounds + 1 else 0
  [(0, g.E, 0, steep), (steep * g.E, g.D, steep, g.rounds + 1 - steep)].filter (·.2.2.2 > 0)
def rankF (j t : ℕ) : F := (∑ i ∈ range g.more, (if j = i then 1 else 0) * if t = g.masks - g.more + i then 1 else 0) +
  ((blocks g).map fun x => ((List.range' 1 (x.2.1 - 1)).map fun e => ∑ i ∈ range x.2.2.2,
      (if j = g.first e + x.2.2.1 + i then 1 else 0) * if t = x.1 + e + x.2.1 * i then (1 : F) else 0).sum +
    ∑ m ∈ range x.2.2.2, ∑ i ∈ range x.2.2.2, ((if j = g.first 0 + g.rounds + 1 - x.2.2.1 - x.2.2.2 + m then 1 else 0) *
      if t = x.1 + x.2.1 * i then 1 else 0) * if m + i = x.2.2.2 - 1 then 1 else 0).sum
def bands : List (ℕ × ℕ) := [(g.D - 1, max 1 (g.D - 1))] ++ if g.E > g.D then [(g.E - 1, g.E - g.D)] else []
def nextProducts (x : F) (a : ℕ) (before : ArrV) : ArrV := ArrV.held ⟨[a + 1], onFirst fun i => onNone
  ((if i = a then 1 else 0) * x + ∑ h ∈ range a, (if i = h then 1 else 0) * x * before [h])⟩
def nextPowers (x : F) (a : ℕ) (before : List ArrV) : List ArrV := ((bands g).zip before).map fun q =>
  if g.reach q.1.1 ≤ a + 1 then q.2 else ArrV.held ⟨[q.1.2], onFirst fun e => onNone
    (((List.range' (q.1.1 + 1 - q.1.2) q.1.2).map fun d => (if e = q.1.1 - d then 1 else 0) * x ^ d).sum + q.2 [e])⟩
def productsF (ρ : ℕ → F) : ℕ → ArrV | 0 => default | a + 1 => nextProducts (ρ a) a (productsF ρ a)
def powersF (ρ : ℕ → F) : ℕ → List ArrV | 0 => (bands g).map fun _ => default | a + 1 => nextPowers g (ρ a) a (powersF ρ a)
def upF : ArrV := constantsF ((List.range (g.rounds + 1)).map (2 ^ ·))
def downF : ArrV := constantsF ((List.range (g.rounds + 1)).map fun m => 2 ^ (g.rounds - m))
def bandTerm (b : ℕ) (x : (ℕ × ℕ) × ArrV) (j : ℕ) : F :=
  let len := g.reach x.1.1 + 1 - b; let ones := constantsF ((List.range len).map fun x => (2 * (len - 1) - x : ℕ) * 2 ^ x / 2)
  let rank (e m : ℕ) : F := if (g.reach x.1.1 + 1) * e + (g.first x.1.1 + b) + m = j then 1 else 0
  (if len > 1 then ∑ e ∈ range x.1.2, ∑ m ∈ range len, rank e m * ones [m] else 0) +
    if b > 1 then ∑ e ∈ range x.1.2, ∑ m ∈ range len, rank e m * upF g [m] * x.2 [e] else 0
def shareFrom (products : ArrV) (powers : List ArrV) (b n j : ℕ) : F := let later := g.rounds - b; let a := b - 1
  if n > g.D ∧ later = 0 then if n - 1 - g.D = j then 1 else 0
  else if n > 0 then (if g.first (n - 1) + a = j then 1 else 0) + ∑ i ∈ range a, (if g.first (n - 1) + i = j then 1 else 0) * products [i] +
    ∑ m ∈ range (g.reach n - a), (if g.first n + b + m = j then 1 else 0) * upF g [m]
  else ((if g.first 0 + later = j then 1 else 0) + ∑ h ∈ range later, (if g.first 0 + h = j then 1 else 0) * downF g [b + h] +
    if later > 0 then ∑ y ∈ range g.more, ((2 ^ (later - 1) : ℤ) : F) * if y = j then 1 else 0 else 0) +
    (((((bands g).zip powers).filter fun q => b ≤ g.reach q.1.1 ∧ n = 0 ∧ 0 < q.1.1).map (bandTerm g b)).map (· j)).sum
/-- The share of the coefficient of X^n after b rounds have begun, on ranks. -/
def shareF (b n : ℕ) (ρ : ℕ → F) : ℕ → F := shareFrom g (productsF ρ (b - 1)) (powersF g ρ (b - 1)) b n
/-- The sum over the corners of the variables from a on. -/
def part (n : ℕ) (G : (ℕ → F) → F) (a : ℕ) (ρ : ℕ → F) : F := ∑ v ∈ range (2 ^ (n - a)), G fun b => if b < a then ρ b else corner v (b - a)
/-- Mask number t, or 0. -/
def maskAt (masks : Option SecretV) (μ : Meanings) (t : ℕ) : F := masks.elim 0 (·.at μ 1 [t])
/-- The products of secrets, with X n i for operand i of summand n, under the pads. -/
def paddedAt (ss : List Summand.V) (σ : ℕ → F) (X : ℕ → ℕ → (ℕ → F) → F) (ρ : ℕ → F) : F :=
  ∑ n ∈ range ss.length with Summand.masked.V (ss[n]!), ss[n]!.product ρ g.rounds fun i =>
    X n i ρ + (ρ (g.rounds - 1) ^ 2 - ρ (g.rounds - 1)) * σ (g.masks + (padsOf.V (ss.take n) + i))
/-- The masks' part of a message. -/
def shareOf (σ : ℕ → F) (b n : ℕ) (ρ : ℕ → F) : F := ∑ j ∈ range g.masks, ∑ t ∈ range g.masks, shareF g b n ρ j * rankF g j t * σ t
end Readable.Direct.Mod.Sumcheck
