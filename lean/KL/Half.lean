-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Half.lean: near matrices at half the distance, and samples of the held check sums. -/
import KL.Math
set_option linter.unusedSectionVars false
namespace KL
open Finset Function
open scoped NNRat

section
variable {F : Type} [Field F]
/-- The first v of every 16 columns give a distance over d. -/
def partF (K : List ℕ → F) (n m v d : ℕ) : Prop := ∀ (z : ℕ → F) (B : Finset ℕ), #B ≤ d →
  (∀ t < m, t % 16 < v → ∑ i ∈ range n, z i * K [i, t] = 0) → (∀ i < n, i ∉ B → z i = 0) → ∀ i < n, z i = 0
/-- One binary fold after the other. -/
def foldsF (ts : List F) (f : List ℕ → F) : List ℕ → F := ts.foldl (fun f t => foldF (lineWeights t) 1 f) f
def eqF (z : ℕ → F) (g h : ℕ) : F := ∏ b ∈ range g, lineWeights (z b) (h / 2 ^ b % 2)
/-- Four folds of the rows: two under the rows of M and two under coins. -/
def cornersF (M : List ℕ → F) (c : ℕ → F) (top : ℕ) (f : List ℕ → F) (l : List ℕ) : F := ∑ j ∈ range (top + 1),
  (if l.getD 2 0 = 1 then c ((top + 1) * (l.getD 1 0 % 2) + j) else M [l.getD 1 0, j]) * f (l.headD 0 :: j :: l.drop 3)
/-- The places' values at a point, under weights. -/
def sampleF (a : ℕ → F) (n : ℕ) (point : List F) (x : List ℕ → F) : F := ∑ i ∈ range n, foldsF point x [i] * a i
variable (r y K : List ℕ → F) (n m e N : ℕ) {α : Type} (a : α → ℕ → F) (point : α → List F)
/-- x is near after the first of N binary folds. -/
def levelF (ts : List F) (x : List ℕ → F) : Prop :=
  sumsF x K (foldsF ts y) n m (.replicate (N - ts.length) 1) ∧ closeF x (foldsF ts r) n (.replicate (N - ts.length) 1) e
/-- Three near matrices of a round whose samples lie on a line do so themselves. -/
def tellsF : Prop := ∀ (ts : List F) (t : Fin 3 → F) (x : Fin 3 → List ℕ → F), ts.length < N → (∀ j, levelF r y K n m e N (ts ++ [t j]) (x j)) →
  let D := (t 2 - t 0) • (x 1 - x 0) - (t 1 - t 0) • (x 2 - x 0)
  (∀ s, sampleF (a s) n ((point s).drop (ts.length + 1)) D = 0) → ∀ i < n, ∀ l, In l (.replicate (N - (ts.length + 1)) 1) → D (i :: l) = 0
/-- A near matrix has the samples v. -/
def sampledF (ts : List F) (v : α → F) : Prop := ∃ x, levelF r y K n m e N ts x ∧ ∀ s, sampleF (a s) n ((point s).drop ts.length) x = v s
/-- The weights of the held columns m .. m + held - 1 under the first g coins, and the point of corner b and the next k. -/
def heldF (held g : ℕ) (w : ℕ → F) (i : ℕ) : F := ∑ h ∈ range held, eqF w g h * K [i, m + h]
def pointF (g k : ℕ) (w : ℕ → F) (b : ℕ) : List F := 0 :: b :: (List.range k).map fun j => w (g + j)
end

/-- References r on (place, row, k bits), their sums y under the first m columns of K, and two row weights M. One toss gives the coins c, and single coins from the labels z and x on. -/
structure Halved where
  (r y K M n m held top e g k count : ℕ) (c : Name) (z x : ℕ)
deriving DecidableEq, Repr
/-- Rounds: the coin, and the samples' slopes on (sample, corner). -/
abbrev Slopes := List (Name × ℕ)
namespace Halved
variable (h : Halved)
def label (j b : ℕ) : ℕ := if b < h.g then h.z + h.g * j + b else h.x + h.k * j + (b - h.g)
def labels : List ℕ := h.c.2 :: (List.range h.count ×ˢ List.range (h.g + h.k)).map (uncurry h.label)
def ids : List ℕ := [h.r, h.y, h.K, h.M]
def names : List Name := h.labels.map (h.c.1, ·)
/-- a is f under the corners' weights and the coins ks. -/
def folded (a f : ℕ) (ks : List Name) (i row u v : Var) (bits : List Var) : Claim :=
  equal (leaf a [i]) ([[(.tie 0, [var v, num 1]), (.vec h.c, [radix [u, row]])], [(.tie 0, [var v, num 0]), leaf h.M [u, row]]].map fun fs =>
    ⟨1, u :: v :: bits ++ [row], ks.zipWith (fun k b => (.bit k 0, [var b])) (u :: v :: bits) ++ leaf f (i :: row :: bits) :: fs⟩)
/-- Sample j, moved along its slopes, is that of u. -/
def sample (start u : ℕ) (steps : Slopes) (p o b : Var) (j : ℕ) : Claim := let at' (id : ℕ) : Factor := (.leaf id, [num j, var b])
  ⟨[], one (at' start) :: ⟨-1, [p, o], leaf u [p] :: (.leaf h.K, [var p, shift h.m o]) :: (List.range h.g).map fun i => (.bit (h.c.1, h.label j i) i, [var o])⟩ ::
    steps.zipIdx.flatMap fun q => [⟨1, [], [coin q.1.1, at' q.1.2]⟩, ⟨-1, [], [if q.2 < 2 then (.tie 0, [(var b).scale q.2, num 1]) else coin (h.c.1, h.label j (h.g + (q.2 - 2))), at' q.1.2]⟩]⟩
variable {F : Type} [Field F] (σ : Leaves F) (ρ : Coins F)
def corners (f : ℕ) : List ℕ → F := cornersF (σ h.M) (ρ h.c) h.top (σ f)
def weights (s : Fin h.count × Fin 2) : ℕ → F := heldF (σ h.K) h.m h.held h.g fun b => ρ (h.c.1, h.label s.1 b) 0
def point (s : Fin h.count × Fin 2) : List F := pointF h.g h.k (fun b => ρ (h.c.1, h.label s.1 b) 0) s.2
def Tells : Prop := tellsF (h.corners σ ρ h.r) (h.corners σ ρ h.y) (σ h.K) h.n h.m h.e (h.k + 2) (h.weights σ ρ) (h.point ρ)
def Sampled (start : ℕ) (steps : Slopes) : Prop := sampledF (h.corners σ ρ h.r) (h.corners σ ρ h.y) (σ h.K) h.n h.m h.e (h.k + 2) (h.weights σ ρ) (h.point ρ) (steps.map (ρ ·.1 0)) fun s =>
  σ start [s.1, s.2] + (steps.zipIdx.map fun q => (ρ q.1.1 0 - (h.point ρ s).getD q.2 0) * σ q.1.2 [s.1, s.2]).sum
/-- The luck of the toss. -/
def Drawn : Prop := distF (σ h.K) h.n h.m (2 * h.e) → distF (σ h.K) h.n (h.m + h.held) (3 * h.e) → h.Tells σ ρ ∧
  (nearF (h.corners σ ρ h.r) (h.corners σ ρ h.y) (σ h.K) h.n h.m (1 :: 1 :: .replicate h.k 1) h.e → nearF (σ h.r) (σ h.y) (σ h.K) h.n h.m (h.top :: .replicate h.k 1) h.e)
end Halved

def errPair (p e : ℕ) : ℚ≥0 := slack / (p - e : ℕ)
def errPoints (p k g count : ℕ) : ℚ≥0 := slack * ((k + 2) * p ^ (k + 4) * ((g + k : ℕ) / p) ^ count)
end KL
