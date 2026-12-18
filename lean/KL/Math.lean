-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Math.lean: coins from the hash's strings, what a draw makes, and the properties of arrays that coins make true. -/
import KL.ShortDeal
import KL.Prime
import KL.ThirdCoin
import KL.Ext
import Face.RoundByRound
import Face.RegimeBounds
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat

/-- A prime of 128 bits. -/
class Big (p : ℕ) : Prop where
  prime : p.Prime
  low : 2 ^ 127 + 2 < p
  high : p < 2 ^ 128
instance (p : ℕ) [h : Big p] : Fact p.Prime := ⟨h.prime⟩

/-! ## Coins -/

/-- The numbers of one toss, by label and place; a label has so many strings of 32 bytes. -/
abbrev Raw := ℕ → ℕ → ℕ
def rawOf (counts : List ℕ) (coins : List Bytes) : Raw := fun l i =>
  if i < counts.getD l 0 then number (coins.getD ((counts.take l).sum + i) []) else 0
noncomputable def Pr (counts : List ℕ) (event : Raw → Prop) : ℝ≥0∞ := chance (List.range counts.sum) fun coins => event (rawOf counts coins)
/-- A coin is neither 0 nor 1. -/
def coinOf (p : ℕ) (x : ℕ) : ZMod p := (2 + x % (p - 2) : ℕ)
def coinsOf (p : ℕ) (raw : Raw) : ℕ → ℕ → ZMod p := fun l i => coinOf p (raw l i)
/-- What coins lose against uniform elements, for at most 2 ^ 60 strings. -/
def slack : ℚ≥0 := 1 + 1 / 2 ^ 60
noncomputable def up (q : ℚ≥0) : ℝ≥0∞ := ((q : NNReal) : ℝ≥0∞)
/-- The number of an index of a shape. -/
def flat : List ℕ → List ℕ → ℕ
  | _ :: ns, i :: l => i * volume ns + flat ns l
  | _, _ => 0
abbrev In (l shape : List ℕ) : Prop := List.Forall₂ (· ≤ ·) l shape

/-- The public leaves that a draw makes from the strings of one label. -/
inductive Made
  | points | groups (n m : ℕ) | spots (n t : ℕ) | bits (shape : List ℕ) | matrix (kind : ℕ) (shape : List ℕ) (bound : ℕ) | far (g : ℕ) | lanes (n : ℕ)
  | ext (n : ℕ) | cells (n t cell : ℕ) | prime | late (n : ℕ)
  | third (n : ℕ) | expo (n : ℕ) | wires (R q : ℕ) | many (g m : ℕ)
  | bytes (n m : ℕ) (packed : Bool) | lot (d : Lot)
deriving DecidableEq, Repr
def Made.shape : Made → List ℕ
  | .points | .far _ => [1] | .groups n m => [m - 1, n - 1] | .spots n t => [t - 1, n - 1] | .bits shape | .matrix _ shape _ => shape | .lanes n => [127, n - 1]
  | .ext n => [n - 1, extTop] | .cells n t _ => [t - 1, n - 1] | .prime => [0] | .late n => [n - 1]
  | .third n | .expo n => [n - 1, 1] | .wires R q => [R * (q - 1) - 1, q - 1] | .many _ m => [m - 1]
  | .bytes n m _ => [n - 1, m - 1] | .lot d => [d.rows - 1, d.places - 1]
/-- 128 rows of bits, in runs of 32 columns. -/
def lane (k j : ℕ) : ℕ := 4096 * (j / 32) + 32 * k + j % 32
def groupPlace (n m : ℕ) (x : ℕ → ℕ) (s : ℕ) : ℕ := s * n / m + x s % ((s + 1) * n / m - s * n / m)
/-- Word h of a binary coin. -/
def extWord (x h : ℕ) : ℕ := if h = extTop then 2 ^ 63 + x / 2 ^ (64 * h) % 2 ^ 63 else x / 2 ^ (64 * h) % 2 ^ 64
/-- Its free bits. -/
def coinBits : ℕ := 64 * extTop + 63
/-- The list of cells after so many swaps. -/
def cellList (n cell : ℕ) (x : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => id
  | q + 1 => cellList n cell x q ∘ Equiv.swap q (q + x q % (n - q * cell) / cell)
def cellPlace (n cell : ℕ) (x : ℕ → ℕ) (q : ℕ) : ℕ := cell * cellList n cell x (q + 1) q + x q % (n - q * cell) % cell
/-- The bucket of line s: a row of q - 1 lines has a shift of its own. -/
def wireOf (q : ℕ) (x : ℕ → ℕ) (s : ℕ) : ℕ := (s % (q - 1) + x (s / (q - 1)) % q) % q
/-- A coin, or g times its square. -/
def farPoint (p g x : ℕ) : ZMod p := if g = 0 then coinOf p x else g * coinOf p x ^ 2
/-- The sum of the sizes in a column; a column of a drawn matrix is 0 unless this keeps its bound. -/
def sizes {p : ℕ} (K : List ℕ → ZMod p) (n : ℕ) (l : List ℕ) : ℕ := ∑ i ∈ range n, (K (i :: l)).valMinAbs.natAbs
def Made.val {p : ℕ} [Big p] (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p) (x : ℕ → ℕ) (made : Made) : List ℕ → ZMod p := clip made.shape fun l => match made with
  | .points => coinOf p (x (l.headD 0))
  | .far g => g * coinOf p (x (l.headD 0)) ^ 2
  | .many g _ => farPoint p g (x (l.headD 0))
  | .groups n m => if l.getD 1 0 = groupPlace n m x (l.headD 0) then 1 else 0
  | .spots n _ => if l.getD 1 0 = x (l.headD 0) % n then 1 else 0
  | .bits shape => if (x (flat shape l / 256)).testBit (flat shape l % 256) then 1 else 0
  | .lanes _ => let i := lane (l.headD 0) (l.getD 1 0); if (x (i / 256)).testBit (i % 256) then 1 else 0
  | .ext _ => (extWord (x (l.headD 0)) (l.getD 1 0) : ℕ)
  | .cells n _ cell => if l.getD 1 0 = cellPlace n cell x (l.headD 0) then 1 else 0
  | .prime => (primeOf x : ℕ)
  | .late _ => (lateCoin (x (l.headD 0)) : ℕ)
  | .third _ => (coinG (x (l.headD 0)) / 2 ^ (64 * l.getD 1 0) % 2 ^ 64 : ℕ)
  | .expo _ => (expoOf (x (l.headD 0)) / 2 ^ (64 * l.getD 1 0) % 2 ^ 64 : ℕ)
  | .wires _ q => if l.getD 1 0 = wireOf q x (l.headD 0) then 1 else 0
  | .bytes _ m packed => if l.getD 1 0 = digitAt packed (byteOf x) (l.headD 0) % m then 1 else 0
  | .lot d => if l.getD 1 0 = d.place (digitAt d.packed (byteOf x)) (l.headD 0) then 1 else 0
  | .matrix kind shape B => if sizes (gen kind x) (shape.headD 0 + 1) l.tail ≤ B then gen kind x l else 0
/-- The first two of many points. -/
def Made.two : Made → Made | .many g _ => if g = 0 then .points else .far g | m => m
/-- The label has strings enough, and the sizes make sense. -/
def Made.fits (count : ℕ) : Made → Bool
  | .points => 2 ≤ count | .many g m => 2 ≤ m ∧ m ≤ count ∧ g < 2 ^ 127 | .groups n m => 0 < m ∧ m ≤ n ∧ m ≤ count ∧ n ≤ 2 ^ 60 | .spots n t => 0 < t ∧ 0 < n ∧ t ≤ count ∧ n ≤ 2 ^ 60
  | .bits shape => volume shape ≤ 256 * count | .matrix .. => true | .far g => 2 ≤ count ∧ 0 < g ∧ g < 2 ^ 127
  | .lanes n => 16 * ((n - 1) / 32 + 1) ≤ count | .ext n => 0 < n ∧ n ≤ count
  | .cells n t cell => 0 < t ∧ 0 < cell ∧ cell ∣ n ∧ t * cell ≤ n ∧ t ≤ count ∧ n ≤ 2 ^ 60
  | .prime => 209 * 16384 ≤ count | .late n | .third n | .expo n => 0 < n ∧ n ≤ count
  | .wires R q => 0 < R ∧ R ≤ count ∧ 2 ≤ q ∧ q ≤ 2 ^ 60
  | .bytes n m packed => 0 < m ∧ digitBytes packed n ≤ 32 * count | .lot d => d.ok

/-! ## Check sums -/

section
variable {F : Type} [Field F]
/-- Equal but at e of the n places. -/
def closeF (a b : List ℕ → F) (n : ℕ) (rows : List ℕ) (e : ℕ) : Prop :=
  ∃ B : Finset ℕ, #B ≤ e ∧ ∀ i < n, i ∉ B → ∀ l, In l rows → a (i :: l) = b (i :: l)
def sumsF (x K y : List ℕ → F) (n m : ℕ) (rows : List ℕ) : Prop :=
  ∀ t < m, ∀ l, In l rows → y (t :: l) = ∑ i ∈ range n, x (i :: l) * K [i, t]
def nearF (r y K : List ℕ → F) (n m : ℕ) (rows : List ℕ) (e : ℕ) : Prop := ∃ x, sumsF x K y n m rows ∧ closeF x r n rows e
/-- The code of K has distance over d. -/
def distF (K : List ℕ → F) (n m d : ℕ) : Prop := ∀ (z : ℕ → F) (B : Finset ℕ), #B ≤ d →
  (∀ t < m, ∑ i ∈ range n, z i * K [i, t] = 0) → (∀ i < n, i ∉ B → z i = 0) → ∀ i < n, z i = 0
/-- The fold of the second index under weights. -/
def foldF (w : ℕ → F) (top : ℕ) (f : List ℕ → F) (l : List ℕ) : F := ∑ j ∈ range (top + 1), w j * f (l.headD 0 :: j :: l.tail)
def lineWeights (c : F) (j : ℕ) : F := if j = 1 then c else 1 - c
/-- Each of the t rows of M picks one of n places. -/
def oneHotF (M : List ℕ → F) (t n : ℕ) : Prop := ∀ s < t, ∃ i < n, ∀ i', M [s, i'] = if i' = i then 1 else 0
/-- a and b agree at the places that M picks among the n from off on. -/
def agreeF (M a b : List ℕ → F) (t off n : ℕ) (rows : List ℕ) : Prop :=
  ∀ s < t, ∀ l, In l rows → ∑ i ∈ range n, M [s, i] * a ((off + i) :: l) = ∑ i ∈ range n, M [s, i] * b ((off + i) :: l)

/-! ## Whole numbers -/

def withinF (a : List ℕ → F) (shape : List ℕ) (lo hi : ℤ) : Prop := ∀ l, In l shape → ∃ n : ℤ, lo ≤ n ∧ n ≤ hi ∧ a l = n
/-- Integers that aren't negative, with a total of at most T. -/
def tallyF (a : List ℕ → F) (shape : List ℕ) (T : ℕ) : Prop :=
  ∃ t : List ℕ → ℕ, (∀ l, In l shape → a l = t l) ∧ ((box shape).map t).sum ≤ T
/-- Blocks of u + 1 rows of A and u' + 1 rows of B: if their subset sums of y are small, so is y. -/
def subsetsF (y A B : List ℕ → F) (row col blocks u u' R : ℕ) : Prop :=
  withinF (fun l => ∑ i ∈ range (row + 1), ∑ n ∈ range (col + 1), y [i, n] * (A [l.headD 0, l.getD 1 0, i] * B [l.headD 0, l.getD 2 0, n]))
    [blocks, u, u'] (-R) R → withinF y [row, col] (-(4 * R)) (4 * R)
def diagonal (d : ℕ) : ℕ := [0, 1, 4, 9, 11].getD d 0
/-- 128 rows of A and of B: if the subset sums of y on five diagonals are small, so is y. -/
def diagonalsF (y A B : List ℕ → F) (row col R : ℕ) : Prop :=
  withinF (fun l => ∑ i ∈ range (row + 1), ∑ n ∈ range (col + 1), y [i, n] * (A [l.getD 1 0, i] * B [(l.getD 1 0 + diagonal (l.headD 0)) % 128, n]))
    [4, 127] (-R) R → withinF y [row, col] (-(4 * R)) (4 * R)

/-! ## Reed-Solomon words: f [position, row], answers [point, row], points z [j], coefficients w [column, row] -/

/-- n positions, len coefficients, lists within e places; slack is 1024 at agreement (1 + 1/1024) sqrt rate. Answers leave out the first skip coefficients. -/
structure Code where
  (n len e slack : ℕ)
  skip : ℕ := 0
deriving DecidableEq, Repr
def Code.exact (C : Code) : Bool := 0 < C.len ∧ C.len + C.e ≤ C.n ∧ C.n ≤ 2 ^ 35
def Code.johnson (C : Code) : Bool := C.exact ∧ 2 ≤ C.len ∧ 0 < C.e ∧ 0 < C.slack ∧ (C.slack + 1) ^ 2 * (C.len - 1) * C.n ≤ C.slack ^ 2 * (C.n - C.e) ^ 2
def Code.list (C : Code) : ℕ := Regime.johnsonListBound C.n C.len (C.n - C.e)
def Code.line (C : Code) : ℕ := Regime.closedChallengeBound C.n C.len C.slack
def evalF (w : ℕ → F) (len : ℕ) (x : F) : F := ∑ c ∈ range len, w c * x ^ c
/-- The same sum from column skip on. -/
def pastF (w : ℕ → F) (skip len : ℕ) (x : F) : F := ∑ c ∈ range (len - skip), w (skip + c) * x ^ (skip + c)
/-- Equal on the columns that answers read. -/
def Code.alike (C : Code) (w w' : ℕ → F) : Prop := ∀ c < C.len, C.skip ≤ c → w c = w' c
variable (pt : ℕ → F)
/-- The rows lo .. lo + cnt - 1 agree with the code words of w's rows on one set, and fit the answers. -/
def memberF (w f ans z : List ℕ → F) (lo cnt : ℕ) (C : Code) : Prop :=
  (∀ s < cnt, ∀ j < 2, ans [j, lo + s] = pastF (fun c => w [c, s]) C.skip C.len (z [j])) ∧
  ∃ B : Finset ℕ, #B ≤ C.e ∧ ∀ i < C.n, i ∉ B → ∀ s < cnt, f [i, lo + s] = evalF (fun c => w [c, s]) C.len (pt i)
def rowF (w : ℕ → F) (f ans z : List ℕ → F) (r : ℕ) (C : Code) : Prop := memberF pt (fun l => w (l.headD 0)) f ans z r 1 C
/-- The points tell the members of each row's list apart, on the columns that answers read. -/
def outsideF (f z : List ℕ → F) (rows : ℕ) (C : Code) : Prop :=
  ∀ r < rows, ∀ ans w w', rowF pt w f ans z r C → rowF pt w' f ans z r C → C.alike w w'
/-- The points tell them apart from the rows of g. -/
def pinnedF (g f z : List ℕ → F) (rows : ℕ) (C : Code) : Prop :=
  ∀ r < rows, ∀ ans w, rowF pt w f ans z r C → (∀ j < 2, ans [j, r] = pastF (fun c => g [c, r]) C.skip C.len (z [j])) → C.alike w fun c => g [c, r]
/-- Two rows of b, plus cnt rows of f under two weights each: one fold over the prime's square. -/
def mixF (m : ℕ → F) (b : List ℕ → F) (lo₀ : ℕ) (f : List ℕ → F) (lo cnt : ℕ) (l : List ℕ) : F :=
  b [l.headD 0, lo₀ + l.getD 1 0] + ∑ j ∈ range cnt, m (cnt * l.getD 1 0 + j) * f [l.headD 0, lo + j]
def agreementF (m : ℕ → F) (b a : List ℕ → F) (lo₀ : ℕ) (f ans : List ℕ → F) (lo cnt : ℕ) (z : List ℕ → F) (C : Code) : Prop :=
  ∀ w, memberF pt w (mixF m b lo₀ f lo cnt) (mixF m a lo₀ ans lo cnt) z 0 2 C →
    ∃ w₀ w₁, memberF pt w₀ b a z lo₀ 2 C ∧ (∀ j < cnt, rowF pt (fun c => w₁ [c, j]) f ans z (lo + j) C) ∧
      ∀ c < C.len, ∀ s < 2, w [c, s] = mixF m w₀ 0 w₁ 0 cnt [c, s]
open Classical in
/-- The value of a word: row by row a member that fits, or 0. -/
noncomputable def valueF (f ans z : List ℕ → F) (rows : ℕ) (C : Code) : List ℕ → F := clip [C.len - 1, rows - 1] fun l =>
  if h : ∃ w, rowF pt w f ans z (l.getD 1 0) C then h.choose (l.headD 0) else 0
end

/-- The two points in the 32 bytes of a commitment's sample. -/
def samplePoints (p : ℕ) [Big p] (point : Bytes) : List ℕ → ZMod p := clip [1] fun l => (number ((point.drop (16 * l.headD 0)).take 16) : ℕ)

/-! ## Sets -/

/-- Leaves with their shapes. -/
abbrev Parts := List (ℕ × List ℕ)
def Parts.size (parts : Parts) : ℕ := (parts.map (volume ·.2)).sum
section
variable {p : ℕ} [Big p]
/-- All entries of the parts, behind the indices pre. -/
def bag (σ : Leaves (ZMod p)) (pre : List ℕ) (parts : Parts) : List (ZMod p) := parts.flatMap fun q => (box q.2).map fun l => σ q.1 (pre ++ l)
/-- Each value of the set V as often as c says. -/
def tallied (V c : List ℕ → ZMod p) (top : ℕ) : List (ZMod p) := (List.range (top + 1)).flatMap fun v => List.replicate (c [v]).val (V [v])
/-- Each set has its points. If the products of (point - entry) over all sets agree twice, the entries agree. -/
def setsF {α : Type} (all : List α) (L R : α → List (ZMod p)) (x : α → List ℕ → ZMod p) : Prop :=
  (∀ j < 2, (all.map fun s => ((L s).map (x s [j] - ·)).prod).prod = (all.map fun s => ((R s).map (x s [j] - ·)).prod).prod) → ∀ s ∈ all, (L s).Perm (R s)
def countF (L : List (ZMod p)) (V : List ℕ → ZMod p) (top : ℕ) : List ℕ → ZMod p := clip [top] fun l => if ∀ v < l.headD 0, V [v] ≠ V l then L.count (V l) else 0
/-- The counts, for each index of pre apart. -/
def countsF (σ : Leaves (ZMod p)) (pre : List ℕ) (parts : Parts) (V : List ℕ → ZMod p) (top : ℕ) : List ℕ → ZMod p :=
  fun l => countF (bag σ (l.take pre.length) parts) V top (l.drop pre.length)
/-- An entry as a row of w limbs (last index), or alone. -/
def limbRow (w : ℕ) (a : List ℕ → ZMod p) (l : List ℕ) : List (ZMod p) := if w = 0 then [a l] else (List.range w).map fun h => a (l ++ [h])
def rowBag (σ : Leaves (ZMod p)) (w : ℕ) (pre : List ℕ) (parts : Parts) : List (List (ZMod p)) := parts.flatMap fun q => (box q.2).map fun l => limbRow w (σ q.1) (pre ++ l)
def rowsTallied (w : ℕ) (V c : List ℕ → ZMod p) (top : ℕ) : List (List (ZMod p)) := (List.range (top + 1)).flatMap fun v => List.replicate (c [v]).val (limbRow w V [v])
/-- Point j less the row under the w coins that follow it. -/
def rowGap (w : ℕ) (x : ℕ → ZMod p) (j : ℕ) (r : List (ZMod p)) : ZMod p := x ((w + 1) * j) - if w = 0 then r.headD 0 else ∑ h ∈ range w, x ((w + 1) * j + 1 + h) * r.getD h 0
def rowsF {α : Type} (all : List α) (L R : α → List (List (ZMod p))) (gap : α → ℕ → List (ZMod p) → ZMod p) : Prop :=
  (∀ j < 2, (all.map fun s => ((L s).map (gap s j)).prod).prod = (all.map fun s => ((R s).map (gap s j)).prod).prod) → ∀ s ∈ all, (L s).Perm (R s)
def countRows (L : List (List (ZMod p))) (V : List ℕ → List (ZMod p)) (v : ℕ) : ZMod p := if ∀ u < v, V [u] ≠ V [v] then L.count (V [v]) else 0
end

/-! ## Errors -/

def errSets (p d : ℕ) : ℚ≥0 := slack * (d / p) ^ 2
def errLine (p e : ℕ) : ℚ≥0 := slack * (e + 1) / p
def errGroups (g e : ℕ) : ℚ≥0 := slack * (((g - 1 : ℕ) : ℚ≥0) / g) ^ (e + 1)
def errSpots (n e t : ℕ) : ℚ≥0 := slack * (((n - e - 1 : ℕ) : ℚ≥0) / n) ^ t
def errSubsets (blocks u u' : ℕ) : ℚ≥0 := (1 / 2 ^ (u' + 1) + (1 - 1 / 2 ^ (u' + 1)) / 2 ^ (u + 1)) ^ (blocks + 1)
def errDiagonals : ℚ≥0 := 1 / 2 ^ 115
def errMix (p cnt : ℕ) (C : Code) : ℚ≥0 := slack * (cnt * (C.line + 1) + C.list) / p ^ 2
def errOutside (p rows : ℕ) (C : Code) : ℚ≥0 := slack * rows * ((C.list * C.len : ℕ) / p) ^ 2
def errSample (rows : ℕ) (C : Code) : ℚ≥0 := rows * ((C.list * C.len : ℕ) / 2 ^ 127) ^ 2

end KL
