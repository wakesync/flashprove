-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LateCode.lean: straight programs modulo a late prime. -/
import KL.Bin
namespace KL
local instance : DecidableEq ByteArray := ByteArray.decEq
/-- The cells are a half, the entries of the leaves ins (as late claims read them), and one for each node; the code ends in the cells of the outputs. -/
structure Routine where
  (q : ℕ) (ins : List (ℕ × List ℕ)) (nodes : ℕ) (shape : List ℕ) (code : ByteArray)
deriving DecidableEq
namespace Routine
@[inline] def word (a : @& ByteArray) (i : ℕ) : UInt32 := let j := 4 * i
  if h : j + 3 < a.size then a[j].toUInt32 ||| a[j + 1].toUInt32 <<< 8 ||| a[j + 2].toUInt32 <<< 16 ||| a[j + 3].toUInt32 <<< 24 else 0
@[inline] def eight (a : @& ByteArray) (i : ℕ) : UInt64 := let u := (i.toUInt64 <<< 3).toUSize
  if h : u < a.usize ∧ 8 ≤ a.usize - u then Word.rd a u (by have := Word.usize_le a; have := USize.le_iff_toNat_le.1 h.2; rw [USize.toNat_sub_of_le _ _ (USize.le_of_lt h.1), show (8 : USize).toNat = 8 by simp] at this; omega) else 0
/-- The kind of node i and its two numbers. -/
@[inline] def kind (a : @& ByteArray) (i : ℕ) : UInt64 := eight a i >>> 30 &&& 3
@[inline] def left (a : @& ByteArray) (i : ℕ) : ℕ := (eight a i &&& 1073741823).toNat
@[inline] def right (a : @& ByteArray) (i : ℕ) : ℕ := (eight a i >>> 32).toNat
section
variable {F : Type} [Add F] [Mul F] [Sub F] [Zero F] (lit : ℕ → F) (a : ByteArray)
@[inline] def node (i : ℕ) (cell : ℕ → F) : F := let k := kind a i; let x := left a i; let y := right a i
  if k = 0 then cell x * cell y else if k = 1 then cell x + cell y else if k = 2 then cell x - cell y else lit (4294967296 * x + y)
@[specialize] def run : (n i : ℕ) → Array F → Array F
  | 0, _, c => c
  | n + 1, i, c => run n (i + 1) (c.push (node lit a i (c.getD · 0)))
theorem run_old : ∀ n i (c : Array F) j, j < c.size → (run lit a n i c).getD j 0 = c.getD j 0
  | 0, _, _, _, _ => rfl
  | n + 1, i, c, j, h => (run_old n _ _ j (by simp; omega)).trans (by simp [Array.getElem?_push_lt h, h])
theorem run_size : ∀ n i (c : Array F), (run lit a n i c).size = c.size + n
  | 0, _, _ => rfl
  | n + 1, _, _ => (run_size n ..).trans (by simp; omega)
theorem run_node : ∀ n i (c : Array F) t, t < n → (kind a (i + t) < 3 → left a (i + t) < c.size + t ∧ right a (i + t) < c.size + t) →
    (run lit a n i c).getD (c.size + t) 0 = node lit a (i + t) ((run lit a n i c).getD · 0)
  | n + 1, i, c, 0, _, h => by
    rw [show (run lit a (n + 1) i c).getD (c.size + 0) 0 = node lit a i (c.getD · 0) from (run_old lit a n _ _ _ (by simp)).trans (by simp)]
    simp only [node, Nat.add_zero] at h ⊢
    split_ifs with x y z <;> first | rfl | (have := h (by simp [*]); rw [run_old lit a _ _ _ _ this.1, run_old lit a _ _ _ _ this.2])
  | n + 1, i, c, t + 1, lt, h => by
    have := run_node n (i + 1) (c.push (node lit a i (c.getD · 0))) t (by omega)
    simp only [Array.size_push, Nat.add_right_comm _ 1] at this; exact this h
end
theorem run_map {F F' : Type} [CommRing F] [CommRing F'] (f : F →+* F') (a) : ∀ n i (c : Array F), (run Nat.cast a n i c).map f = run Nat.cast a n i (c.map f)
  | 0, _, _ => rfl
  | n + 1, i, c => by
    have (j : ℕ) : (c.map f).getD j 0 = f (c.getD j 0) := by by_cases h : j < c.size <;> simp [h]
    simp only [run, run_map f a n, Array.map_push, node, this, apply_ite f, map_mul, map_add, map_sub, map_natCast]
variable (R : Routine)
def ids : List ℕ := R.q :: R.ins.map (·.1 % 2 ^ 50 / 8)
/-- A large number names a leaf with its last two indices. -/
def reads {F : Type} (τ : Leaves F) : Leaves F := fun i l => if i < 2 ^ 50 then τ i l else τ (i % 2 ^ 50) (l ++ [i / 2 ^ 50 % 1024, i / 2 ^ 60])
def start {F : Type} (τ : Leaves F) (ins : List (ℕ × List ℕ)) : List F := τ 6 [] :: ins.flatMap fun q => (box q.2).map (τ q.1)
def cells {F : Type} [CommRing F] (τ : Leaves F) (j : ℕ) : F := (run Nat.cast R.code R.nodes 0 (start τ R.ins).toArray).getD j 0
@[inline] def out (j : ℕ) : ℕ := (word R.code (2 * R.nodes + j)).toNat
variable {p : ℕ} [Big p] {σ σ' : Leaves (ZMod p)}
noncomputable def val (σ : Leaves (ZMod p)) : List ℕ → ZMod p := clip R.shape fun l => (R.cells (reads (residues σ (oddPart (σ R.q [0])))) (R.out (flat R.shape l))).val
theorem congr (h : ∀ i ∈ R.ids, σ i = σ' i) : R.val σ = R.val σ' := by
  unfold val cells start; rw [h _ (.head _)]
  rw [List.flatMap_congr fun q m => ?_]; · rfl
  have := h _ (.tail _ (List.mem_map_of_mem m))
  unfold reads residues ints; split; exacts [by rw [Nat.mod_eq_of_lt ‹_›] at this; rw [this], by rw [this]]
end Routine
end KL
