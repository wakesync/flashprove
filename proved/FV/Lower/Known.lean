-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the lowering knows of the verifier's leaves and coins. A shape lists the tops of its indices, as KL's do. -/
import FV.Lower.Job
import KL.Hash
import KL.GhostRun
namespace FV.Low
open KL (clip flat Leaves Coins)
open HashCore.F128 (p128)
open FlashProve.Compiler (Bytes)

/-- Leaf.Is has the meanings. -/
inductive Leaf
  | table (shape : List ℕ) (r : Reg)
  /-- The entries from first on, in a table of this size. -/
  | part (shape : List ℕ) (r : Reg) (size first : ℕ)
  | raw (width : ℕ) (shape : List ℕ) (bytes : Reg)
  | binary (shape : List ℕ) (r : Reg)
  /-- Residues modulo the number in the register q. -/
  | residues (q : Reg) (shape : List ℕ) (r : Reg)
  /-- Elements of G, each as two words. -/
  | third (shape : List ℕ) (r : Reg)
  | unlaid (R : Base) (shape : List ℕ) (jobs : List Job)
  | bits (shape : List ℕ) (bytes : Reg)
  | wordBits (shape : List ℕ) (bytes : Reg)
  /-- Only the entries' parities are known, as jobs in E. -/
  | parities (shape : List ℕ) (jobs : List Job)
  | lanes (top : ℕ) (bytes : Reg)
  | places (count n : ℕ) (r : Reg)
  /-- The same, for a long list that isn't read at the code's points. -/
  | wires (count n : ℕ) (r : Reg)
  | hot (rows size : ℕ) (bytes : Reg)
  | lot (d : KL.Lot) (bytes : Reg)
  /-- A table of zeros and ones. -/
  | marks (shape : List ℕ) (r : Reg)
  /-- Public tables: all the entries, or the place of the 1 in each row. -/
  | ints (shape : List ℕ) (entries : Array ℤ)
  | picks (last top : ℕ) (places : Array ℕ)
  | dom
  | matrix (m : Implicit)
  /-- It is known only in this shape, so it may be read only there. -/
  | boxed (shape : List ℕ) (leaf : Leaf)
deriving Inhabited

def Leaf.Is (ν : Values) : Leaf → (List ℕ → Z) → Prop
  | .table shape r, x => x = clip shape fun l => (ν r).f (flat shape l)
  | .part shape r _ first, x => x = clip shape fun l => (ν r).f (first + flat shape l)
  | .raw width shape b, x => x = KL.readAt (p := p128) width shape (ν b).bytes
  | .binary shape r, x => x = KL.Bin.store (p := p128) (shape ++ [KL.extTop]) fun l => (ν r).e (flat shape l)
  | .unlaid .F shape jobs, x => let y (l : List ℕ) : Z := total .F ν jobs (l.map Nat.cast); clip shape y = y ∧ x = y
  | .unlaid .E shape jobs, x => let y (l : List ℕ) : KL.E := total .E ν jobs (l.map Nat.cast); clip shape y = y ∧ x = KL.Bin.store (p := p128) (shape ++ [KL.extTop]) y
  | .residues q shape r, x => x = clip shape fun l => (ZMod.val ((ν r).tab (.late (ν q).half) (flat shape l)) : Z)
  | .unlaid (.late q) shape jobs, x => let y (l : List ℕ) : ZMod (2 * (ν q).half + 1) := total (.late q) ν jobs (l.map Nat.cast)
    clip shape y = y ∧ x = clip shape fun l => ((y l).val : Z)
  | .third shape r, x => x = KL.storeG (p := p128) (shape ++ [1]) fun l => (ν r).tab .G (flat shape l)
  | .unlaid .G shape jobs, x => let y (l : List ℕ) : KL.Gf := total .G ν jobs (l.map Nat.cast); clip shape y = y ∧ x = KL.storeG (p := p128) (shape ++ [1]) y
  | .unlaid .L .., _ => False
  | .bits shape b, x => x = clip shape fun l => ((ν b).bit (flat shape l) : Z)
  | .wordBits shape b, x => x = clip (63 :: shape) fun l => ((ν b).bit (l.headD 0 + 64 * flat shape l.tail) : Z)
  | .parities shape jobs, x => ∀ l, KL.In l shape → ((x l).valMinAbs : KL.E) = total .E ν jobs (l.map Nat.cast)
  | .lanes top b, x => x = clip [127, top] fun l => ((ν b).bit (KL.lane (l.headD 0) (l.getD 1 0)) : Z)
  | .places count n r, x | .wires count n r, x => 0 < count ∧ (∀ s < count, (ν r).nat s < n) ∧ x = clip [count - 1, n - 1] fun l => if l.getD 1 0 = (ν r).nat (l.headD 0) then 1 else 0
  | .hot rows size b, x => x = clip [rows - 1, size - 1] fun l => if l.getD 1 0 = (ν b).byte (l.headD 0) % size then 1 else 0
  | .lot d b, x => x = clip [d.rows - 1, d.places - 1] fun l => if l.getD 1 0 = d.place (ν b).byte (l.headD 0) then 1 else 0
  | .ints shape a, x => x = clip shape fun l => ((a.getD (flat shape l) 0 : ℤ) : Z)
  | .picks last top a, x => x = clip [last, top] fun l => if l.getD 1 0 = a.getD (l.headD 0) 0 then 1 else 0
  | .marks shape r, x => (x = clip shape fun l => (ν r).f (flat shape l)) ∧ ∀ l, x l = 0 ∨ x l = 1
  | .dom, x => x = clip [2 ^ 35 - 1] fun l => KL.Word.point (l.headD 0)
  | .matrix m, x => 0 < m.rows ∧ 0 < m.columns ∧ x = clip [m.rows - 1, m.columns - 1] fun l => m.entry ν (l.headD 0) (l.getD 1 0)
  | .boxed shape leaf, x => leaf.Is ν (clip shape x)

/-- The numbers of a draw, by label and place. -/
def rawAt (seed : Bytes) (counts : List ℕ) : KL.Raw := fun l i =>
  if i < counts.getD l 0 then (KL.Hash.drawn true seed.toByteArray counts.sum).num ((counts.take l).sum + i) else 0

/-- A draw's first coins and late coins, from first on in a table of this size. -/
structure Heard where
  (table : Reg) (size first coins lates : ℕ)
deriving Inhabited
def Heard.Is (ν : Values) (seed : Bytes) (h : Heard) : Prop := (∀ j < h.coins, (ν h.table).f (h.first + j) = KL.coinOf p128 (Op.Coin.num seed j)) ∧
  ∀ j < h.lates, (ν h.table).f (h.first + h.coins + j) = KL.lateCoin (Op.Coin.num seed j)

structure Known where
  leaves : Std.TreeMap ℕ Leaf := {}
  /-- By round: the register whose bytes are the seed, and the labels' counts. -/
  draws : Std.TreeMap ℕ (Reg × List ℕ × Heard) := {}
deriving Inhabited
structure Known.Holds (k : Known) (ν : Values) (σ : Leaves Z) (ρ : Coins Z) : Prop where
  leaves : ∀ {i : ℕ} {leaf : Leaf}, k.leaves[i]? = some leaf → leaf.Is ν (σ i)
  draws : ∀ {now : ℕ} {q : Reg × List ℕ × Heard}, k.draws[now]? = some q → q.2.2.Is ν (ν q.1).bytes ∧ ∀ l, ρ (now, l) = KL.coinsOf p128 (rawAt (ν q.1).bytes q.2.1) l
def Known.set (k : Known) (i : ℕ) (leaf : Leaf) : Known := { k with leaves := k.leaves.insert i leaf }

variable {k : Known} {ν : Values} {σ : Leaves Z} {ρ : Coins Z}
theorem Known.Holds.empty : ({} : Known).Holds ν σ ρ := ⟨by simp, by simp⟩
theorem Known.Holds.set (h : k.Holds ν σ ρ) (i) {leaf : Leaf} {x} (g : leaf.Is ν x) : (k.set i leaf).Holds ν (Function.update σ i x) ρ := by
  refine ⟨fun {j _} e => ?_, h.draws⟩
  simp only [Known.set, Std.TreeMap.getElem?_insert, compare_eq_iff_eq] at e
  split_ifs at e with same
  · cases e; simpa [same] using g
  · rw [Function.update_of_ne (Ne.symm same)]; exact h.leaves e
theorem Known.Holds.add (h : k.Holds ν σ ρ) {i} {leaf : Leaf} (g : leaf.Is ν (σ i)) : (k.set i leaf).Holds ν σ ρ := by simpa using h.set i g

/-! The leaves and coins as a sum in each ring reads them (Ops.define, and Ghost.sum, residue, sumG and exp). -/
noncomputable def leavesIn (σ : Leaves Z) : (R : Base) → Leaves R.K
  | .F => σ | .E => KL.Bin.view σ | .late h => KL.residues σ (2 * h + 1)
  | .G => KL.viewG σ | .L => KL.viewL σ
noncomputable def coinsIn (σ : Leaves Z) (ρ : Coins Z) : (R : Base) → Coins R.K
  | .F => ρ | .E => KL.coinsAt (KL.Bin.view σ)
  | .late h => KL.coinsAt (KL.residues σ (2 * h + 1))
  | .G => KL.coinsAt (KL.viewG σ) | .L => KL.coinsAt (KL.viewL σ)
end FV.Low
