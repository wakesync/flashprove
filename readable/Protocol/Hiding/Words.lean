-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A model's words, and the masks of axes with bounds (spec/HIDING.md, section 6). -/
import Protocol.Transcript
namespace Readable

/-- Committed numbers on (number on its card, card). Only the circuit reads them, as a block of its wires. -/
def modelWords : P Leaf := classOnly do let p ← parameters; pure ⟨wordsNumber, [p.share, p.cards]⟩
def firstWord (name : String) (n : ℕ) : P ℕ := do
  let p ← parameters
  let some (first, length) := p.words.lookup name | throw s!"no words named {name}"
  require (length = n ∧ first + n ≤ p.share * p.cards) s!"the words named {name}"; pure first
def word (name : String) (n : ℕ) : P Leaf := do
  let first ← firstWord name n; let w ← modelWords; let share := w.shape[0]!
  define name <| arr j < n; if first / share = (first + n - 1) / share then w [↑(first % share) + j, ↑(first / share)]
    else sum card < w.shape[1]!, i < share; same (first + j) (share * card + i) * w [i, card]
/-- eq(r, label) for each page, a product over the label's bits. -/
def Paged.labelsAt (x : Paged) (r : List Coin) : P Leaf := do
  let words ← word x.name (x.pages * x.bits * 2)
  let E ← define "labels" (arr page < x.pages, b < x.bits, e < 2; words [2 * (x.bits * page + b) + e])
  let factors ← r.zipIdx.mapM fun (k, (b : ℕ)) =>
    define "bit of a label" (arr page < x.pages; sum e < 2; E [page, b, e] * eqAt [k] e)
  define "eq of a label" (arr page < x.pages; product (factors.map (· [page])))

/-- A run of ones on the live entries of an axis with this bound. If one bit turns all of them on or off, that is its switch. -/
structure Mask where
  (name : String) (bound : ℕ) (words : Stride)
  switch : Option (String × Stride) := none
deriving DecidableEq, Hashable, Inhabited
def maskEntry (x : Stride) (i : Ix) : Ex := .factor (.leaf (2 ^ 40 + 7)) [x.first + x.step * i, x.card]
def Mask.entry (m : Mask) : Ix → Ex := maskEntry m.words
/-- The sum of e(address, number) over the live chunks. -/
def Chunks.over (x : Chunks) (first : ℕ) (e : Ix → Ix → Ex) : Ex := .overAll x.bounds fun is =>
  product (x.masks.map fun (m, i) => maskEntry m (is.getD i 0)) *
    e (first + digits (is.zip (x.bounds.map (2 ^ log2 ·)))) (digits (is.zip x.bounds))
def Paged.live (x : Paged) (e : Ix → Ex) : Ex := total (x.members.map fun (first, y) => y.over first fun address _ => e address)
def newMask (name : String) (bound : ℕ) : P Mask := do
  let first ← firstWord s!"mask/{name}" bound; let share := (← parameters).share
  require (first % share + bound ≤ share) "a mask lies on one card"
  let x := ⟨first / share, first % share, 1⟩; pure ⟨name, bound, x, if bound = 1 then (name, x) else none⟩
def switchedBy (switch : String × Stride) (bound : ℕ) (name := s!"{switch.1}/{bound}") : P Mask :=
  pure ⟨name, bound, { switch.2 with step := 0 }, switch⟩
/-- For the axis that counts runs of k entries. -/
def Mask.coarser (m : Mask) (k : ℕ) : Mask :=
  ⟨s!"{m.name}/{k}", ceilDiv m.bound k, { m.words with step := k * m.words.step }, none⟩
end Readable
