-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a page. -/
import Direct.Choices
import Protocol.Hiding.Words
noncomputable section
namespace Readable.Direct
instance : Plain Stride := {}
instance : Plain Mask := {}
instance : Plain Chunks := {}
instance : Plain Paged := {}
section
variable [Setting] {ω : World}
def wordsLeaf : LeafV := { shape := [Setting.parameters.share, Setting.parameters.cards], entry := wordsV }
@[den] theorem den_modelWords : den ω modelWords (V.classOnly (pure wordsLeaf)) := acts fun ω _ s _ _ _ m run => by
  have on := m.plain.2.2.1
  cases e : classed <;> ran [modelWords, classOnly, inClass, parameters, on, e] at run
  obtain ⟨rfl, rfl⟩ := run; rw [m.parameters]
  have := Setting.worded (by simpa [classed] using e)
  exact ⟨rfl, wordsLeaf, _, ⟨rfl, ⟨.inl (show wordsNumber < _ by decide), ω.first _ this, nofun⟩, fun x u => ((ω.base x u).1 _ this).trans (if_pos e).symm⟩, m, fun _ => .inl (by rw [V.classOnly, if_pos e]; rfl)⟩
def _root_.Readable.wordNo (j : ℕ) : F := wordsV [j % Setting.parameters.share, j / Setting.parameters.share]
def _root_.Readable.firstOf (name : String) : ℕ := ((Setting.parameters.words.lookup name).getD default).1
def _root_.Readable.wordOf (name : String) (j : ℕ) : F := wordNo (firstOf name + j)
def maskValue (x : Stride) (i : ℕ) : F := wordsV [x.first + x.step * i, x.card]
@[den] theorem den_maskEntry {n} : den ω (maskEntry n) (maskValue n) := fun _ _ _ _ h =>
  den_mask (.cons (den_ixAdd den_num (den_ixMul h)) (.cons den_num .nil))
end
twin firstWord word Paged.labelsAt Mask.entry Chunks.over Paged.live newMask switchedBy
end Readable.Direct
