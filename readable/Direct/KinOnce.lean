-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the safeguard's programs read of the inputs, for all functions. -/
import Direct.KinRooms
import Consts.Quote
namespace Readable
open KL Model
theorem Inputs.Same.of_eq {x y : Inputs} {g} (e : x.once g = y.once g) : x.Same y g := fun _ a _ b => Option.some.inj (a.symm.trans (e ▸ b))
@[reducible] def Outline.once (O : Outline) : Outline := { O with slots := 0, spans := 0, unshown := [], spanAxes := [], terms.rows := 0, terms.shut := 0 }
/-- The numbers that fix the safeguard's programs. -/
def guardReads [O : Outline] := (O.terms.toManner, [O.terms.vocabulary, O.cards, O.layers, guardWidth, guardLayout.rows,
  (O.layers + 1) % (volume guardLines / O.cards) * volume O.channels], guardLayout.parts)
theorem guard_congr {O O' : Outline} (e : @guardReads O.once = @guardReads O'.once) : (@guardFrame O, @guardProof O) = (@guardFrame O', @guardProof O') := by
  let f (x : Ends.Manner × List ℕ × List (ℕ × ℕ)) := let n := x.2.1; let _ : Outline := ⟨⟨x.1, n[0]!, 0, 0⟩, n[1]!, 0, 0, n[2]!, [], [], [], []⟩
    let width := n[3]!; let frame : Frame := ⟨n[1]!, 2 ^ 28, 2 ^ 20, 2 ^ 23, [n[4]!], 1⟩
    let (steps, length) := x.2.2[0]!; let (words, columns) := x.2.2[1]!; let length := max length columns
    let part (name : String) (rows bits : ℕ) : Shape := ⟨name, [card, axis (name ++ "_row") rows], [axis "guard_place" (length / width), axis "guard_word" width], bits⟩
    (frame, commitProof frame width [([part "step" steps 8, part "word" words 16], ⟨0, 0, n[4]!, [(steps, length), (words, length)], [⟨0, 0, steps, length⟩, ⟨1, 0, words, length⟩], none⟩)] fun w =>
      let lines := volume guardLines / n[1]!; let start := n[5]!
      Format.safeguards (w "step") (w "word") ((n[2]! + 1) / lines) (start / columns) (start % columns + 2 * 5))
  have k (O : Outline) : (@guardFrame O, @guardProof O) = f (@guardReads O.once) := by kern
  rw [k, k, e]
@[reducible] def Inputs.outline (x : Inputs) : Outline := let floats frame := @Bfloat.instOutline { x with frame, cards := 8, spans := 0, atOnce := 0 }
  let ints settings := @Model.instOutline { x with settings, cards := 8, spans := 0 }
  match x.lineup with
  | .ten S => ints S | .every S .. => ints S.1 | .exact Z .. | .far Z .. | .hybrid Z .. => floats Z
  | .menu ⟨.made host _⟩ _ | .menu ⟨.far host _⟩ _ => { x with cards := 8, spans := 0, layers := host.layers, channels := Menu.allChannels, embeddingLines := cutLines (2 ^ 18) 8 11 }
  | _ => { x with cards := 8, spans := 0, layers := 0, channels := [], embeddingLines := [] }
theorem Inputs.guard_is {x : Inputs} {q} (e : q ∈ (x.once true).toOption) : let _ := x.outline; q = (guardFrame, guardProof x.guardFile, x.choices "guard", x.choices "guard-link") := by
  have k {O : Outline} (h : O.once = x.outline.once) : (guardFrame, guardProof x.guardFile, x.choices "guard", x.choices "guard-link") =
      (@guardFrame x.outline, @guardProof x.outline x.guardFile, x.choices "guard", x.choices "guard-link") := by
    have := Prod.mk.inj (guard_congr (congrArg (@guardReads ·) h)); rw [this.1, this.2]
  rw [once] at e; cases t : x.texts <;> rw [t] at e <;> cases e
  unfold texts at t; unfold outline at k ⊢; dsimp only at t; split at t <;> rename_i l <;> simp only [l, Bool.false_eq_true, if_true, if_false] at k t ⊢
  all_goals first | (cases t; exact k rfl) | cases t | (obtain ⟨_, -, t⟩ := except_ok t; cases t; exact k (by rw [l]; rfl))
/-- **The safeguard's side**, from numbers. -/
theorem Inputs.same_guard {x y : Inputs} : let f (x : Inputs) := (x.guardFile, x.choices "guard", x.choices "guard-link")
    @guardReads x.outline.once = @guardReads y.outline.once → f x = f y → x.Same y true := fun e c _ a _ b => by
  have := Prod.mk.inj (guard_congr e); simp only [Prod.mk.injEq] at c; rw [guard_is a, guard_is b, this.1, this.2, c.1, c.2.1, c.2.2]
theorem Inputs.sized_guard {x : Inputs} : x.Sized true (@guardFrame x.outline).sizes := fun _ a => by rw [guard_is a]
end Readable
