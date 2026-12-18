-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The words of a token and head: gain and walk. -/
import Direct.MenuMambaSpec
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Mamba
open KL KL.Spec Model Readable.Menu Readable.Menu.Hybrid Readable.Direct.Super
open KL.Super (upTo gaining logStep fading lighter Lower Doubling)
open KL.Super.Hybrid (head)
open Nemotron (tok cell Pieces)
variable [Setting] [Booked] [M : Outline] [Bd : Hybrid.Bounds] [Super.Hybrid.Shape] [S : Scene] [Classy S.B] [G : Geo] [C : Closed] {K : Masks} {Z : Zone} {H : Known}
  {w : String → Tensor.V} {i : ℕ} {back : Behind.V} {m : Menu.View} [Kit K] [Zn Z] [Kinded Z m] {s : Part.V} {x : Both} {D : Dict} {c : Spec.Cell} {tabs : List Tab}
/-- The planes of the state's fields. -/
structure StateAt (s : Part.V) : Prop where
  jump : Fielded (Part.part.V s "jump") (pieceFields Super.MambaRules.jumps) 32
  coming : Fielded (Part.part.V s "coming") (pieceFields (upTo 3)) 41
  field : ∀ q ∈ [("depth", 0, 32), ("jump_marker", 36, 2), ("forced", 38, 1), ("slack", 39, 2), ("coming_marker", 41, 2), ("gain", 43, 42), ("kept_total", 85, 39),
    ("lost_total", 124, 39), ("kept_age", 163, 10 + S.m), ("moved_age", 173 + S.m, 10 + S.m), ("lost_age", 183 + 2 * S.m, 10 + S.m),
    ("kept_length", 193 + 3 * S.m, 10 + S.m), ("lost_length", 203 + 4 * S.m, 10 + S.m), ("deeper", 213 + 5 * S.m, S.far.toNat)],
    Grid.field.V s.grid (s.start ++ q.1) = s.grid.run q.2.1 q.2.2
  width : 213 + 5 * S.m + S.far.toNat ≤ s.grid.table.width
theorem state_width : widthOf stateFields = 213 + 5 * S.m + S.far.toNat := by
  simp [widthOf, stateFields, inField, pieceFields, G.bits.1, G.far, show jumps = Super.MambaRules.jumps from rfl, below_eq, upTo, Super.MambaRules.jumps]; omega
theorem StateAt.of (F : Fielded s stateFields 0) : StateAt s := by
  have := F.left.left
  refine ⟨(this.pick (inField "jump" (pieceFields Super.MambaRules.jumps)) 32).part, (this.pick (inField "coming" (pieceFields (upTo 3))) 41).part, fun q m => ?_,
    by simpa [← state_width, widthOf] using F.width⟩
  have := F.field q.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  simp only [stateFields, inField, pieceFields, G.bits.1, ← G.far, show jumps = Super.MambaRules.jumps from rfl, below_eq, upTo, Super.MambaRules.jumps, toString,
    List.map, List.cons_append, List.nil_append, String.reduceAppend] at this
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [this (by simp)]; simp [offset] <;> congr 1 <;> omega)
theorem StateAt.deep (F : StateAt s) (h : SitsOn Z x D s.grid c) : Zoned Z x D (depth.V s) ((S.deep c 0).val x.W) ∧
    Zoned Z x D (Tensor.from.V (depth.V s) 4) ((S.deep c 4).val x.W) := by
  have w := F.width; have k : S.far.toNat ≤ 1 := Bool.toNat_le _
  rw [depth.V, F.field ("depth", 0, 32) (by simp), F.field ("deeper", 213 + 5 * S.m, S.far.toNat) (by simp)]; dsimp only; rw [from_deep (by omega)]
  constructor <;> (lit_at η e u j; cases z : S.far <;> simp [Scene.deep, z, spell])
theorem pick_congr {P : Pieces} {f u v} (h : ∀ j ≤ P.last, u j = v j) : P.pick c f u = P.pick c f v := by
  unfold Pieces.pick; rw [h 0 (Nat.zero_le _), List.map_congr_left fun j m => by rw [h (j + 1) (List.mem_range.1 m)]]
/-- Free variables of the rules, from those in the context. -/
macro "vars" : tactic => `(tactic| frees [Closed.w', Closed.x', Closed.z', Closed.bc', Closed.step', Closed.back', Closed.opening', Closed.numbered', Closed.past',
  Closed.ahead', Closed.earlier', Scene.previous, Scene.old, tv, Scene.exponent, Scene.choices, Scene.own, Scene.gains, Scene.steps, Scene.weighed, Scene.heads, Scene.gained, Scene.rate,
  Scene.argument, Super.entry, Super.stored, Super.MambaRules.stateAt, Pieces.pick, Pieces.value, Doubling.out, Doubling.byOctave, Doubling.inside, Doubling.octave,
  Doubling.argument, Super.Curve.out, Super.MambaRules.coming, Scene.channels, Scene.states, Scene.lengths, Scene.holder, Scene.roots, Scene.factors, Scene.multipliers])
theorem gain (T : AtHeads K Z s (S.own i)) (F : StateAt s) {lift} (tab : K.tab (S.gainTab i) ∈ tabs) (h : ∀ x, H x → T.Has x ∧ Fitting K Z x ∧ Weighted K Z w x ∧
      Zoned Z x onHeads lift ((S.exponent i 1 - .num (2 ^ 22 * 22) : Spec.Ex).val x.W)) :
    Does (gain.V m w s lift) fun y l => Spoken H l [cell i "mamba/steps/gain_words"] (Told K ((S.gainTab i).own ++ { zero := [S.gained i] }) {}) tabs fun x =>
        (∃ t, FormOn t y.1 ∧ t.Fair ∧ Grid.sized.V t = wordAxes m mixerHeads) ∧ Zoned Z x onHeads y.1 (((S.gains i).number 185 45 - .num (2 ^ 44) : Spec.Ex).val x.W) ∧ Zoned Z x onHeads y.2 (((S.gains i).plane 184).val x.W) := by
  unfold Hybrid.gain.V
  refine (headWords K Z (S.gains i) i "mamba/steps/gain_words" 256 0).bind fun t l₀ ⟨L, N, wd, A⟩ => ?_
  have gn := F.field ("gain", 43, 42) (by simp); have fw' := F.width; have sz := N.sized
  have mk := (N.fielded.pick [("above_marker", 1)] 184).field "above_marker" (by simp)
  let U (y : Power.V) (x : Both) := Powers Z x onHeads t.grid (S.gains i) 0 gaining y
  refine Does.bind (Tending.doubling (p := Part.part.V t "power") (S := A) (H := H) (z := S.deep (S.own i) 4 + (S.exponent i 1 - .num (2 ^ 22 * 22)))
    N.fielded.left.left.part (by decide +kernel) ⟨?_, fun x _ k => ?_⟩) fun y l₁ T₁ => ?_
  · unfold Scene.deep; split <;> vars
  · have a := (F.deep (h x k).1.2).2; have b := (h x k).2.2.2
    lit_at η e u j; simp
  refine Does.bind (Tending.rule (S := T) (H := U y) rfl (S.gained i) ⟨by unfold Scene.gained Doubling.out Doubling.byOctave Pieces.pick; loose, by vars⟩
    fun x u k => ?_) fun _ l₂ T₂ => ?_
  · have a := k.value; have b := u.2; have := T.fair; rw [gn]; dsimp only
    exact ⟨by lit_at η e u j; simp [Scene.gained], .sub_right (FormOn.run.wears (Zoned.run b (by omega)).fair) a.fair⟩
  refine Does.mono (Tending.pieces' (p := Part.part.V t "above") (S := A) (H := fun x => H x ∧ U y x) (P := Super.MambaRules.above)
    (N.fielded.pick (inField "above" (pieceFields Super.MambaRules.above)) 178).part (by decide +kernel) fun a => Tending.step
      (Tending.rule rfl (Super.MambaRules.above.value (S.gains i) 178 - (gaining.octave (S.gains i) 0 - S.w "floor" [head])) ⟨?_, by vars⟩ fun x u k => ?_)
      (Tending.bind (Tending.divide' (p := Part.part.V t "skip") (N.fielded.pick (inField "skip" (divideFields 45 13)) 185).part (by decide) N.on.hashed
        (z := S.w "skip" [head] * gaining.byOctave (S.gains i) 0 (fun n => 2 ^ (41 - (n - 1))) + .num (2 ^ 44) * gaining.inside (S.gains i) 0) (z' := gaining.inside (S.gains i) 0)
        ⟨by vars, fun x u k => ?_⟩ ⟨by vars, fun x u k => ?_⟩) fun q => Tending.pure (U := fun y x => y = (t.grid.run 185 45 - 2 ^ 44, t.grid.run 184 1))
          fun x _ k => by rw [k.2, mk]; rfl)) fun q l₃ T₃ => ?_
  · unfold Pieces.value Pieces.pick; loose
  · have := k.2.1; have := k.2.2; have := k.1.2.octave.1; have b := (h x k.1.1).2.2.1.heads "floor" (by simp)
    exact ⟨by lit_at η e u j; simp, .sub_left (k.2.2.wears k.2.1.fair) (this.sub b).fair⟩
  · have := k.1.2.within.1; have := (h x k.1.1).2.2.1.heads "skip" (by simp)
    have := (k.1.2.byOctave fun (octave, _) => 2 ^ (41 - octave.toNat)).1
    rw [Doubling.byOctave, pick_congr (v := fun n => 2 ^ (41 - (n - 1))) (by decide +kernel)] at this
    lit_at η e u j; simp [Doubling.byOctave]
  · rw [sums_inside]; exact k.1.2.within.1
  refine (opened L A wd (fun x k => (h x k).2.1.fit) ((Spoken.of T₁).append (fun x k => ⟨k.2.2, k.1⟩)
    ((Spoken.of T₂).append (fun x k => ⟨(h x k.1.1).1, k.2⟩) (((Spoken.of T₃).mono (fun x k => ⟨k.1.1.2.2, k.1.1.1, k.1.2⟩) .rfl fun _ => .rfl).then' fun x k e => ?_)))
    fun u => .two T₁ T₃ u tab ⟨rfl, rfl⟩ ?_ fun x a _ _ => ⟨a, fun k => ⟨a, k⟩⟩).mono (fun _ => id) .rfl fun x => ?_
  · have := k.1.1.2.2.2; have := wd.1; rw [e]; exact ⟨⟨_, by form_on, A.fair, sz⟩, by lit_at η e u j; simp, by lit_at η e u j; simp⟩
  · alike [Scene.gainTab]
  · simp only [told_append]; refine told_same ?_ ?_ <;> alike [Scene.gainTab]
end Readable.Direct.Mamba
