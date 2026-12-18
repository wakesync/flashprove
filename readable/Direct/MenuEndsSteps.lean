-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The steps of the ends that read tensors with bounds: lines, the probe's share and the logits. -/
import Direct.TensorBounds
import Direct.MenuLive
import Direct.MenuEnded
import Direct.HeadOutputs
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
attribute [local irreducible] Tensor.add.V Tensor.mul.V Tensor.summed.V Tensor.fix.V Tensor.sized.V Tensor.scaled.V Tensor.V.val
open KL KL.Spec Model Function
open Finset hiding card
variable [Setting] [Booked] [M : Outline] [Lined] {E : Ends.Model} [X : EndsFit E] {C U V : Axes} {K : ℕ × ℕ × ℕ} {x : Both} {D : Dict}
theorem Proves.linesOn (k0 k1 k2 k3 : String) (h : LinedUp E K V U) (n m : Nm) {name hot v} {w : Atom.V} (b : Bordered w (U ++ C))
    (c : Fitted C ∧ Broad' C) (valid : Dict.Valid (digitDict K U ++ ([(v, Readable.bare C)] ++ rowDict E))) :
    Proves (fun x => Hot k0 k1 k2 k3 E K U hot x ∧ NamedOn x m [U, Readable.bare C] (U ++ C) w) (lines.V name hot w)
      (Bordered · (tokens ++ C)) [n] (·.Zero (E.stored n [.on [v]] - E.picking K k0 k1 k2 k3 fun u => .leaf m [u, .on [v]]))
      fun y => (NamedOn · n (rowGroups E ++ [Readable.bare C]) (tokens ++ C) y) := by
  obtain ⟨-, k, -⟩ := h.cut; have l := k.length; have ax := k.axes
  have far := valid.nodup; rw [Dict.axes, List.flatMap_append, ← Dict.axes, ax, List.nodup_append] at far
  have u : Unmasked U := fun a i => (valid.bare a (List.mem_flatMap.2 (by
    obtain ⟨q, y, z⟩ := List.mem_flatMap.1 (ax.symm ▸ i : a ∈ (digitDict K U).axes); exact ⟨q, List.mem_append_left _ y, z⟩))).2
  have t : Unmasked tokens := X.named.bare.unmasked
  unfold lines.V store.V
  have e : w.axes = U ++ Readable.bare C := by rw [b.1.1, bare_append, u.bare]
  rw [b.2.1, List.drop_left' l, show w.axes.take 5 = U from e ▸ List.take_left' l,
    show w.axes.take 1 = U.take 1 from e ▸ List.take_append_of_le_length (by omega)]
  refine Does.mono (.storedOn n (rowGroups E ++ [Readable.bare C]) (fitted_append.2 ⟨t.fitted, c.1⟩)) ?_
  rintro y _ ⟨rfl, st⟩
  have p := st.1.1.2; rw [bare_append, t.bare] at p
  refine ⟨st.1, rfl, .mono (.entire (valid.sub (List.sublist_append_right ..)) (spells_row (.one (.head _) .nil)) st
    (by rw [bare_append, t.bare]; exact covers_row p.1 .rfl (by simpa using Covers.all (gs := [Readable.bare C]) (by simpa using (List.nodup_append.1 p.1).2.1)))
    t c.2 (E.picking K k0 k1 k2 k3 fun u => .leaf m [u, .on [v]]) (fun x q => ?_) (.nil fun _ => And.right)) (fun _ => id) .rfl (fun _ _ => and_iff_left trivial) fun _ => id⟩
  refine (Confined.sums (digitDict K U) (.right (Is.mono q.1 (by intro; simp; tauto)).lives (q.2.entire (.run (digitDict K U)
    (List.subset_append_left ..) rfl ax.symm (.one (v := v) (by simp) .nil)) u c.2)) valid (ax.symm ▸ .rfl) fun a i j =>
      far.2.2 a j a (List.mem_append_left _ i) rfl).congr fun _ => (val_sums (x := _ * _)).symm
/-- The probe's share, from a tensor that has the values f on the live channels. -/
theorem Is.share [Guarded] [Mannered] {w live : Atom.V} {y f i} (e : channels = Readable.bare C) (le : i ≤ layers)
    (h : Named x ⟨.guard, 0, "safeguard/words"⟩ [guardLines, probe :: channels] w) (s : ShowsOn live (C.take 1) fun _ => 1)
    (k : Confined x ((E.channel, channels) :: D) C y f) (m : (E.which, [probe]) ∈ D) (V : Dict.Valid ((E.channel, channels) :: D)) :
    Is x D (Tensor.summed.V (y * (Tensor.fix.V w guardLines i * live)) C) fun u => ∑ j ∈ range (E.channel.top + 1),
      f (update u E.channel j) * (Ends.Model.words (.num i) (.on [E.which, E.channel])).val x.W (update u E.channel j) :=
  (Confined.is [(E.channel, channels)] (k.left ((((h.words (E := E) (le.trans (Nat.le_succ _))).mono (by simp [m])).lives).mul
    (.marks s (List.take_subset ..)))) V (by simp [Dict.axes, e])).congr fun _ _ _ => by simp [summed]
/-- A word scales the logits, and committed bits name the tokens that the model lacks. -/
class Gained (E : Ends.Model) : Prop where
  (gained : E.gained = true) (framed : E.framed = true) (used : ¬E.used < E.vocabulary) (all : E.vocabulary = E.lines)
  (width : E.width = 32) (low : E.low = 11) (ticks : E.ticks = 0)
abbrev inputNames := ["head_byte", "d0", "d1", "d2", "d3", "d4", "d"]
/-- The steps of heading behind the head's input. -/
def headingOn (Q : Seating.V) (Y : Marked.V) (head : Atom.V) (inputs : Axes) (input : Atom.V) (sums : Grid.V) : RV Heading := do
  let V := headAxes; let (next, hot) ← oneHot.V "next" V
  let gain : Atom.V ← StateT.lift (told.V "model/gain" []); let unused ← weight.V "head/unused"; let lacking := 2 ^ 31 * (unused : Tensor.V)
  let logits (w : Tensor.V) := (gain : Tensor.V) * Tensor.summed.V (input * w) inputs
  let line ← lines.V "own_line" hot head
  let chosen := logits line - Tensor.summed.V (hot * lacking) V; let logit := logits head - lacking
  let (allClear, excess) ← report.V Q Y V 11 next chosen logit sums
  pure ⟨next, chosen, logit, allClear, ← spellBits.V Q excess wide⟩
variable [Mannered] [Z : Topped E] [Γ : Gained E] [Guarded] {Q : Seating.V} {L : Starts}
theorem Proves.headingOn [Names (Readable.bare C) inputNames] [Stands E.input (Readable.bare C) 45] (S : Seated E Q L)
    (p : M.terms.prompted = none) {Y : Marked.V} (fit : 0 < E.patterns ∧ Y.found.length = 2 ∧ Y.fromLater = none) {head input : Atom.V} {sums}
    (b : Bordered head (headAxes ++ C)) (c : Fitted C ∧ Broad' C) (t : Fields sums sumsFields true)
    (u : Booked.on "head/unused" ⟨.weight, 0, "head/unused"⟩ [headAxes] headAxes) :
    Proves (fun x => (Rowed E L x.W ∧ (x.W ⟨.weight, 0, "model/gain"⟩ [0] : F) = wordOf "model/gain" 0 ∧ Y.Is E x) ∧
        NamedOn x ⟨.weight, 0, "head/lines"⟩ [headAxes, Readable.bare C] (headAxes ++ C) head ∧
        NamedOn x E.body.outName (rowGroups E ++ [Readable.bare C]) (tokens ++ C) input ∧
        Spread x (Ends.Model.cell "safeguard/sums" layers) (rowGroups E ++ [[probe]]) sums)
      (headingOn Q Y head C input sums) (fun _ => True) (headingKeys.tail.map (Ends.Model.cell ·))
      (fun x => (E.hotRules E.cut "next0" "next1" "next2" "next3").Hold x.W ∧
        x.Zero (E.stored (Ends.Model.cell "own_line") [.on [E.input]] - E.atNext E.headLine) ∧ (reportRules E).Hold x.W ∧
          (Behind.verdict E E.flag E.excess).Hold x.W)
      fun z x => (Heads E Y z.next z.chosen z.logit x ∧ Is x (rowDict E) z.allClear ((E.closing * (1 - E.beaten)).val x.W)) ∧
        ∃ number, z.bits = Q.telling * Tensor.fix.V number (position.diff Q.apart) 0 ∧ Is x (rowDict E) number (shownAt E x.W) := by
  have up : LinedUp E E.cut headAxes headAxes := .head Z.toCut
  have := Z.toCut.listed X.cuts.2; have bare : Unmasked headAxes := Names.bare.unmasked; have tok : Unmasked tokens := X.named.bare.unmasked
  have spell := fun a => Proves.spellBits (excess := a) S (by simp [Classed, p]); simp only [plain_eq (E := E) p] at spell
  unfold Direct.headingOn; rw [← Γ.low]
  refine Proves.mono (.bind (.oneHot' "next0" "next1" "next2" "next3" up) (fun _ h => h.1.1.data) fun ⟨next, hot⟩ _ =>
    .made (showsOn_told (Bare.sized nofun)) fun gain ⟨_, g⟩ => Does.one .weight' fun unused ⟨name, fair, _, _, o⟩ => Does.mono
      (Proves.bind (.linesOn "next0" "next1" "next2" "next3" up (Ends.Model.cell "own_line") ⟨.weight, 0, "head/lines"⟩ (v := E.input) b c (Dict.valid _))
        (H := fun x => _ ∧ NamedOn x ⟨.weight, 0, "head/unused"⟩ [headAxes] headAxes unused) (fun x h => ⟨up.hot h.1.2.2, h.1.1.2.1⟩) fun line _ =>
      .know (Heads E Y next _ _) (fun x h => ?_) <|
      .bind (B := fun _ => True) ((Does.report S p fit t).mono fun _ _ h => ⟨trivial, h⟩) (fun x h => ⟨⟨h.1.1.1.1.1.1, h.2⟩, h.1.1.1.1.2.2.2⟩)
        fun ⟨allClear, excess⟩ _ => .bind (spell excess) (fun x h => h.2.2.congr fun _ e m => ?_) fun bits _ =>
          .pure trivial fun x h => ⟨⟨h.1.1.2, h.1.2.1⟩, h.2⟩)
      fun _ _ q => ⟨q.1, q.2.1, q.2.2.weightOn fair (name ▸ u) (fun a m => .inr (bare a m)) (o _ _ _ u)⟩) .rfl fun _ _ => by simp only [and_true]
  · obtain ⟨⟨⟨⟨⟨-, word, marked⟩, head, input, -⟩, next, hot⟩, unused⟩, line⟩ := h
    have gain {D} : Is x D gain fun _ => x.W ⟨.weight, 0, "model/gain"⟩ [0] := .shows (g.shows nofun) fun _ _ _ => word.symm
    have lost {D ix} (s : Spells D [ix] [headAxes]) : Is x D (2 ^ 31 * (_ : Tensor.V)) ((E.lost ix).val x.W) :=
      (Is.ofNat.pow.mul ((unused.named bare).is s)).congr fun _ _ _ => by simp [Ends.Model.lost, Γ.used, Γ.framed, Γ.width]
    have raw {D w z} (s : rowDict E ⊆ D) (V : Dict.Valid ((E.input, Readable.bare C) :: D)) (k : Lives x ((E.input, Readable.bare C) :: D) C w (Ex.val x.W z)) :
        Is x D (_ * Tensor.summed.V (_ * w) C) ((E.flat (E.gaining (E.raw z))).val x.W) :=
      (gain.mul (Confined.is [(E.input, Readable.bare C)] ((input.entire (.row (fun _ k => .tail _ (s k)) (.one (.head _) .nil)) tok c.2).left k) V
        (by simp [Dict.axes]))).congr fun _ _ _ => by simp [Ends.Model.flat, Ends.Model.gaining, X.straight, Γ.gained, summed]
    refine ⟨marked, next, ((raw (fun _ => id) (Dict.valid _) (line.entire (.row (by simp) (.one (.head _) .nil)) tok c.2).1).sub
      (.sums (digitDict E.cut headAxes) (hot.mul (lost (.run _ (List.subset_append_left ..) rfl Z.toCut.axes.symm .nil))) (Dict.valid _)
        (Z.toCut.axes.symm ▸ .rfl))).congr fun _ _ _ => ?_, ((raw (by simp) (Dict.valid _)
          (head.entire (.one (v := E.word) (by simp) (.one (.head _) .nil)) bare c.2).1).sub (lost (.one (.head _) .nil))).congr fun _ _ _ => (Ex.val_sub ..).symm⟩
    rw [Ends.Model.chosen, Ex.val_sub, Ends.Model.bowed, X.straight, if_neg Bool.false_ne_true]
    exact congrArg _ (val_sums (x := _ * _)).symm
  · simp [actedEx, h.1.1.1.1.1.1.1.overRows m.ok, Ends.Model.acting, Γ.ticks]
end Readable.Direct
