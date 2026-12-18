-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The turns of the head and the totals are those of KL.Far.Whole. -/
import Chain.TurnsFit
import KL.FarFill
import Dyadic.Firm
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy.Turns
open KL hiding parts
open Readable.Model hiding turns
open KL.Spec Readable.Chain Function
open Finset hiding card
attribute [-simp] spot_zero far_sizes far_spot
open Ends.Model (cell power)
attribute [local irreducible] Tensor.add.V Tensor.mul.V Tensor.summed.V Tensor.sized.V Tensor.V.val Grid.V.run
variable [M : Far] (j : ℕ)
local notation "S" => KL.Far.Whole.S far
def toldParts : List (String × ℕ × Spec.Ex) := [("token", 1, (S).token - (S).asked), ("next", 1, (S).next - (S).closing * (S).next),
  ("judged", 1, far.sign j 0 + far.sign j 1), ("end", 1, far.sign j 2),
  ("D", 2, far.noiseValue j - far.ranking (far.ownNoise j) (far.cleared * (S).underFives)), ("closing", 1, (S).sixth)]
def telling : List Spec.Ex := far.tells j ++ (far.turnGuard j).zero.drop 2
/-- A turn's rules over the prime but for those on a client's arrays. -/
def turnCore : Rules := { far.turnRules j with zero := (far.turnRules j).zero.take 3 ++ (far.turnGuard j).zero.take 2 }
def turnNames : List Nm :=
  ["score", "noise", "noise#stored", "ceiling", "margins"].map (cell · j) ++ (far.margins j).roles.map (far.margins j).name
def unveiled : Spec.Ex := far.starts * .total ((List.range (S).flags).map fun b =>
  power b * Cell.plane ⟨cell "safeguard/verdict", [.on [(S).card], .on [(S).slot], .num 0, .num b]⟩ far.ends.verdictBits)
abbrev chosenWords := far.near.logitWords "ends/chosen"
abbrev scoreFields := [("near", 12), ("room", 12), ("close", 1), ("far", 1), ("end", 1), ("noise", 15)]
variable [Setting] (x : Both)
def Margined : Prop := ((far.turnExact j).Hold x.W ∧
    (x.honest → ∀ e, Ok e → Bf16.marginEntry.Firm false ((far.margins j).bits x.W e) ((far.marginSum j).val x.W e))) ∧
  x.Nil (.whole (far.noiseValue j - (far.noise j).number 0 15))
def Judged : Prop := Margined j x ∧ (turnCore j).Hold x.W
/-- All rules over the prime but those on a reader's arrays. -/
def Stated : Prop := (∀ R ∈ [(S).hotRules (S).byCard "token0" "token1" "token2" "token3", (S).hotRules (S).cut "next0" "next1" "next2" "next3",
  far.markRules, far.patternRules, far.verdictRule, far.namedRule] ++ far.signRules, R.Hold x.W) ∧ x.Bits (far.pads, 13) ∧
  ∀ j < turns, (turnCore j).Hold x.W
/-- The output says these rules. -/
def Speaks (o : Model.Output.V) (zs : List Spec.Ex) : Prop := SayableBy o ∧ (SaidBy o x ↔ ∀ z ∈ zs, x.Zero z)
/-- What the turns read. -/
structure Turning (Y : Model.Marked.V) (n : Bfloat.Normed.V) (chosen : Grid.V) (next allClear : Tensor.V) : Prop where
  (placed : Chunks x.W) (words : Based [Bf16.wordData 28 17 11, Bf16.wordData 12 0 12, Bf16.powers 31] x.W)
  normed : Equals x ((M.frame.d, channels) :: seatRows) (Bfloat.Normed.tensor.V n) ((far.atRow layers).val x.W)
  (closing : Is x seatRows Y.closing ((S).closing.val x.W)) (judged : Is x seatRows Y.judged ((S).judged.val x.W))
  (piece : Is x seatRows Y.piece ((S).branded.val x.W)) (asked : Is x seatRows Y.asked ((S).asked.val x.W))
  (token : Is x seatRows Y.token ((S).token.val x.W)) (next : Is x seatRows next ((S).next.val x.W))
  (chosen : x.Words [[card], [slot], position] chosenWords chosen) (clear : Is x seatRows allClear (far.cleared.val x.W))
  lacking : x.Nil (Bf16.Whole.unused (.on [(S).word]) - Bf16.weights 0 "head/unused" (Nemotron.each [(S).word]))
variable {j x} [L : Pieced] [Z : Mannered]
omit [Setting] in
theorem far_facts : far.question ≠ 0 ∧ (S).marked ∧ far.ends.ranked ∧ (S).clear = M.terms.test.clear ∧ clientSlots = M.slots := by
  have q : far.question ≠ 0 := Z.question.ne'
  refine ⟨q, congrArg (·.marked) Z.manner, ?_, rfl, if_neg (by simp [Outline.terms, unprompted.1])⟩
  simp [Ends.Model.ranked, show far.ends.strict = true from congrArg (·.strict) Z.manner, (L.ok.1.2.2.2.2.2.2 q).1]; exact ⟨rfl, q⟩
omit [Setting] in
theorem fives {W e} (o : Ok e) : (S).underFives.val W e = if e (S).word < (S).clear then 1 else 0 :=
  Ends.Model.underFives_val (by exact L.ok.1.cuts.2) o (Ends.Model.ranked_is far_facts.2.2.1).2.2
omit [Setting] in
theorem still_parts : ∀ q ∈ toldParts j, Still q.2.2 := by
  simp only [toldParts, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> intro W e r p a b <;>
    simp [Ends.Model.spelled, Ends.Model.counting, Ends.Model.digitOn, Ends.Model.asked, Ends.Model.numberEx_val, Ends.Model.closing,
      Ends.Model.sixth, KL.Far.Whole.ranking, fives a, fives b, apply_ite (Ex.val W), ite_apply, Function.comp_def]
theorem speaks_piece (P : Chunks x.W) (lt : j < turns) {ps} (h : List.Forall₂ (fun p q => p.1 = q.1 ∧ p.2.1 = q.2.1 ∧
    Is x pieceDict p.2.2 ((far.picked j q.2.2).val x.W)) ps (toldParts j)) :
    Speaks x ⟨"number", j, few, [[card, pieceSpan, pos], embeddingLines], ps⟩ (telling j) := by
  have all : ∀ q ∈ toldParts j, (q.1, q.2.1) ∈ clientParts ∧ q.2.1 ∈ [1, 2] ∧ Still q.2.2 := fun q m => ⟨by revert q; simp [toldParts, clientParts],
    by revert q; simp [toldParts], still_parts q m⟩
  rw [show telling j = (toldParts j).map fun q => far.told j q.1 ([.on [(S).word]].take (q.2.1 - 1)) q.2.2 from rfl]
  refine ⟨⟨.inr ⟨rfl, ?_, .inl ⟨rfl, rfl, ?_⟩⟩, fun p m => (exists_of_forall₂ h m).choose_spec.2.2.2.1⟩, ?_⟩
  iterate 2 exact List.forall_mem_map.2 fun p m => let ⟨q, u, a, b, _⟩ := exists_of_forall₂ h m; by simp only [a, b, all q u]
  simp only [SaidBy]; generalize toldParts j = l at h all
  induction h with
  | nil => simp
  | cons r _ ih =>
    simp only [List.map_cons, List.forall_mem_cons] at all ⊢; rw [r.1, r.2.1]
    exact and_congr (told_iff P lt all.1.2.1 all.1.2.2 r.2.2) (ih all.2)
theorem speaks_bits (P : Chunks x.W) {a} (h : Is x slotDict a (unveiled.val x.W)) :
    Speaks x ⟨"reveal", 0, slot, [], [("verdict", 0, a)]⟩ far.unveilRule.zero := ⟨⟨.inl ⟨rfl, rfl, rfl⟩, by simpa using h.1⟩, by
  simp only [SaidBy, KL.Far.Whole.unveilRule, List.forall_mem_singleton]
  exact totals_iff P (fun _ _ _ _ _ _ => by simp [datum, Function.comp_def]) h.2⟩
variable [Booked]
/-- **The rules**, as the text has them. -/
theorem far_rules : far.rules.Hold x.W ↔ Stated x ∧ ∀ z ∈ far.unveilRule.zero ++ (List.range turns).flatMap telling ++ far.totalRules.zero, x.Zero z := by
  have turn j : (far.turnRules j).Hold x.W ∧ (far.turnGuard j).Hold x.W ↔ (turnCore j).Hold x.W ∧ ∀ z ∈ telling j, x.Zero z := by
    simp [x.hold_iff, turnCore, telling, KL.Far.Whole.turnRules, KL.Far.Whole.turnGuard, or_imp, forall_and]; tauto
  replace turn := forall_congr' fun j => imp_congr_right (a := j < turns) fun _ => turn j
  have a : far.totalRules.Hold x.W ↔ (∀ z ∈ far.totalRules.zero, x.Zero z) ∧ x.Bits (far.pads, 13) := by simp [x.hold_iff, KL.Far.Whole.totalRules]
  have b : far.unveilRule.Hold x.W ↔ ∀ z ∈ far.unveilRule.zero, x.Zero z := (x.hold_iff _).trans (and_iff_left ⟨nofun, nofun⟩)
  simp only [KL.Far.Whole.rules, Stated, if_neg far_facts.1, hold_all, List.cons_append, List.nil_append, List.forall_mem_cons, List.forall_mem_append,
    List.forall_mem_map, List.forall_mem_flatMap, List.mem_range, seats_are.2.2.2.2, a, b, imp_and, forall_and] at turn ⊢
  exact ⟨fun ⟨a, b, ⟨h, i⟩, j, c, d, e, f, k, g, l⟩ => have t := turn.1 ⟨j, l⟩; ⟨⟨⟨a, b, c, d, e, f, k⟩, i, t.1⟩, ⟨g, t.2⟩, h⟩,
    fun ⟨⟨⟨a, b, c, d, e, f, k⟩, i, t⟩, ⟨g, u⟩, h⟩ => have t := turn.2 ⟨t, u⟩; ⟨a, b, ⟨h, i⟩, t.1, c, d, e, f, k, g, t.2⟩⟩
theorem firm_far {W} (h : far.more.Hold W) (lt : j < turns) : Firmly W false (far.margins j) :=
  have m := h.of_all (.tail _ (.tail _ (List.mem_map_of_mem (List.mem_range.2 (seats_are.2.2.2.2 ▸ lt)))))
  firmly (m.of_all (.tail _ (.head _))) (m.of_all (.head _)) (w := by simp only [KL.Far.Whole.margins, Bf16.site]; decide)
/-- The way back. -/
theorem judged_of (small : ∀ n l, n.kind ≠ .long → 2 * |x.W n l| < Spec.prime) (h : Stated x) (a : far.exact.Hold x.W) (b : far.more.Hold x.W)
    (lt : j < turns) : Judged j x := by
  have t := a.of_all (.tail _ (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 (seats_are.2.2.2.2 ▸ lt))))))
  refine ⟨⟨⟨t, fun _ => firm_far b lt _ (t.of_all (.tail _ (.head _)))⟩, fun e o => ?_⟩, h.2.2 j lt⟩
  have := Spec.Bits.spell (b := (far.noise j).bits x.W e) ((h.2.2 j lt e o).bits _ (.tail _ (.head _))) 0 15 le_rfl
  have y := (h.2.2 j lt e o).zero _ (.tail _ (.tail _ (.head _)))
  rw [Dy.val_whole, Int.cast_eq_zero]; rw [Ex.val_sub, Cell.val_number] at *
  exact sub_eq_zero.2 (eq_of_small y (small _ _ nofun) (abs_le.2 (by omega)))
variable [Ended] {Q : Seating.V}
omit M L Z [Ended] in
theorem proves_table [Outline] (c : Spec.Cell) {D g name along j2 slots lane fields} (V : D.Valid) (s : Spells D c.ixs g)
    (b : Bare ([] ++ along ++ j2 ++ slots ++ [lane])) (e : g.flatten = card :: along ++ j2 ++ slots ++ [lane]) :
    Proves (fun _ => True) (table.V name [] along j2 slots lane fields true 4 0 [lane])
      (fun t => Fields t fields true ∧ Grid.axes.V t = g.flatten) [c.table] (·.Bits (c, (fields.map (·.2)).sum) ∧ True) fun t x => Sits x D t c := by
  refine (Does.table c.table g b).mono ?_
  rintro t _ ⟨rfl, T, a⟩
  replace a : Grid.axes.V t = g.flatten := by simp [Grid.axes.V, Grid.place.V, a, e]
  exact ⟨⟨T, a⟩, rfl, .table V s T.good (.of_perm T.good.axes.1 (.of_eq a.symm)) T.width (.nil fun _ k => k.2.2) fun _ => trivial⟩
omit M L Z [Booked] [Ended] in
theorem lift_bind {α β γ} {m : V α} {f : α → β} {k : β → XV γ} :
    StateT.lift (StateT.lift (m >>= fun a => pure (f a))) >>= k = StateT.lift (StateT.lift m) >>= fun a => k (f a) := rfl
omit M L Z [Ended] in
theorem single {α β γ} {r : γ → α → Prop} {a H m} {k : List α → XV β} {C l l' R R' P post} (h : Yields (fun _ => True) m (List.Forall₂ r [a]) l R P)
    (g : ∀ y, r a y → Yields (fun x => H x ∧ P [y] x) (k [y]) C l' R' post) : Yields H (m >>= k) C (l ++ l') (fun x => R x ∧ R' x) post :=
  h.bind (fun _ _ => trivial) fun | _, .cons u .nil => g _ u
theorem makes_inPiece : Makes (Chain.inPiece.V j) (InPiece j) := makes_mapOf' Names.bare
theorem score_fields {s} (F : Fields s scoreFields true) : s.table.width = 42 ∧ ∀ q ∈ [("near", 0, 12), ("room", 12, 12), ("close", 24 + 0, 1),
    ("far", 24 + 1, 1), ("end", 24 + 2, 1), ("noise", 27, 15), ("rest", 0, 0)], Grid.field.V s q.1 = s.run q.2.1 q.2.2 :=
  ⟨F.width, by simp [F.field, offset]⟩
theorem proves_scores (lt : j < turns) {Y n chosen next allClear s y lead} (F : Fields s scoreFields true) (p : InPiece j y) :
    Proves (fun x => Turning x Y n chosen next allClear ∧ Sits x pieceDict s (far.score j) ∧
        Is x pieceDict lead ((far.noiseValue j - far.ownNoise j).val x.W))
      (Model.scores.V Q Y embeddingLines 0 few s (fun a => Tensor.summed.V (y * a) [slot, span]) next allClear lead) (fun _ => True) []
      (fun x => ∀ z ∈ (far.turnGuard j).zero.take 2, x.Zero z)
      fun o x => Speaks x ⟨"number", j, few, [[card, pieceSpan, pos], embeddingLines], (o.flatMap (·.parts)).drop 2⟩ (telling j) := by
  have V := Dict.valid pieceDict; obtain ⟨w, f⟩ := score_fields F; obtain ⟨q, marked, ranked, clear, all⟩ := far_facts
  simp only [List.forall_mem_cons] at f
  simp only [Model.scores.V, f, all, if_neg L.slots.not_ge]
  refine .mono (.rule V (far.allClear j * far.nearBy j) (fun x ⟨a, t, _⟩ => ((p.row a.placed lt _ a.clear).mul (by values)).congr (by simp)) <|
    .rule V (far.picked j (S).judged - (far.sign j 0 + far.sign j 1)) (fun x ⟨a, t, _⟩ => ((p.row a.placed lt _ a.judged).sub (by values)).congr (by simp)) <|
    Does.bind (.under Names.bare (V.proper.volume_pos) (List.cons_ne_nil _ _) _) ?_) .rfl fun _ _ => by simp [KL.Far.Whole.turnGuard]; exact fun _ _ => trivial
  rintro u _ ⟨rfl, hu⟩
  refine .pure ⟨trivial, rfl, .nil fun x ⟨a, t, l⟩ => speaks_piece a.placed lt ?_⟩
  have v {e} (o : Ok e) := a.placed.picked lt o
  have under : Is x pieceDict u fun e => if e (S).word < (S).clear then 1 else 0 :=
    .of (hu _) fun η e m => by simp [m.get (.head _), clear, Outline.terms]
  refine .cons ⟨rfl, rfl, p.row a.placed lt _ ?_⟩ (.cons ⟨rfl, rfl, p.row a.placed lt _ ?_⟩ (.cons ⟨rfl, rfl, ?_⟩ (.cons ⟨rfl, rfl, ?_⟩
    (.cons ⟨rfl, rfl, (l.sub ((p.row a.placed lt _ a.clear).mul under)).congr fun _ e m => ?_⟩ (.cons ⟨rfl, rfl, p.row a.placed lt _ ?_⟩ .nil)))))
  iterate 2 obtain ⟨-, -, -, _, _, _, _, _, _, -⟩ := a; exact .congr (by values) (by simp)
  iterate 2 exact .congr (by values) fun _ e m => by simp [(v m.ok).2, moved]
  · simp only [(v m.ok).2, KL.Far.Whole.ranking, ranked, if_true, Ex.val_sub, Ex.val_add, Ex.val_mul, fives (v m.ok).1]; simp [moved]; ring
  · exact (a.closing.add (Is.ofNat.mul a.piece)).congr (by simp [Ends.Model.sixth, marked])
omit L Z [Booked] [Ended] in
theorem spells_line : Spells lineRows [.on [(S).card], .on [far.line]] [[card], inTurn] := .one (.head _) (.one (.tail _ (.head _)) .nil)
omit L Z [Booked] [Ended] in
theorem spells_piece : Spells pieceDict (far.noise j).ixs ([[card], inTurn] ++ [embeddingLines]) :=
  (spells_line.mono (List.subset_cons_self ..)).append (.one (.head _) .nil)
theorem yields_margins (lt : j < turns) {Y n chosen next allClear A s t y} (c : Worded seatRows [[card], [slot], position] A chosenWords chosen)
    (F : Fields s scoreFields true) (T : Fields t [("value", 15)] true) (ta : Grid.axes.V t = card :: inTurn ++ embeddingLines) (P : InPiece j y) :
    Yields (fun x => (Turning x Y n chosen next allClear ∧ Sits x pieceDict s (far.score j)) ∧ Sits x pieceDict t (far.noise j))
      (Bfloat.margins.V n chosen allClear inTurn (fun a => Tensor.summed.V (y * a) [slot, span]) s t) (fun _ => True) ((turnNames j).drop 2)
      (Margined j) fun y x => Is x pieceDict y.2.2 ((far.noiseValue j - far.ownNoise j).val x.W) := by
  have V := Dict.valid pieceDict; have sub := List.subset_cons_self ((S).word, embeddingLines); have s1 := spells_piece (j := j)
  have point : (far.marginSum j).point ≤ 547 := by
    have : (far.probedEx layers).point = 414 := by rw [KL.Far.Whole.probedEx, Bf16.probedEx, if_neg (by exact lt_irrefl _)]; cases layers <;> rfl
    exact max_le (show 10 ≤ 547 by decide) (show 0 + (far.probedEx layers).point + 133 ≤ _ by omega)
  have kept : Proves (Sits · pieceDict t (far.noise j))
      (StateT.lift (stored.V "noise" (Grid.field.V t "value") (Tensor.sized.V (Grid.field.V t "value") false)))
      (fun _ => True) [cell "noise#stored" j] (·.Nil (.whole (far.noiseValue j - (far.noise j).number 0 15)) ∧ True) fun y x =>
      Is x pieceDict y ((far.noiseValue j).val x.W) ∧ Is x pieceDict y (((far.noise j).number 0 15).val x.W) := by
    have w : 0 + 15 ≤ _ := T.width.ge; have G := (Has.run (θ := 0) T.good w).1
    rw [show Grid.field.V t "value" = t.run 0 15 from T.field _, G.sized]
    refine (Does.stored (cell "noise#stored" j) ([[card], inTurn] ++ [embeddingLines]) G.axes.2.1).mono ?_
    rintro y _ ⟨rfl, ya, hy⟩
    exact ⟨trivial, rfl, .kept V s1 (.of_perm (ya.1 ▸ ya.2.1) (by simp [ya.1, axes_run, ta])) _ (fun x k => (Is.run k w).of_has hy)
      (.nil fun x k => ⟨k.2.is s1, (Is.run k.1 w).of_has hy⟩)⟩
  obtain ⟨wide, f⟩ := score_fields F; simp only [List.forall_mem_cons] at f
  simp only [Bfloat.margins.V, bind_assoc, pure_bind, f]
  refine .mono (.reading Ended.unused fun u _ _ => .bind (.lift kept) (fun _ h => h.1.2) fun y _ =>
    .bind (.lift (Proves.hashLast (k := pure) (.pure (C := fun _ => True) (post := fun _ _ => True) trivial fun _ _ => trivial)))
      (fun _ _ => trivial) fun _ _ =>
    .bind (.wordTable (far.ceiling j) rfl (Dict.valid ((Bf16.word (11 + 1), [wordAxis (11 + 1)]) :: _ :: pieceDict)) (spells_line.mono (sub _))
      (.of_perm V.tail.nodup .rfl) Names.bare) (fun _ _ => trivial) fun top k => .quiet (.signedIn k) fun _ h0 => .quiet (.signedIn c) fun _ h1 =>
    .exact V ((far.sign j 0 + far.allClear j : Spec.Ex) * ((far.ceiling j).value (-10) -
      far.pickedDy j (chosenWords.value (-554) 17) - (far.ownNoise j + far.nearBy j : Spec.Ex) * .two (-10))) ?_ <|
    single (.siteTable [far.margins j] (far.margins j).table V s1 (.of_perm (Names.nodup (card :: inTurn ++ embeddingLines)) .rfl) Names.bare (by simp)
      ⟨rfl, fun _ => rfl, by simp [Bf16.entries, KL.Far.Whole.margins, Bf16.site]⟩) fun m hm =>
      .quiet (.signedIn k) fun _ h2 => .reading Ended.lines fun w _ _ =>
      .bind (.equals hm (far.marginSum j) point none nofun ?_) (fun _ => id) fun _ _ => .pure trivial ?_)
    (by simp [turnNames, KL.Far.Whole.ceiling, KL.Far.Whole.margins, Bf16.site, Bf16.Words.cell]) fun x _ => ?_
  · rintro x ⟨⟨⟨⟨⟨⟨p, z⟩, -⟩, -⟩, -⟩, -⟩, w⟩
    exact (((Is.run z (by omega)).add (P.row p.placed lt _ p.clear)).equals.mul (((h0 x (p.words.mono (List.subset_cons_self ..)) w).sub
      (P.picked p.placed lt _ ((h1 x (p.words.mono (List.cons_subset_cons _ (List.subset_cons_self ..))) p.chosen).mono (sub _)))).sub
      (((Is.run z (by omega)).add (.run z (by omega))).equals.mul .two))).congr fun _ _ _ => by simp
  · rintro x ⟨⟨⟨⟨⟨⟨⟨⟨p, -⟩, -⟩, u⟩, -, y⟩, -⟩, w⟩, z⟩, v⟩
    have used := (Equals.ofNat (k := 1)).sub ((u.equals (D := pieceDict) (.one (.head _) .nil)).congr fun _ e m =>
      (sub_eq_zero.1 ((Dy.val_sub ..).symm.trans (p.lacking e m.ok))).symm)
    refine ⟨z _ (.head _), (((used.mul (h2 x (p.words.mono (List.subset_cons_self ..)) w)).sub ((used.mul y.equals).mul .two)).sub
      (P.picked p.placed lt (far.headSum (far.near.lineOf "head/lines" (.on [(S).word]))) ((((p.normed.mono (by amid)).mul (v.equals
      (.one (.tail _ (.head _)) (.one (.head _) .nil)))).sum M.frame.d (Dict.valid _)).congr fun _ _ _ => ?_))).congr fun _ _ _ => ?_, .none⟩
    · simp only [KL.Far.Whole.headSum, Dy.val_sum, Dy.val_mul]; rfl
    · simp only [KL.Far.Whole.marginSum, KL.Far.Whole.bounds, Dy.val_sub, Dy.val_mul, Dy.val_whole, Dy.val_two, Dy.val_one, Nat.cast_one]; rfl
  · rintro x ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, z⟩, -⟩, -⟩, y, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩
    exact (y.sub (.run z (by omega))).congr fun _ _ _ => by simp
  simp only [Margined, Summed, KL.Far.Whole.turnExact, both_all, exactly_iff, rules_iff, words_iff (w := far.ceiling j) rfl, if_neg far_facts.1,
    List.forall_mem_cons, List.not_mem_nil, Option.not_mem_none, false_imp_iff, implies_true]
  tauto
theorem yields_judge (lt : j < turns) {Y n chosen next allClear A} (c : Worded seatRows [[card], [slot], position] A chosenWords chosen) :
    Yields (Turning · Y n chosen next allClear) (Chain.judge.V Q Y n chosen next allClear j)
      (fun y => y.1.length = 4 ∧ Fields y.1[3]! scoreFields true) (turnNames j) (Judged j)
      fun y x => Sits x lineRows y.1[3]! (far.score j) ∧ Speaks x y.2 (telling j) := by
  have V := Dict.valid pieceDict; have sub := List.subset_cons_self ((S).word, embeddingLines)
  have entry {s a b r} (h : Enters s [.entry s [(a, b)]] r) : Proves (Sits · lineRows s (far.score j)) (Grid.zeroProduct.V s a b)
      (fun _ => True) [] (fun x => (∀ z ∈ r (far.score j), x.Zero z) ∧ True) fun _ _ => True :=
    Does.zeroProduct.mono fun _ _ e => e.1 ▸ ⟨trivial, rfl, .entry h V.tail (fun _ => id) (.nil fun _ _ => trivial)⟩
  simp only [Chain.judge.V, lift_bind]
  refine .mono (.bind (.lift (proves_table (far.score j) V.tail spells_line (Names.bare (A := inTurn)) rfl)) (fun _ _ => trivial) fun s T =>
    .bind (.lift (entry (.product (z := fun c => let u := c.number 0 12 + c.number 12 12 + 2305 * c.plane (24 + 2) - 2816; u * u) ?_)))
      (fun _ => And.right) fun _ _ =>
    .bind (.lift (entry (.product (z := fun c => c.plane (24 + 1) * (c.number 12 12 + c.plane (24 + 2))) ?_))) (fun _ h => h.1.2) fun _ _ =>
    .bind (.lift (proves_table (far.noise j) V spells_piece (Names.bare (A := inTurn ++ embeddingLines)) rfl)) (fun _ _ => trivial) fun t N =>
    .made makes_inPiece fun _ P => .bind (yields_margins lt c T.1 N.1 N.2 P) (fun _ h => ⟨h.1.1.1.imp_right (·.mono (sub _)), h.2⟩) fun _ _ =>
    .made makes_inPiece fun _ P => .bind (.lift (proves_scores lt T.1 P)) (fun _ h => ⟨h.1.1.1.1.1, h.1.1.1.1.2.mono (sub _), h.2⟩) fun _ _ =>
    .pure ⟨rfl, T.1⟩ fun _ h => ⟨h.1.1.1.1.1.2, h.2⟩) (by simp [turnNames]) fun x _ => ?_
  iterate 2
    obtain ⟨wide, f⟩ := score_fields T.1; simp only [List.forall_mem_cons] at f; simp only [f]
    exact fun x D c h => ⟨_, _, by values, by values, by simp [gapClip, halfNat]⟩
  have (h : Margined j x) := h.2.zero
  simp only [Judged, x.hold_iff, turnCore, KL.Far.Whole.turnRules, List.cons_append, List.take, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, List.map, List.sum_cons, List.sum_nil]
  tauto
theorem yields_totals {scores : List Grid.V} (n : scores.length = turns) (f : ∀ s ∈ scores, Fields s scoreFields true) :
    Yields (fun x => Chunks x.W ∧ ∀ q ∈ scores.zipIdx, Sits x lineRows q.1 (far.score q.2)) (Chain.totals.V scores) (fun _ => True)
      [cell "pads"] (·.Bits (far.pads, 13)) fun o x => Speaks x o far.totalRules.zero := by
  have V := Dict.valid seatRows
  have each key first k (m : (key, first, k) ∈ [("near", 0, 12), ("far", 24 + 1, 1)]) (le : first + k ≤ 42) : Declares (scores.zipIdx.mapM fun q => StateT.lift (StateT.lift
      (Chain.inPiece.V q.2)) >>= fun y => pure (Tensor.summed.V (y * Grid.field.V q.1 key) [few, pieceSpan])) fun l log => log = [] ∧
      ∀ x, (∀ q ∈ scores.zipIdx, Sits x lineRows q.1 (far.score q.2)) →
        Is x seatRows (added.V l) ((far.gathered (far.score · |>.number first k)).val x.W) := by
    refine .mono (.mapM («S» := fun q a => ∀ x, (∀ q ∈ scores.zipIdx, Sits x lineRows q.1 (far.score q.2)) → Is x seatRows a
      ((Spec.Ex.sum far.line (far.inPiece q.2 * (far.score q.2).number first k)).val x.W)) fun q u => .made makes_inPiece fun y p =>
      .pure ⟨rfl, fun x h => ?_⟩) fun l _ => .imp_right fun h x s =>
      (Is.added' (List.forall₂_map_right_iff.2 (h.imp fun _ _ a => a x s).flip)).congr fun _ e _ => ?_
    · have F := score_fields (f _ (List.fst_mem_of_mem_zipIdx u)); have := p.gathered (Is.run (h q u) (le.trans F.1.ge))
      rwa [F.2 (key, first, k) (by simp at m ⊢; tauto)]
    rw [KL.Far.Whole.gathered, Ex.val_upTo, seats_are.2.2.2.2, ← n, ← sum_map_range, List.range_eq_range', ← List.zipIdx_map_snd,
      List.map_map, List.map_map]; rfl
  have total {x a z key} (P : Chunks x.W) (h : Is x seatRows a (z.val x.W)) (s : Still (.sum (S).row z)) :=
    totals_iff (holder := "number") (key := key) (j := turns) P s fun η e m => m.sumOn (E := [((S).row, position)])
      (V.reorder (List.perm_append_singleton ..).symm) fun η e k => h.2 η e (k.mono (by simp))
  simp only [Chain.totals.V, mapIdxM_eq, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, map_bind, map_pure]
  refine .mono (.bind (.lift (proves_table far.pads (g := [[card], [slot], position]) V (.one (by simp) (.one (by simp) (.one (by simp) .nil))) Names.bare rfl)) (fun _ _ => trivial)
    fun t T => .quiet (each _ 0 12 (by simp) (by simp)) fun _ a => .quiet (each _ (24 + 1) 1 (by simp) (by simp)) fun _ b =>
    .pure trivial fun x ⟨⟨P, s⟩, h⟩ => ?_) .rfl (by simp)
  have w := T.1.width
  have a := (a x s).add (.run h (first := 0) (k := 12) (by simp [w])); have b := (b x s).add (.run h (first := 12) (k := 1) (by simp [w]))
  simp only [T.1.field]
  refine ⟨⟨.inr ⟨rfl, by simp [clientParts], .inr ⟨rfl, rfl, by simp⟩⟩, List.forall_mem_cons.2 ⟨a.1, List.forall_mem_singleton.2 b.1⟩⟩, ?_⟩
  simp only [SaidBy, KL.Far.Whole.totalRules, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true]
  refine and_congr (total P a ?_) (and_congr_left' (total P (b.congr ?_) ?_)) <;> simp [Still, KL.Far.Whole.gathered]
end Readable.Direct.Dy.Turns
namespace Readable.Chain
export Direct.Dy.Turns (Pieced sizes_far Judged telling Stated Speaks far_rules judged_of yields_judge yields_totals)
end Readable.Chain
