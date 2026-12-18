-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The head and the score are those of KL.Ends.Model. -/
import Dyadic.Safeguard
import Dyadic.OutputTrue
import KL.SaysTold
import Dyadic.HeadRules
noncomputable section
namespace Readable.Direct.Dy
set_option linter.unusedSectionVars false
attribute [local irreducible] Tensor.add.V Tensor.mul.V Tensor.summed.V Tensor.fix.V Tensor.sized.V Tensor.scaled.V Tensor.V.val Grid.V.run
open KL KL.Spec Readable.Model Model Finset Function
open Ends.Model (cell power)
variable [Setting] [Booked] [M : Bfloat]
variable (E : Ends.Model) (j : ℕ)
variable [X : Fit E] [Y : Mannered]
/-- The output of turn j. -/
structure Scored (rows : Axes) (o : Output.V) (x : Both) : Prop where
  (holder : o.holder = "number") (first : o.first = E.first j) (slots : o.slots = fewAxis E j) (groups : o.groups = [rows, headLines])
  parts : List.Forall₂ (fun p q => p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ Is x (turnDict E j) p.2.2 (q.2.2.val x.W)) o.parts (toldParts E j)
variable {E j} {x : Both} {Q : Seating.V} {L : Starts}
omit [Setting] [Booked] M in
theorem exists_of_forall₂ {α β} {R : α → β → Prop} {l m} (h : List.Forall₂ R l m) {a} (k : a ∈ l) : ∃ b ∈ m, R a b := by
  induction h with
  | nil => cases k
  | cons r _ ih => obtain rfl | k := List.mem_cons.1 k; exacts [⟨_, List.mem_cons_self, r⟩, (ih k).imp fun _ u => ⟨.tail _ u.1, u.2⟩]
theorem toldParts_le : ∀ q ∈ toldParts E j, q.2.1 ≤ 2 := by simp [toldParts]
variable [Z : Headed E]
theorem Scored.good {o} (h : Scored E j X.rowAxes o x) (lt : j < E.turns) : o.Good X.cardAxes := by
  have := stands_its lt; have V := (Dict.valid (turnDict E j)).axes
  have p : (fewAxis E j :: X.cardAxes ++ [X.rowAxes, headLines].flatten).Perm (turnDict E j).axes := by
    simp only [Dict.axes, seatDict, List.flatMap_cons, List.flatMap_nil, List.flatten_cons, List.flatten_nil]; grind
  refine ⟨fun q m => ?_, by simp [h.groups], ?_, ?_⟩
  · obtain ⟨r, n, -, a, b⟩ := exists_of_forall₂ h.parts m
    exact ⟨b.1, by rw [a, h.groups]; exact toldParts_le r n⟩
  · rw [h.slots, h.groups]; exact ⟨p.nodup_iff.2 V.1, fun a m => V.2.1 a (p.subset m), fun a m => V.2.2 a (p.subset m)⟩
  · have := Ends.Model.first_le (S := E) (j := j + 1) lt; have := Ends.Model.first_lt (Z.slots.1 ▸ Z.slots.2) X.head.2.2 lt
    rw [h.first, h.slots, ← Z.slots.1]; simp only [fewAxis, axis]; omega
theorem Scored.true_iff {o} (h : Scored E j X.rowAxes o x) (lt : j < E.turns) (flat : E.packed = false) :
    o.True X.cardAxes x.θ x.own ↔ ∀ z ∈ telling E j, x.Zero z := by
  simp only [telling, List.forall_mem_map, Output.V.True, h.holder, h.first, h.slots, h.groups, List.headD_cons, Both.own]
  have p := h.parts; have le := toldParts_le (E := E) (j := j); generalize o.parts = l, toldParts E j = m at p le
  induction p with
  | nil => simp
  | cons r _ ih =>
    simp only [List.forall_mem_cons] at le ⊢; rw [r.1, r.2.1]; exact and_congr (told_iff lt flat le.1 r.2.2) (ih le.2)
/-- The output of bits, which has the value g of the request's first row. -/
theorem reveal_iff {a g} (h : Is x [(E.slot, [slot]), (E.card, X.cardAxes)] (Tensor.summed.V a ([Model.card].diff X.cardAxes)) g) (G : a.Good) :
    let o : Output.V := ⟨"reveal", 0, slot, [], [("verdict", 0, a)]⟩
    o.Good X.cardAxes ∧ (o.True X.cardAxes x.θ x.own ↔ ∀ e, Ok e → Spec.prime ∣ Spec.summed [E.card, E.slot] (fun e =>
      (Ends.Model.own "reveal" [.on [E.slot, E.card]]).val x.W e * (g e - (Ends.Model.own "verdict" []).val x.W e)) e) := by
  have V : Dict.Valid [(E.slot, [slot]), (E.card, X.cardAxes)] := (Dict.valid (rowDict E)).sub (by simp [rowDict])
  refine ⟨⟨by simpa, by simp, by simpa [Dict.axes] using V.axes, by simp [slot, axis, Outline.slots]⟩, ?_⟩
  simp only [Output.V.True, List.forall_mem_singleton, if_true]
  refine sums_iff (D := []) (V.reorder (.swap ..)) fun η e m => ?_
  have c := m.same _ List.mem_cons_self; have i := m.get (v := E.slot) (A := [slot]) (by simp)
  have s := (List.diff_sublist [Model.card] X.cardAxes)
  have u := ((Has.self (θ := x.θ) G).summed ((List.nodup_singleton _).sublist s) fun a k => Names.bare (A := [Model.card]) a (s.subset k)).2 η m.range
  rw [List.headD_nil, ← u, h.2 η e (m.mono (by simp))]; simp [Ix.val_on, c, i, Both.own]
theorem reveal_said [Suits] (flat : M.packed = false) {number g} (h : Is x (rowDict ends) number g) (said : Spec.Ix → Spec.Ex)
    (s : ∀ e, Ok e → g (update e ends.row 0) = (said (.num 0)).val x.W e) :
    let o : Output.V := ⟨"reveal", 0, slot, [], [("verdict", 0, alone.V.telling * Tensor.fix.V number (position.diff alone.V.apart) 0)]⟩
    o.Good [Model.card] ∧ (o.True [Model.card] x.θ x.own ↔ x.Zero (Says.unveilBy ends said)) := by
  have u : [(ends.row, position), (ends.slot, [slot]), (ends.card, [Model.card])].Perm (rowDict ends) := (List.perm_append_singleton ..).symm
  have V := (Dict.valid (rowDict ends)).reorder u
  have a := ((Is.ofNat (k := 1)).mul (Is.fix ends.row (h.mono u.symm.subset) V (Nat.zero_le _))).congr fun _ e m => (one_mul _).trans (s e m.ok)
  refine (reveal_iff (E := ends) (Is.sums [] a V.tail (by show ([Model.card].diff [Model.card]).Perm []; simp)) a.1).imp_right (·.trans ?_)
  simp [Says.unveilBy, show ends.packed = false from flat, Both.Zero, summed]
theorem reveal_alone [Suits] (flat : M.packed = false) (all : M.unshown = [] ∧ M.terms.prompted = none) {number}
    (h : Is x (rowDict ends) number (shownAt ends x.W)) :
    let o : Output.V := ⟨"reveal", 0, slot, [], [("verdict", 0, alone.V.telling * Tensor.fix.V number (position.diff alone.V.apart) 0)]⟩
    o.Good [Model.card] ∧ (o.True [Model.card] x.θ x.own ↔ ends.unveilRule.Hold x.W) := by
  have f : Model.bit.size = ends.flags := bit_size all.2
  have s : shown = List.range ends.flags := by rw [shown, show Outline.unshown = [] from all.1, f]; exact List.range_succ.symm
  refine (reveal_said flat h (fun r => .total ((List.range ends.flags).map fun b => power b * Says.flagAt ends b r)) fun e _ => ?_).imp_right
    (·.trans ((x.hold_iff _).trans (by simp only [Ends.Model.unveilRule, List.forall_mem_singleton]; exact and_iff_left ⟨nofun, nofun⟩)).symm)
  simp only [shownAt, s, f, Ex.val_total, List.map_map, sum_map_range]
  refine sum_congr rfl fun b m => ?_
  have := List.nodup_range.idxOf_getElem b (by simpa using m)
  simp [mem_range.1 m, List.getElem_range .. ▸ this, Says.flagAt, Says.entry, Cell.bits]
omit X Y Z M in
theorem Does.under {A : Axes} (b : Bare A) (p : 0 < Readable.volume A) (ne : A ≠ []) (n) :
    Does (under.V A n) fun y l => l = [] ∧ ∀ θ, Has y θ fun η => if index A η < n then 1 else 0 := by
  induction A generalizing n with
  | nil => exact absurd rfl ne
  | cons a A ih =>
    have one {v} (m : v ∈ a :: A) : Bare [v] := by simpa [Bare] using b v m
    have q : 0 < Readable.volume A := Nat.pos_of_mul_pos_left p
    rw [under.V]; refine .made (makes_marking (one (by simp))) fun lower u => ?_
    refine .bind (.foldlM (fun _ y l => l = [] ∧ ∀ θ, Has y θ fun η => if η a < n / Readable.volume A then 1 else 0)
      ⟨rfl, by simpa using u.2⟩ ?_) ?_
    · rintro _ v _ y _ rfl ⟨rfl, h⟩
      exact .made (makes_marking (one (by simp))) fun w k => .pure ⟨rfl, fun θ => by simpa using (h θ).mul (k.2 θ)⟩
    rintro less _ ⟨rfl, h⟩
    refine .ite (fun e => .pure ⟨rfl, by simpa [e] using h⟩) fun e => ?_
    peelD; refine .made (makes_marking (one (by simp))) fun w k => .bind (ih (fun v m => b v (by simp [m])) q e _) ?_
    rintro y _ ⟨rfl, g⟩
    refine .pure ⟨rfl, fun θ => ((h θ).add ((k.2 θ).mul (g θ))).imp_right fun s η r => (s η r).trans ?_⟩
    have := index_lt r q; have d := Nat.div_add_mod n (Readable.volume A); have := Nat.mod_lt n q
    simp only [index_one, decide_eq_true_eq]; have i : index (a :: A) η = Readable.volume A * η a + index A η := rfl
    generalize n / _ = z, n % _ = t at *; subst d
    obtain c | c | c := lt_trichotomy (η a) z
    · rw [if_pos c, if_neg c.ne, if_pos (by nlinarith : index (a :: A) η < _)]; simp
    · simp [c, i]
    · rw [if_neg c.not_gt, if_neg c.ne', if_neg (by nlinarith : ¬index (a :: A) η < _)]; simp
structure Score (s : Grid.V) (r c : ℕ) : Prop where
  (good : s.Good) (hashed : s.table.hashed = true) (width : s.table.width = 55 + r + c)
  (near : Grid.field.V s "near" = s.run 0 12) (room : Grid.field.V s "room" = s.run 12 12) (rest : Grid.field.V s "rest" = s.run 24 r)
  (pad : Grid.field.V s "pad" = s.run (24 + r) 12) (close : Grid.field.V s "close" = s.run (36 + r + 0) 1)
  (far : Grid.field.V s "far" = s.run (36 + r + 1) 1) (last : Grid.field.V s "end" = s.run (36 + r + 2) 1)
  (spare : Grid.field.V s "spare" = s.run (36 + r + 3) 1) (noise : Grid.field.V s "noise" = s.run (40 + r) 15)
  chosen : Grid.field.V s "chosen" = s.run (55 + r) c
def scoreRules (r : ℕ) (t : Spec.Cell) : List Spec.Ex := let fit := t.number 0 12 + t.number 12 12 + 2305 * t.plane (36 + r + 2) - 2816
  [fit * fit, t.plane (36 + r + 0) * t.number 24 r, t.plane (36 + r + 1) * (t.number 12 12 + t.plane (36 + r + 2))]
omit X Y Z in
theorem Does.scoreTable (n g) {few r c} (b : Bare (few :: position)) : Does (scoreTable.V few r c) fun s l => ∃ l', l = .table s n g :: l' ∧
    Score s r c ∧ Grid.axes.V s = Model.card :: few :: position ∧ Clamps l' [] ∧ Enters s l' (scoreRules r) := by
  refine .one (.table n g (by simpa [position] using b)) fun s ⟨F, a⟩ => ?_
  have S : Score s r c := by
    refine ⟨F.good, F.hashed, by simp [F.width]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [F.field, offset] <;> congr 1 <;> omega
  have axes : Grid.axes.V s = Model.card :: few :: position := by simp [Grid.axes.V, Grid.place.V, a, position]
  have w := S.width
  simp only [S.near, S.room, S.rest, S.close, S.far, S.last]
  have e (k) {a b} (h : ∀ x D t, Sits x D s t → ∃ f f', Is x D a f ∧ Is x D b f' ∧ ∀ e, f e * f' e = ((scoreRules r t).getD k 0).val x.W e) :=
    Enters.product h
  peelD; refine .ite (fun _ => ?_) fun z => ?_ <;> peelD
  · exact .pure ⟨_, rfl, S, axes, rfl, (e 0 fun x D t h => ⟨_, _, by values, by values, by simp [scoreRules, gapClip, halfNat]⟩).append
      ((e 1 fun x D t h => ⟨_, _, by values, by values, by simp [scoreRules]⟩).append (e 2 fun x D t h => ⟨_, _, by values, by values, by simp [scoreRules]⟩))⟩
  · exact .pure ⟨_, rfl, S, axes, rfl, ((e 0 fun x D t h => ⟨_, _, by values, by values, by simp [scoreRules, gapClip, halfNat]⟩).append
      (e 2 fun x D t h => ⟨_, _, by values, by values, by simp [scoreRules]⟩)).congr fun _ _ _ => by simp [scoreRules, Nat.eq_zero_of_not_pos z]⟩
/-- What takes tensors to the turn's slots. -/
def Picks (E : Ends.Model) [Fit E] (j : ℕ) (f : Tensor.V → Tensor.V) : Prop := ∀ {x a} (z : Spec.Dy),
  Equals x ((E.word, headLines) :: rowDict E) a (z.val x.W) → Equals x (turnDict E j) (f a) (Spec.Dy.val x.W · ⟨E.picked j z.ex, z.point⟩)
theorem Picks.row {f a} (h : Picks E j f) (z) (k : Is x (rowDict E) a (z.val x.W)) : Is x (turnDict E j) (f a) ((E.picked j z).val x.W) :=
  ((h (.whole z) ((k.mono (List.subset_cons_self ..)).equals.congr fun _ _ _ => (Dy.val_whole _).symm)).congr fun _ _ _ => Dy.val_whole _).is
theorem Does.picking (lt : j < E.turns) : Does (picking.V (E.first j) (fewAxis E j)) fun f l => l = [] ∧ Picks E j f :=
  .assoc <| .made (makes_mapOf Names.bare (by simp)) fun _ p => .pure ⟨rfl, fun _ => .picked lt p⟩
theorem Does.scores (lt : j < E.turns) {U : Marked.V} {s f next allClear lead c} (S : Score s E.high c) (P : Picks E j f) :
    Does (scores.V Q U headLines (E.first j) (fewAxis E j) s f next allClear lead) fun y l =>
      Clamps l [] ∧ y.length = (if clientSlots ≤ E.first j then 0 else 1) ∧
      Tells (fun x => (U.Is E x ∧ Is x (rowDict E) next (E.next.val x.W) ∧ Is x (rowDict E) allClear ((E.closing * (1 - E.beaten 40 100)).val x.W)) ∧
          Sits x (turnDict E j) s (E.score j) ∧ Is x (turnDict E j) lead ((E.noiseValue j - E.ownNoise j).val x.W)) l []
        (fun x => (∀ z ∈ (E.turnGuard j 100).zero.take 2, x.Zero z) ∧ (clientSlots ≤ E.first j → x.Zero (E.picked j E.closing * leadEx E j))) []
        fun x => ∀ o ∈ y, Scored E j Q.rows o x := by
  have := stands_its lt; have V : (turnDict E j).Valid := Dict.valid _; have w := S.width
  simp only [scores.V, S.near, S.rest, S.pad, S.close, S.far, S.last, S.spare]; peelD
  refine .bind (.under (A := headLines) Names.bare (Stands.size (v := E.word) (A := headLines) ▸ Nat.succ_pos _) (List.cons_ne_nil _ _) _) ?_
  rintro u _ ⟨rfl, hu⟩
  have led {x} (c : Is x (rowDict E) allClear ((E.closing * (1 - E.beaten 40 100)).val x.W))
      (l : Is x (turnDict E j) lead ((E.noiseValue j - E.ownNoise j).val x.W)) :
      Is x (turnDict E j) (lead - f allClear * u) ((leadEx E j).val x.W) := (l.sub ((P.row _ c).mul (g := E.under.val x.W) ⟨(hu 0).1, fun η e m => by
        simp [(hu _).2 η m.range, Z.under _ _ m.ok, m.get List.mem_cons_self, X.clear, Outline.terms]⟩)).congr fun _ _ _ => by
    simp only [leadEx, Ends.Model.freed, X.facts.2.2.2.1, if_true, Ex.val_sub, Ex.val_add, Ex.val_mul]; ring
  have two {l R post} (h : Tells _ l [] R [] post) := Tells.rule V (E.picked j (E.closing * (1 - E.beaten 40 100)) * (E.near j + E.rest j))
    (a := f allClear * (s.run 0 12 + s.run 24 E.high)) (H := fun x => (U.Is E x ∧ Is x (rowDict E) next (E.next.val x.W) ∧
      Is x (rowDict E) allClear ((E.closing * (1 - E.beaten 40 100)).val x.W)) ∧ Sits x (turnDict E j) s (E.score j) ∧
      Is x (turnDict E j) lead ((E.noiseValue j - E.ownNoise j).val x.W))
    (fun x ⟨⟨_, _, c⟩, t, _⟩ => (P.row _ c).mul (.add (by values) (by values))) <| .rule V (E.picked j E.judged - (E.sign j 0 + E.sign j 1))
    (a := f U.judged - (s.run (36 + E.high + 0) 1 + s.run (36 + E.high + 1) 1))
    (fun x ⟨⟨c, _⟩, t, _⟩ => ((P.row _ c.judged).sub (by values)).congr (by simp)) h
  refine .ite (fun late => .bind (.picking lt) ?_) fun early => ?_
  · rintro g _ ⟨rfl, G⟩; peelD
    exact .pure ⟨rfl, by simp [late], (two (.rule V (E.picked j E.closing * leadEx E j) (fun x h => (G.row _ h.1.1.closing).mul (led h.1.2.2 h.2.2))
      (.nil (by simp)))).mono (fun _ => id) .rfl (by simp [Ends.Model.turnGuard, late, and_assoc]) fun _ => id⟩
  · peelD
    refine .pure ⟨rfl, by simp [early], (two (.nil fun x ⟨⟨c, n, a⟩, t, l⟩ => ?_)).mono (fun _ => id) .rfl
      (by simp [Ends.Model.turnGuard, early]) fun _ => id⟩
    refine List.forall_mem_singleton.2 ⟨rfl, rfl, rfl, rfl, .cons ⟨rfl, rfl, ?_⟩ (.cons ⟨rfl, rfl, ?_⟩ (.cons ⟨rfl, rfl, P.row _ ?_⟩ (.cons ⟨rfl, rfl, P.row _ ?_⟩
      (.cons ⟨rfl, rfl, ?_⟩ (.cons ⟨rfl, rfl, ?_⟩ (.cons ⟨rfl, rfl, led a l⟩ (.cons ⟨rfl, rfl, P.row _ ?_⟩ .nil)))))))⟩
    all_goals obtain ⟨_, -, -, _, _, _, -⟩ := c; (try dsimp only); exact .congr (by values) (by simp [Ends.Model.sixth, X.facts.2.1.1])
end Readable.Direct.Dy
