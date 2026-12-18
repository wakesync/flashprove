-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The head and the score are those of KL.Ends.Model. -/
import Direct.Safeguard
import Direct.Clamped
import Direct.OutputTrue
import Direct.Twins.Attention
import KL.SaysTold
import Direct.HeadRules
noncomputable section
namespace Readable.Direct
set_option linter.unusedSectionVars false
attribute [local irreducible] Tensor.add.V Tensor.mul.V Tensor.summed.V Tensor.fix.V Tensor.sized.V
    Tensor.scaled.V Tensor.V.val Grid.V.run
open KL KL.Spec Model Finset Function
open Ends.Model (cell power)
section
variable [Setting] [Booked] [M : Outline] [Lined]
variable (E : Ends.Model) (j : ℕ)
variable [X : EndsFit E] [Y : Mannered]
/-- The output of turn j. -/
structure Scored (rows : Axes) (o : Output.V) (x : Both) : Prop where
  (holder : o.holder = "number") (first : o.first = E.first j) (slots : o.slots = fewAxis E j) (groups :
    o.groups = [rows, headAxes])
  parts : List.Forall₂ (fun p q => p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ Is x (turnDict E j) p.2.2 (q.2.2.val x.W)) o.parts (toldParts E j)
variable {E j} {x : Both} {Q : Seating.V} {L : Starts}
omit [Setting] [Booked] M X Y in
theorem exists_of_forall₂ {α β} {R : α → β → Prop} {l m} (h : List.Forall₂ R l m) {a} (k : a ∈ l) : ∃ b ∈ m, R a b := by
  induction h with
  | nil => cases k
  | cons r _ ih => obtain rfl | k := List.mem_cons.1 k; exacts [⟨_, List.mem_cons_self, r⟩, (ih k).imp fun _ u =>
      ⟨.tail _ u.1, u.2⟩]
theorem toldParts_le : ∀ q ∈ toldParts E j, q.2.1 ≤ 2 := by simp [toldParts]
variable [Z : Topped E]
theorem Scored.good {o} (h : Scored E j X.rowAxes o x) (lt : j < E.turns) : o.Good X.cardAxes := by
  have := stands_its lt; have V := (Dict.valid (turnDict E j)).axes
  have p : (fewAxis E j :: X.cardAxes ++ [X.rowAxes, headAxes].flatten).Perm (turnDict E j).axes := by
    simp only [Dict.axes, seatDict, List.flatMap_cons, List.flatMap_nil, List.flatten_cons, List.flatten_nil]; grind
  refine ⟨fun q m => ?_, by simp [h.groups], ?_, ?_⟩
  · obtain ⟨r, n, -, a, b⟩ := exists_of_forall₂ h.parts m
    exact ⟨b.1, by rw [a, h.groups]; exact toldParts_le r n⟩
  · rw [h.slots, h.groups]; exact ⟨p.nodup_iff.2 V.1, fun a m => V.2.1 a (p.subset m), fun a m => V.2.2 a (p.subset m)⟩
  · have := Ends.Model.first_le (S := E) (j := j + 1) lt; have := Ends.Model.first_lt (Z.slots.1 ▸ Z.slots.2) X.head.2.2 lt
    rw [h.first, h.slots]; refine le_of_le_of_eq ?_ Z.slots.1; simp only [fewAxis, axis]; omega
theorem Scored.true_iff {o} (h : Scored E j X.rowAxes o x) (lt : j < E.turns) (flat : E.packed = false) :
    o.True X.cardAxes x.θ x.own ↔ ∀ z ∈ E.telling j, x.Zero z := by
  simp only [telling_eq, List.forall_mem_map, Output.V.True, h.holder, h.first, h.slots, h.groups, List.headD_cons, Both.own]
  have p := h.parts; have le := toldParts_le (E := E) (j := j); generalize o.parts = l, toldParts E j = m at p le
  induction p with
  | nil => simp
  | cons r _ ih =>
    simp only [List.forall_mem_cons] at le ⊢; rw [r.1, r.2.1]; exact and_congr (told_iff lt flat le.1 r.2.2) (ih le.2)
/-- The output of bits, which has the value g of the request's first row. -/
theorem reveal_iff {a g} (h : Is x [(E.slot, [slot]), (E.card,
    X.cardAxes)] (Tensor.summed.V a ([Model.card].diff X.cardAxes)) g) (G : a.Good) :
    let o : Output.V := ⟨"reveal", 0, slot, [], [("verdict", 0, a)]⟩
    o.Good X.cardAxes ∧ (o.True X.cardAxes x.θ x.own ↔ ∀ e, Ok e → Spec.prime ∣ Spec.summed [E.card, E.slot] (fun e =>
      (Ends.Model.own "reveal" [.on [E.slot, E.card]]).val x.W e * (g e - (Ends.Model.own "verdict" []).val x.W e)) e) := by
  have V : Dict.Valid [(E.slot, [slot]), (E.card, X.cardAxes)] := (Dict.valid (rowDict E)).sub (by simp [rowDict])
  refine ⟨⟨by simpa, by simp, by simpa [Dict.axes] using V.axes, by simp [slot, axis]⟩, ?_⟩
  simp only [Output.V.True, List.forall_mem_singleton, if_true]
  refine sums_iff (D := []) (V.reorder (.swap ..)) fun η e m => ?_
  have c := m.same _ List.mem_cons_self; have i := m.get (v := E.slot) (A := [slot]) (by simp)
  have s := (List.diff_sublist [Model.card] X.cardAxes)
  have u := ((Has.self (θ := x.θ) G).summed ((List.nodup_singleton _).sublist s) fun a k => Names.bare (A :=
    [Model.card]) a (s.subset k)).2 η m.range
  rw [List.headD_nil, ← u, h.2 η e (m.mono (by simp))]; simp [Ix.val_on, c, i, Both.own]
omit X Y Z in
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
    peel; refine .made (makes_marking (one (by simp))) fun w k => .bind (ih (fun v m => b v (by simp [m])) q e _) ?_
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
  (near : Grid.field.V s "near" = s.run 0 12) (room : Grid.field.V s "room" = s.run 12 12) (rest :
    Grid.field.V s "rest" = s.run 24 r)
  (pad : Grid.field.V s "pad" = s.run (24 + r) 12) (close : Grid.field.V s "close" = s.run (36 + r + 0) 1)
  (far : Grid.field.V s "far" = s.run (36 + r + 1) 1) (last : Grid.field.V s "end" = s.run (36 + r + 2) 1)
  (spare : Grid.field.V s "spare" = s.run (36 + r + 3) 1) (noise : Grid.field.V s "noise" = s.run (40 + r) 15)
  chosen : Grid.field.V s "chosen" = s.run (55 + r) c
def scoreRules (r : ℕ) (t : Spec.Cell) : List Spec.Ex :=
  let fit := t.number 0 12 + t.number 12 12 + 2305 * t.plane (36 + r + 2) - 2816
  [fit * fit, t.plane (36 + r + 0) * t.number 24 r, t.plane (36 + r + 1) * (t.number 12 12 + t.plane (36 + r + 2))]
omit X Y Z in
theorem Does.scoreTable (n g) {few r c} (b : Bare (few :: position)) : Does (scoreTable.V few r c) fun s l =>
    ∃ l', l = .table s n g :: l' ∧
    Score s r c ∧ Grid.axes.V s = Model.card :: few :: position ∧ Clamps l' [] ∧ Enters s l' (scoreRules r) := by
  refine .one (.table n g (by simpa [position] using b)) fun s ⟨F, a⟩ => ?_
  have S : Score s r c := by
    refine ⟨F.good, F.hashed, by simp [F.width]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [F.field, offset] <;>
      congr 1 <;> omega
  have axes : Grid.axes.V s = Model.card :: few :: position := by simp [Grid.axes.V, Grid.place.V, a, position]
  have w := S.width
  simp only [S.near, S.room, S.rest, S.close, S.far, S.last]
  have e (k) {a b} (h : ∀ x D t, Sits x D s t → ∃ f f', Is x D a f ∧ Is x D b f' ∧
    ∀ e, f e * f' e = ((scoreRules r t).getD k 0).val x.W e) :=
    Enters.product h
  peel; refine .ite (fun _ => ?_) fun z => ?_ <;> peel
  · exact .pure ⟨_, rfl, S, axes, rfl, (e 0 fun x D t h => ⟨_, _, by values, by values, by
      simp [scoreRules, gapClip, halfNat]⟩).append
      ((e 1 fun x D t h => ⟨_, _, by values, by values, by simp [scoreRules]⟩).append (e 2 fun x D t h => ⟨_, _, by values, by
        values, by simp [scoreRules]⟩))⟩
  · exact .pure ⟨_, rfl, S, axes, rfl, ((e 0 fun x D t h => ⟨_, _, by values, by values, by
      simp [scoreRules, gapClip, halfNat]⟩).append
      (e 2 fun x D t h => ⟨_, _, by values, by values, by simp [scoreRules]⟩)).congr fun _ _ _ => by
        simp [scoreRules, Nat.eq_zero_of_not_pos z]⟩
/-- What takes tensors to the turn's slots. -/
def Picks (E : Ends.Model) [EndsFit E] (j : ℕ) (f : Tensor.V → Tensor.V) : Prop :=
    ∀ {x a} z, Is x ((E.word, headAxes) :: rowDict E) a (z.val x.W) →
  Is x (turnDict E j) (f a) ((E.picked j z).val x.W)
theorem Picks.row {f a} (h : Picks E j f) (z) (k : Is x (rowDict E) a (z.val x.W)) :
    Is x (turnDict E j) (f a) ((E.picked j z).val x.W) :=
  h z (k.mono (List.subset_cons_self ..))
theorem Does.picking (lt : j < E.turns) : Does (picking.V (E.first j) (fewAxis E j)) fun f l => l = [] ∧ Picks E j f :=
  .assoc <| .made (makes_mapOf Names.bare (by simp)) fun _ p => .pure ⟨rfl, fun _ => .picked lt p⟩
theorem Does.scores (lt : j < E.turns) {U : Marked.V} {s f next allClear lead c} (S : Score s E.high c) (P : Picks E j f) :
    Does (scores.V Q U headAxes (E.first j) (fewAxis E j) s f next allClear lead) fun y l =>
      Clamps l [] ∧ y.length = (if clientSlots ≤ E.first j then 0 else 1) ∧
      Tells (fun x => (U.Is E x ∧ Is x (rowDict E) next (E.next.val x.W) ∧
        Is x (rowDict E) allClear ((E.closing * (1 - E.beaten)).val x.W)) ∧
          Sits x (turnDict E j) s (E.score j) ∧ Is x (turnDict E j) lead ((E.noiseValue j - E.there * E.ownNoise j).val x.W)) l []
        (fun x => (∀ z ∈ (E.turnGuard j).zero.take 2, x.Zero z) ∧ (clientSlots ≤ E.first j →
          x.Zero (E.picked j E.closing * leadEx E j))) []
        fun x => ∀ o ∈ y, Scored E j Q.rows o x := by
  have := stands_its lt; have V : (turnDict E j).Valid := Dict.valid _; have w := S.width
  simp only [scores.V, S.near, S.rest, S.pad, S.close, S.far, S.last, S.spare]; peel
  refine .bind (.under (A := headAxes) Names.bare (Stands.size (v := E.word) (A := headAxes) ▸ Nat.succ_pos _) (fun e => by simpa [e] using Z.length) _) ?_
  rintro u _ ⟨rfl, hu⟩
  have led {x} (c : Is x (rowDict E) allClear ((E.closing * (1 - E.beaten)).val x.W))
      (l : Is x (turnDict E j) lead ((E.noiseValue j - E.there * E.ownNoise j).val x.W)) :
      Is x (turnDict E j) (lead - f allClear * u) ((leadEx E j).val x.W) := (l.sub ((P.row _ c).mul (g :=
        E.under.val x.W) ⟨(hu 0).1, fun η e m => by
        simp [(hu _).2 η m.range, Z.under _ _ m.ok, m.get List.mem_cons_self, X.clear]⟩)).congr fun _ _ _ => by
    simp only [leadEx, Ends.Model.untied, X.facts.2.2.2.1, if_true, Ex.val_sub, Ex.val_add, Ex.val_mul]; ring
  have two {l R post} (h : Tells _ l [] R [] post) := Tells.rule V (E.picked j (E.closing * (1 - E.beaten)) *
    (E.near j + E.rest j))
    (a := f allClear * (s.run 0 12 + s.run 24 E.high)) (H := fun x => (U.Is E x ∧ Is x (rowDict E) next (E.next.val x.W) ∧
      Is x (rowDict E) allClear ((E.closing * (1 - E.beaten)).val x.W)) ∧ Sits x (turnDict E j) s (E.score j) ∧
      Is x (turnDict E j) lead ((E.noiseValue j - E.there * E.ownNoise j).val x.W))
    (fun x ⟨⟨_, _, c⟩, t, _⟩ => (P.row _ c).mul (.add (by values) (by values))) <|
      .rule V (E.picked j E.judged - (E.sign j 0 + E.sign j 1))
    (a := f U.judged - (s.run (36 + E.high + 0) 1 + s.run (36 + E.high + 1) 1))
    (fun x ⟨⟨c, _⟩, t, _⟩ => ((P.row _ c.judged).sub (by values)).congr (by simp)) h
  refine .ite (fun late => .bind (.picking lt) ?_) fun early => ?_
  · rintro g _ ⟨rfl, G⟩; peel
    exact .pure ⟨rfl, by simp [late], (two (.rule V (E.picked j E.closing * leadEx E j) (fun x h =>
      (G.row _ h.1.1.closing).mul (led h.1.2.2 h.2.2))
      (.nil (by simp)))).mono (fun _ => id) .rfl (by simp [Ends.Model.turnGuard, late, and_assoc]) fun _ => id⟩
  · peel
    refine .pure ⟨rfl, by simp [early], (two (.nil fun x ⟨⟨c, n, a⟩, t, l⟩ => ?_)).mono (fun _ => id) .rfl
      (by simp [Ends.Model.turnGuard, early]) fun _ => id⟩
    refine List.forall_mem_singleton.2 ⟨rfl, rfl, rfl, rfl, .cons ⟨rfl, rfl, ?_⟩ (.cons ⟨rfl, rfl, ?_⟩ (.cons ⟨rfl, rfl,
      P.row _ ?_⟩ (.cons ⟨rfl, rfl, P.row _ ?_⟩
      (.cons ⟨rfl, rfl, ?_⟩ (.cons ⟨rfl, rfl, ?_⟩ (.cons ⟨rfl, rfl, led a l⟩ (.cons ⟨rfl, rfl, P.row _ ?_⟩ .nil)))))))⟩
    all_goals obtain ⟨_, -, -, _, _, _, -, -⟩ := c; (try dsimp only); exact .congr (by values) (by
      simp [Ends.Model.sixth, X.facts.2.1.1])
/-- The head's inputs. -/
structure Heads (E : Ends.Model) [EndsFit E] (U : Marked.V) (next chosen logit : Tensor.V) (x : Both) : Prop where
  (marked : U.Is E x) (next : Is x (rowDict E) next (E.next.val x.W)) (chosen : Is x (rowDict E) chosen (E.chosen.val x.W))
  logit : Is x ((E.word, headAxes) :: rowDict E) logit ((E.logit (.on [E.word])).val x.W)
variable {U : Marked.V} {next chosen logit allClear real : Tensor.V}
theorem Does.report' [Guarded] (S : Seated E Q L) (p : Classed E) (h : 0 < E.patterns ∧ U.found.length = 2 ∧
    FromLater E U.fromLater)
    {sums} (t : Fields sums sumsFields true) : Does (report.V Q U headAxes E.low next chosen logit sums) fun y l => Clamps l [] ∧
    Tells (fun x => (Rowed E L x.W ∧ Heads E U next chosen logit x) ∧
      Spread x (cell "safeguard/sums" layers) (rowGroups E ++ [[probe]]) sums) l
      (["safeguard/hits", "safeguard/clear", "safeguard/earlier", "safeguard/answer", "safeguard/named"].map (cell ·))
      (fun x => (reportRules E).Hold x.W) [] fun x => Is x (rowDict E) y.1 ((E.closing * (1 - E.beaten)).val x.W) ∧
        Is x ((Says.flagOf E, [Model.bit]) :: rowDict E) y.2 ((excessOf E - actedOf E).val x.W) := by
  have q := X.guarded X.facts.1.2; have lo := X.head; have w := t.width
  have wide : Model.wide = E.hitBits := by rw [Model.wide, ← X.levelBits, Ends.Model.hitBits, X.test]; simp; omega
  have V : Dict.Valid ([(E.which, [probe])] ++ rowDict E) := Dict.valid _; have V0 : Dict.Valid ([] ++ rowDict E) := Dict.valid _
  have one : Spells [(E.which, [probe])] [.on [E.which]] [[probe]] := .one List.mem_cons_self .nil
  have none : Covers [] [] := ⟨.nil, nofun, nofun⟩
  have level : Grid.field.V sums "level" = sums.run 0 (levelBits + 1) := t.field _
  have caps : Grid.field.V sums "caps" = sums.run (levelBits + 1) (7 + log2 (layers + 1)) := by simp [t.field, sumsFields, offset]
  simp only [report.V, wide, level, caps, sumsFields, List.map, List.sum_cons, List.sum_nil] at w ⊢
  refine .made (S.back _ _) fun b hb => .bind (Proves.committedNumbers (E := E) E.which (Dict.valid _)) fun n l0 ⟨_, c0, T0⟩ => ?_
  refine .bind (.isNotNegative "safeguard/hits" V one (.of_perm (by simp) (by simp)) Names.bare) fun hit l1 ⟨c1, T1⟩ => ?_
  refine .bind (.layNumber "safeguard/clear" V0 .nil none nofun) fun own l2 ⟨u, ⟨e, uw⟩, c2, T2⟩ => ?_
  refine .bind (.earlier (E := E)) fun early l3 ⟨c3, T3⟩ => .bind (.isNotNegative "safeguard/answer" V0 .nil none nofun)
    fun beaten l4 ⟨c4, T4⟩ => ?_
  refine (Does.findings' S p h).mono fun y l5 ⟨c5, T5⟩ => ⟨c0.append (c1.append (c2.append (c3.append (c4.append c5)))), ?_⟩
  have sits {x} (k : Spread x (cell "safeguard/sums" layers) (rowGroups E ++ [[probe]]) sums) :=
    k.sits t.good (Spells.row (List.subset_append_right _ _) (one.mono (List.subset_append_left _ _)))
  subst e; rw [from_run (by omega)] at T4
  refine (T0.append (fun _ _ => trivial) (fun _ => id) <|
    (T1 (E.byKind E.hitting fun k => Ends.Model.led k.2 (E.windowed k.1) E.probing (E.figures 0))).append (fun x k =>
      ?_) (fun _ => id) <|
    (T2 (E.bowed E.clearBend (E.logit (.num E.clear)) + power 95)).append (fun x k => ?_) (fun _ => id) <|
    T3.append (fun x k => k.1.1.1.1.2.next) (fun _ => id) <|
    (T4 (E.sooner (E.chosen + power 95 - power E.low * ((E.rowCell "safeguard/clear" 40).number E.low (96 - E.low) + 1)))).append
      (fun x k => ?_) (fun _ => id) <| T5.mono (fun x k => ?_) .rfl (fun _ _ => .rfl) fun _ => id).mono (fun _ =>
        id) .rfl (fun x _ => ?_) fun _ => id
  · obtain ⟨⟨⟨P, -⟩, k⟩, g, G, val⟩ := k; have := sits k
    refine ((hb x _ _ (Dict.clear _) (by values)).sub (G.mono (List.subset_append_left _ _))).congr fun η e m => ?_
    have z : e E.which = 0 := by have := m.ok E.which; simpa [X.facts.2.2.1] using this
    have k : E.probeAt 0 = ⟨0, 1, 0, false⟩ := by rw [Ends.Model.probeAt, X.test, X.facts.2.1.2.2.1]; rfl
    rw [Ends.Model.byKind_val m.ok, val e m.ok (by omega)]
    simp [z, Ends.Model.hitting, k, Ends.Model.led, Ends.Model.windowed, P.byPosition (a := fun _ => 1) (f := fun _ => 1) (p :=
      40) m.ok (by simp) fun _ _ => rfl, Ends.Model.probing,
      Ends.Model.biasing, Ends.Model.figures, X.facts.2.2.1, X.probes, X.levelBits]
  · refine ((Is.fix E.word k.1.1.1.2.logit (Dict.valid _) ?_).add (by values)).congr fun η e m => ?_
    · have := X.room; have := X.clear; simp only; omega
    · simp only [Ends.Model.bowed, Ends.Model.logit, Ends.Model.flat, Ends.Model.lost, X.straight, Bool.false_eq_true, if_false]
      split_ifs <;> simp [X.clear]
  · obtain ⟨⟨⟨⟨⟨⟨-, -, -, _, -⟩, -⟩, -⟩, -⟩, _⟩, _⟩ := k
    exact .congr (by values) fun _ _ _ => by simp [Ends.Model.sooner, X.facts.2.2.2.1]
  · obtain ⟨⟨⟨⟨⟨⟨⟨P, H⟩, k⟩, -⟩, a⟩, -⟩, -⟩, b⟩ := k; have := sits k
    exact ⟨⟨P, H.marked⟩, H.next, a, b, (Is.fix E.which (.run this (by omega)) V (Nat.zero_le _)).congr fun _ _ _ => by
      simp [X.probes, Ends.Model.caps, Ends.Model.capBits, X.levelBits, log2, spell, Cell.bits]⟩
  · simp only [reportRules, hold_all, Ends.Model.rankRules, X.facts.2.2.2.1, if_true, List.forall_mem_cons, x.hold_iff ⟨[_], [],
      []⟩]
    simp; tauto
theorem Does.report [Guarded] (S : Seated E Q L) (p : M.terms.prompted = none) (h : 0 < E.patterns ∧ U.found.length = 2 ∧
    U.fromLater = none)
    {sums} (t : Fields sums sumsFields true) : Does (report.V Q U headAxes E.low next chosen logit sums) fun y l => Clamps l [] ∧
    Tells (fun x => (Rowed E L x.W ∧ Heads E U next chosen logit x) ∧
      Spread x (cell "safeguard/sums" layers) (rowGroups E ++ [[probe]]) sums) l
      (["safeguard/hits", "safeguard/clear", "safeguard/earlier", "safeguard/answer", "safeguard/named"].map (cell ·))
      (fun x => (reportRules E).Hold x.W) [] fun x => Is x (rowDict E) y.1 ((E.closing * (1 - E.beaten)).val x.W) ∧
        Is x ((E.flag, [Model.bit]) :: rowDict E) y.2 ((E.excess - actedEx E).val x.W) := by
  simpa only [plain_eq (E := E) p] using report' S (by simp [Classed, p]) ⟨h.1, h.2.1, by simp [FromLater, h.2.2, p]⟩ t
theorem Does.judge (lt : j < E.turns) :
    Does (judge.V Q U headAxes E.width E.low next chosen logit allClear real (E.first j) (fewAxis E j)) fun y l =>
      (Clamps l [] ∧ ∀ t ∈ y.1 :: y.2.1, Idle l t) ∧ y.2.2.length = (if clientSlots ≤ E.first j then 0 else 1) ∧
      Tells (fun x => Heads E U next chosen logit x ∧ Is x (rowDict E) allClear ((E.closing * (1 - E.beaten)).val x.W) ∧
          Is x [(E.word, headAxes)] real (E.there.val x.W)) l (["score", "noise", "margins", "noise#stored"].map (cell · j))
        (fun x => (turnCore E j).Hold x.W ∧ (clientSlots ≤ E.first j → x.Zero (E.picked j E.closing * leadEx E j))) [E.margins j]
        fun x => ∀ o ∈ y.2.2, Scored E j Q.rows o x := by
  have := stands_its lt; have V : (turnDict E j).Valid := Dict.valid _; have lo := X.head; have hi := high_eq (E := E); have :=
    X.spans
  have b : Bare (fewAxis E j :: position ++ headAxes) := Names.bare (A :=
    fewAxis E j :: (Outline.spanAxes ++ [Model.pos]) ++ headAxes)
  obtain ⟨_, _, _, _, hx, -⟩ := Lined.shape
  have c0 {A B : Axes} {g} (n : A.Nodup) (e : A = Model.card :: fewAxis E j :: position ++ B) (k : g.flatten = B) :
    Covers (turnGroups E j ++ g) A :=
    .of_perm n (by
      rw [e, ← k, List.flatten_append]; refine .append_right _ (.trans ?_ (((seat_perm (E := E)).cons _).trans (.swap ..)))
      simpa using List.perm_middle)
  have s0 : Spells (turnDict E j) _ _ := .turn (List.subset_cons_self ..) .nil
  have s1 : Spells (turnDict E j) _ _ := .turn (List.subset_cons_self ..) (.one List.mem_cons_self .nil)
  simp only [judge.V, ← hi]
  refine .bind (.picking lt) ?_; rintro f _ ⟨rfl, P⟩
  refine .bind (.scoreTable (cell "score" j) (turnGroups E j ++ []) fun a m => b a (List.mem_append_left _ m)) ?_
  rintro s _ ⟨l, rfl, S, sa, cl, En⟩; have w := S.width; peel
  refine .one (.table (cell "noise" j) (turnGroups E j ++ [headAxes]) (by simpa [headAxes, hx] using b)) fun t ⟨T, ta⟩ => ?_
  refine .one (.table (cell "margins" j) (turnGroups E j ++ [headAxes]) (by simpa [headAxes, hx] using b)) fun u ⟨N, ua⟩ => ?_
  replace ta : Grid.axes.V t = Model.card :: fewAxis E j :: position ++ headAxes := by
    simp [Grid.axes.V, Grid.place.V, ta, headAxes, hx]
  replace ua : Grid.axes.V u = Model.card :: fewAxis E j :: position ++ headAxes := by
    simp [Grid.axes.V, Grid.place.V, ua, headAxes, hx]
  have tw : t.table.width = 15 := T.width; have uw : u.table.width = E.width := N.width
  have G := (Has.run (θ := 0) (first := 0) (n := 15) T.good tw.ge).1
  simp only [S.chosen, S.noise, S.near, S.rest, T.field, N.field, offset, if_true, from_run w.ge, G.sized,
    show E.width + 1 - E.low = E.high + 1 by omega]
  peel
  refine .one (.stored (cell "noise#stored" j) (turnGroups E j ++ [headAxes]) G.axes.2.1) fun y ⟨ya, hy⟩ =>
    .bind (.scores lt S P) fun o l' ⟨cl', len, Sc⟩ => ?_
  refine .pure ⟨⟨cl.append (c' := []) (by simpa [Clamps] using cl'), ?_⟩, len, ?_⟩
  · simp only [List.forall_mem_cons]
    exact ⟨⟨cell "margins" j, turnGroups E j ++ [headAxes], by simp, by simp⟩, ⟨cell "noise" j, turnGroups E j ++ [headAxes], by
      simp, by simp⟩,
      ⟨cell "score" j, turnGroups E j ++ [], by simp, by simp⟩, nofun⟩
  have margin {x} (h : Heads E U next chosen logit x) (r : Is x [(E.word, headAxes)] real (E.there.val x.W)) (_ :
    Sits x (turnDict E j) s (E.score j))
      (_ : Sits x (turnDict E j) t (E.noise j)) (_ : Sits x (turnDict E j) u (E.margins j).cell) : Is x (turnDict E j)
      (real * (2 ^ E.low * (s.run (55 + E.high + E.low) (E.high + 1) - 2 ^ E.high + s.run
        (40 + E.high) 15 + s.run 0 12 + s.run 24 E.high + 1) - 1) -
        f logit - u.run 0 E.width - (Tensor.scaled.V (2 ^ E.low) (t.run 0 15 - 128) + 2 ^ E.low * 128))
      ((-((E.margins j).cell.number 0 E.width - E.margin j)).val x.W) := by
    have := P _ h.logit; have := r.mono (E := turnDict E j) (by simp)
    exact .congr (by values) fun _ _ _ => by simp [Ends.Model.margin, Ends.Model.bowed, X.straight]; ring
  simp only [List.nil_append, List.cons_append, List.append_nil]
  refine (Tells.table V s0 S.good (c0 S.good.axes.1 (sa.trans (List.append_nil _).symm) rfl) (w.trans (by
    omega : _ = 56 + E.high + E.width))
    (.enters En V (fun x k => k.2.2) <| .rule V ((E.score j).number (55 + E.high)
      (E.width + 1) - power E.width - E.picked j E.chosen) (fun x k => ?_) <|
    .table V s1 T.good (c0 T.good.axes.1 ta (by simp)) tw (.table V s1 N.good (c0 N.good.axes.1 ua (by simp)) uw
    (.skip (v := .last [s]) ⟨rfl, trivial, trivial, fun _ => ⟨trivial, fun _ _ _ => trivial⟩⟩ <|
      .own V _ (fun x k => margin k.1.1.1.1 k.1.1.1.2.2 k.1.1.2.2 k.1.2.2 k.2.2) <|
      .kept V s1 (c0 (ya.1 ▸ ya.2.1) (ya.1.trans (axes_run.trans ta)) (by simp)) ((E.noise j).number 0 15) (fun x k =>
        (Is.run k.1.2.2 tw.ge).of_has hy) <|
      Sc.mono (fun x k => ?_) .rfl (fun _ _ => .rfl) nofun) fun _ => ?_) (by simp [T.hashed])) (by simp [S.hashed])).mono
    (fun _ => id) .rfl (fun x _ => ?_) fun _ => id
  · have := P.row _ k.1.1.chosen; have := k.2.2; exact .congr (by values) (by simp)
  · obtain ⟨⟨⟨⟨⟨h, a, r⟩, -, z⟩, -⟩, -⟩, n⟩ := k
    exact ⟨⟨h.marked, h.next, a⟩, z, ((n.is s1).sub ((r.mono (by simp)).mul (by values))).congr (by simp)⟩
  · refine ⟨_, List.mem_singleton_self _, _, V, ⟨rfl, uw.symm⟩, s1, fun x k _ η e m o => ?_⟩
    have z := Spread.sits (k.2 _ List.mem_cons_self) N.good s1
    refine ⟨List.forall_mem_singleton.2 ?_, List.forall_mem_singleton.2 (uw ▸ (z.bits_at m).1 (o _ List.mem_cons_self rfl)),
      nofun⟩
    exact dvd_neg.1 (Ex.val_neg .. ▸ ((margin k.1.1.1.1 k.1.1.1.2.2 k.1.1.2.2 k.1.2.2 z).zero_at m).1 (o (.own u _) (by
      simp) rfl))
  · have neg (z) : x.Zero (-z) ↔ x.Zero z := by simp only [Both.Zero, Ex.val_neg, dvd_neg]
    simp only [x.hold_iff, turnCore, List.forall_mem_append, neg]
    simp only [Ends.Model.turnRules, Rules.all, Ends.Model.margins, Ends.Model.lay, scoreRules, List.flatMap_cons,
      List.flatMap_nil, List.cons_append,
      List.nil_append, List.append_nil, List.take, List.forall_mem_cons]
    simp only [List.not_mem_nil, false_imp_iff, implies_true]; tauto
end
section
variable [Setting] [Booked] [M : Outline] [Lined] [Slotted] [Packing] {E : Ends.Model} [InSlots E] [Mannered] [Topped E] {x : Both}
theorem reveal_said (flat : E.packed = false) {number g} (h : Is x (rowDict E) number g) (said :
    Spec.Ix → Spec.Ex)
    (s : ∀ e, Ok e → g (update e E.row 0) = (said (.num 0)).val x.W e) :
    let o : Output.V := ⟨"reveal", 0, slot, [], [("verdict", 0,
      alone.V.telling * Tensor.fix.V number (position.diff alone.V.apart) 0)]⟩
    o.Good [Model.card] ∧ (o.True [Model.card] x.θ x.own ↔ x.Zero (Says.unveilBy E said)) := by
  have u : [(E.row, position), (E.slot, [slot]), (E.card, [Model.card])].Perm (rowDict E) :=
    (List.perm_append_singleton ..).symm
  have V := (Dict.valid (rowDict E)).reorder u
  have a := ((Is.ofNat (k := 1)).mul (Is.fix E.row (h.mono u.symm.subset) V (Nat.zero_le _))).congr fun _ e m =>
    (one_mul _).trans (s e m.ok)
  refine (reveal_iff (E := E) (Is.sums [] a V.tail (by show ([Model.card].diff [Model.card]).Perm []; simp)) a.1).imp_right
    (·.trans ?_)
  simp [Says.unveilBy, show E.packed = false from flat, Both.Zero, summed]
theorem reveal_alone (flat : E.packed = false) (all : M.unshown = [] ∧ M.terms.prompted = none) {number}
    (h : Is x (rowDict E) number (shownAt E x.W)) :
    let o : Output.V := ⟨"reveal", 0, slot, [], [("verdict", 0,
      alone.V.telling * Tensor.fix.V number (position.diff alone.V.apart) 0)]⟩
    o.Good [Model.card] ∧ (o.True [Model.card] x.θ x.own ↔ E.unveilRule.Hold x.W) := by
  have f : Model.bit.size = E.flags := bit_size all.2
  have s : shown = List.range E.flags := by rw [shown, show Outline.unshown = [] from all.1, f]; exact List.range_succ.symm
  refine (reveal_said flat h (fun r => .total ((List.range E.flags).map fun b => power b * Says.flagAt E b r)) fun e _ =>
    ?_).imp_right
    (·.trans ((x.hold_iff _).trans (by
      simp only [Ends.Model.unveilRule, List.forall_mem_singleton]; exact and_iff_left ⟨nofun, nofun⟩)).symm)
  simp only [shownAt, s, f, Ex.val_total, List.map_map, sum_map_range]
  refine sum_congr rfl fun b m => ?_
  have := List.nodup_range.idxOf_getElem b (by simpa using m)
  simp [mem_range.1 m, List.getElem_range .. ▸ this, Says.flagAt, Says.entry, Cell.bits]
end
variable [Setting] [Booked] [M : Model] {E : Ends.Model} [X : Fit E] [Z : Headed E] {x : Both}
theorem is_logit {s : Stream.V} {w : Tensor.V} (f : Named x E.body.outName (rowGroups E ++ [features M.settings.code]) s.features)
    (h : Named x ⟨.weight, 0, "head/lines"⟩ [headLines, features M.settings.code] w) :
    Is x ((E.word, headLines) :: rowDict E) (headSums.V s w) ((E.logit (.on [E.word])).val x.W) :=
  (Is.sum E.input (.mul (f.is (.row (by simp) (.one List.mem_cons_self .nil))) (h.is (.one (v := E.word) (by simp) (.one List.mem_cons_self .nil))))
    (Dict.valid _)).congr fun _ _ _ => (val_logit ..).symm
theorem is_chosen {s : Stream.V} {w : Tensor.V} (f : Named x E.body.outName (rowGroups E ++ [features M.settings.code]) s.features)
    (h : Named x (cell "own_line") (rowGroups E ++ [features M.settings.code]) w) : Is x (rowDict E) (headSums.V s w) (E.chosen.val x.W) :=
  have s := Spells.row (E := E) (by simp) (.one (v := E.input) List.mem_cons_self .nil)
  (Is.sum E.input (.mul (f.is s) (h.is s)) (Dict.valid _)).congr fun _ _ _ => (val_chosen ..).symm
end Readable.Direct
