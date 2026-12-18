-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The scores of a piece, and how it joins the others (KL.Every.Device.laid, joining). -/
import Direct.LongSums
noncomputable section
namespace Readable.Direct
set_option linter.unusedSectionVars false
open KL.Ten hiding piece
open KL KL.Spec Model Long Function Finset Every
open Nemotron (tok each earlier Axis.keyspan Axis.key)
open Llama (pA cA)
variable [Setting] [Booked] [M : Model]
omit [Setting] [Booked] M in
def tileNames (i k : ℕ) : List Nm := ["piece/scores", "piece/coarse", "piece/fine", "piece/P"].map (cellName (i.pair k))
omit [Setting] [Booked] M in
/-- The device has the plan's widths and this curve. -/
structure Fitted (E : Device) (W : Widths) (X : Ints.Cells) : Prop where
  (cells : E.soft.cells = some X) (direct : X.direct) (few : X.rule.length ≤ X.size + X.pins) (ok : X.ok W.far ∧ X.ok W.seam)
  (far : E.soft.far = W.far) (seam : E.seam = W.seam) (ceiling : E.soft.ceiling = W.ceiling) (past : E.past = W.past) (boost :
      E.boost = 1)
def Projects (i : ℕ) (H : Projected.V) (y : Both) : Prop :=
  Named y (cellName i "q") longQueries H.q ∧ Named y (cellName i "k") longKeys H.k ∧ Named y (cellName i "v") longKeys H.v
variable {n s : ℕ} {f : Bool} {q : Every.Piece} {x : Tiles.V} {entry tile row : Axes} {E : Device} {W : Widths} {X : Ints.Cells}
    {H : Projected.V}
local notation "Z" => siteOf n s f
local notation "line" => (Site.row Z, row) :: (Every.Piece.entry q, entry) :: restDict
local notation "lines" => (Site.row Z, row) :: (inHead ++ (Every.Piece.entry q, entry) :: restDict)
variable [Spread8] (P) [S : ByHeads P] (i k : ℕ) (T : Tiling (siteOf n s f) q x entry tile row) (F : Fitted E W X) {name :
    String} {top : Tensor.V}
include S T F
theorem Does.scoresUnder {mark} (z : Spec.Ex) (h : ∀ t y D, Fields t (cellFields X (E.curve q.own).far) false →
    Sits y D t (Device.table Z i k q) →
      Is y D (mark t) (z.val y.W)) :
    Does (scoresUnder.V name W X x H top mark) fun r l => (Clamps l [] ∧ Idle l r.1) ∧
      Tells (fun y => (Mapped Z q y.W ∧ Projects i H y) ∧ Is y line top ((E.level Z i k q).val y.W)) l (tileNames i k)
        (fun y => (E.laid Z i k q).Hold y.W) [E.scores Z i k q] fun y => Is y line r.2.1 ((Device.count Z q z).val y.W) ∧
          Is y line r.2.2.1 ((Device.total Z i k q).val y.W) ∧ Is y lines r.2.2.2 ((Device.mix Z i k q).val y.W) := by
  have := T.entryNames; have := T.entrySize; have := T.tileNames; have := T.tileSize; have := T.rowNames; have := T.rowSize
  let D : Dict := (Site.tile Z q.own, tile) :: onKey :: (q.entry, entry) :: restDict
  have V : D.Valid := Dict.valid _
  have U : Dict.Valid ((Site.row Z, row) :: onKey :: (q.entry, entry) :: restDict) := Dict.valid _
  have sp : Spells D (Device.tiled Z q) [[], [slot], entry, tile, [Model.pos], [Model.query], turnedHeads, [Model.key]] := by
    repeat first | exact .nil | refine .one (by simp [D]) ?_
  have far : (if x.triangle.isSome then W.far else W.seam) = (E.curve q.own).far := by
    rw [T.own, ← F.far, ← F.seam]; cases q.own <;> rfl
  have ok : X.ok (E.curve q.own).far := by rw [← far]; split; exacts [F.ok.1, F.ok.2]
  have cells : (E.curve q.own).cells = some X ∧ (E.curve q.own).ceiling = W.ceiling := by cases q.own <;> exact ⟨F.cells,
      F.ceiling⟩
  unfold scoresUnder.V underCeiling.V; rw [far]
  generalize e : (E.curve q.own).far = G at *
  have p : X.cell + X.pins < G := (of_decide_eq_true ok).1.2.1
  refine (Does.scoreCells (i.pair k) "piece/" ok F.few V sp (by rw [T.tiles, S.own]; exact Names.bare)
    (by simp [T.tiles, S.own, List.perm_iff_count, List.count_cons]; omega) (List.sublist_append_right ..)).bind fun r l ⟨⟨cl,
        m⟩, ⟨K, gap⟩, R⟩ => ?_
  have w : r.1.table.width = G + (X.size + (1 + X.gates.length)) := by simp [K.width, cellFields]
  let pre y := (Mapped Z q y.W ∧ Projects i H y) ∧ Is y line top ((E.level Z i k q).val y.W)
  have fin (as : List (Tensor.V × Spec.Ex)) (ha : ∀ a ∈ as, ∀ y, pre y → Sits y D r.1 (Device.table Z i k q) →
      Is y D a.1 (a.2.val y.W))
      (u : E.scores Z i k q = Ints.tab (Device.table Z i k q) (X.width G) [] (as.map (·.2) ++ X.rules G (Device.table Z i k q)))
          :=
    ((R pre as ha).append (fun _ => id) (fun _ => id) (.nil fun y a => And.intro (T.count a.1.1.1 U V (h _ y _ K a.2.1))
      (And.intro (T.count a.1.1.1 U V a.2.2) (T.mix a.1.1.1 P a.2.2 a.1.1.2.2.2)))).mono (names' := tileNames i k) (R' :=
          fun y => (E.laid Z i k q).Hold y.W)
      (tabs' := [E.scores Z i k q]) (fun _ => id) .rfl (fun y _ => by
        have : y.Zero (E.marked Z i k q - (Device.table Z i k q).plane (E.curve q.own).mark) := fun _ _ => by
          simp [Device.marked, Soft.direct, cells, F.direct]
        simp only [Device.laid, hold_all, List.forall_mem_cons, u, Both.hold_iff y { zero := _ :: _ }, this, Soft.stepOf,
            Soft.factorOf, cells, e, Option.elim]
        same_parts) (u ▸ fun _ => id)
  have score y (a : pre y) := T.score a.1.1 P F.boost a.1.2.1 a.1.2.2.1
  have own := T.own
  simp only [List.append_nil] at fin
  cases t : x.triangle <;> rw [t] at own
  · have o : ¬q.own = true := by simp [← own]
    refine .one .own fun _ _ => .pure ⟨⟨cl.append (c' := []) rfl, _, _, List.mem_append_left _ m, by simp [Ints.cell]⟩,
      fin [(_, _)] (List.forall_mem_singleton.2 fun y a s => ?_)
        (by rw [Device.scores, if_neg o, Soft.width, Soft.entry, cells.1, e]; rfl)⟩
    have := T.under a.1.1 U V (a.2.mono (by inside)); rw [Tiles.spread.V, t] at this
    exact ((this.sub (score y a)).sub (gap y s)).congr fun _ _ _ => by simp [Soft.argument, cells, e]; rfl
  · rename_i v; have o : q.own = true := own.symm
    have later y (a : pre y) : Is y D v.2 ((Site.later Z).val y.W) :=
      ((T.later v t y).mono (by rw [← o]; unfold D; inside)).congr fun _ e m => (a.1.1.reads.later e m.ok).symm
    refine .assoc (.one .own fun _ _ => .one .own fun _ _ => .pure ⟨⟨cl.append (c' := []) rfl, _, _, List.mem_append_left _ m,
        by simp [Ints.cell]⟩,
      fin [(_, _), (_, _)] (List.forall_mem_cons.2 ⟨fun y a s => ?_, List.forall_mem_singleton.2 fun y a s => ?_⟩)
        (by rw [Device.scores, if_pos o, Soft.width, Soft.entry, cells.1, e]; rfl)⟩)
    · have u := T.under (z := E.level Z i k q - .num W.ceiling) a.1.1 U V (((a.2.mono (by inside)).sub (.intCast (z :=
          W.ceiling))).congr fun _ _ _ => by simp)
      exact ((((Is.intCast.add u).sub ((later y a).mul u)).sub (score y a)).sub (gap y s)).congr fun _ _ _ => by
          simp [Soft.argument, cells, e]; rfl
    · rw [last_gap K (by omega)]
      exact ((Is.ofPlane s (by omega)).sub (later y a)).congr fun _ _ _ => by simp [Soft.late, cells, e]
theorem Does.joinedPiece {J} (join : E.join = some J) (keys : 32 * n = longer.keys) (some : J.weights ≠ [] ∧ 0 < X.size) :
    Does (joinedPiece.V longer name W X x H J top) fun r l => (Clamps l [] ∧ Idle l r.1 ∧ Idle l r.2.1) ∧
      Tells (fun y => (Mapped Z q y.W ∧ Projects i H y) ∧
          Is y line top ((Device.toRows Z q (Ints.held i "row_top" (Device.words Z i).ixs)).val y.W)) l
        (tileNames i k ++ lineKeys.map (cellName (i.pair k))) (fun y => (E.laid Z i k q).Hold y.W ∧ (E.joining Z i k q J).Hold
            y.W)
        [E.scores Z i k q] fun y => Is y line r.2.2.1 ((E.atTop Z i k q J).val y.W) ∧
          Is y line r.2.2.2.1 ((Device.share Z i k q J * Device.onLine Z i k q "piece/total").val y.W) ∧
          Is y lines r.2.2.2.2 ((Device.share Z i k q J * Ints.held (i.pair k) "piece/mix" (Device.lined Z q [pA, cA])).val y.W)
              := by
  have := T.entryNames; have := T.entrySize; have := T.rowNames; have := T.rowSize
  let g : List Axes := [[], [slot], entry, row, [Model.pos], [Model.query], turnedHeads]
  let c := Device.tops Z i k q; let w := J.weights.length; let a := longer.keys.size
  have V : Dict.Valid line := Dict.valid _
  have V' : Dict.Valid lines := Dict.valid _
  have sp : Spells line (Device.lined Z q) g := by repeat first | exact .nil | refine .one (by simp) ?_
  have sp' : Spells lines (Device.lined Z q [pA, cA]) (g ++ [[pair], coordinate]) := by
      repeat first | exact .nil | refine .one (by simp) ?_
  have cover {g A} (n : A.Nodup) (h : A.Perm g.flatten) : Covers g A := ⟨h.nodup_iff.1 n, h.symm.subset, fun _ m _ => h.subset m⟩
  have pos : 0 < w := List.length_pos_iff.2 some.1
  unfold joinedPiece.V; simp only [T.lined, queryAxes, keyAxes, S.own]
  refine .one (.table (cellName (i.pair k) "piece/tops") g Names.bare) fun t ⟨K, t1, t2, t3, t4, t5, t6⟩ => ?_
  have wt : t.table.width = w + 1 + W.past + a + (a - 1) := by simp [K.width, w, a, add_assoc]
  have e1 : Grid.field.V t "hot" = t.run 0 w := K.field _
  have e2 : Grid.field.V t "dead" = t.run w 1 := K.field _
  have e3 : Grid.field.V t "over" = t.run (w + 1) W.past := K.field _
  have e4 : Grid.field.V t "tops" = t.run (w + 1 + W.past) a := by rw [add_assoc]; exact K.field _
  have e5 : Grid.field.V t "more" = t.run (w + 1 + W.past + a) (a - 1) := by rw [add_assoc, add_assoc]; exact K.field _
  have hot : Tensor.bits.V (t.run 0 w) = (List.range w).map (t.run · 1) := by simpa using bits_run (first := 0) (by omega)
  have head : (Tensor.bits.V (t.run 0 w)).head! = t.run 0 1 := by rw [hot, ← Nat.sub_add_cancel pos, List.range_succ_eq_map]; rfl
  have len : (Tensor.bits.V (t.run 0 w)).length = w := by simp [hot]
  have curve : (E.curve q.own).cells = .some X := by unfold Device.curve; split <;> exact F.cells
  simp only [e1, e2, e3, e4, e5, head, len]
  refine .one .zeroProduct fun _ _ => .one .zeroProduct fun _ _ => .one .rule fun _ _ =>
    .one (.stored (cellName (i.pair k) "piece/top") g Names.bare) fun u hu =>
    (Does.scoresUnder P i k T F (Ints.pow2 a * E.marked Z i k q + E.close Z i k q) fun t y D K s => ?_).bind fun r l ⟨⟨cl,
        idle⟩, R⟩ =>
    .one .rule fun _ _ => .one (.stored (cellName (i.pair k) "piece/total") g Names.bare) fun v hv =>
    .one (.stored (cellName (i.pair k) "piece/mix") (g ++ [[pair], coordinate]) Names.bare) fun m hm =>
    .pure ⟨⟨cl.append (c' := []) rfl, idle.mono (by inside), _, _, .head _, by simp⟩, ?_⟩
  · generalize e : (E.curve q.own).far = G at K
    obtain ⟨j, hj⟩ : ∃ j, X.size = j + 1 := ⟨X.size - 1, by omega⟩
    have : t.table.width = G + (X.size + (1 + X.gates.length)) := by simp [K.width, cellFields]
    rw [show Grid.field.V t "top" = t.run (G + X.size) 1 from K.field _, show Grid.field.V t "code" = t.run G X.size from
        K.field _, bits_run (by omega), hj,
      List.range_succ, List.map_append, List.map_singleton, List.getLast!_eq_getLast?_getD, List.getLast?_concat,
          Option.getD_some]
    exact Is.congr (by values) fun _ _ _ => by simp [Device.marked, Device.close, Soft.direct, Soft.mark, curve, F.direct, e,
        hj, a]
  have shares y D (s : Sits y D t c) : Is y D (weighed.V J.weights (Tensor.bits.V (t.run 0 w))) ((Device.share Z i k q J).val
      y.W) :=
    (s.weighed (by omega) le_rfl).congr fun _ _ _ => by
      rw [Cell.val_form, show J.weights = (List.range w).map J.weight from List.ext_getElem (by simp [w]) (by
          simp +contextual [Join.weight]), weigh_range]
      simp [Device.share, c, w]
  have p1 := Enters.product (t := t) (z := fun c => c.number (w + 1 + W.past) a * (1 - c.plane 0)) fun y D c s =>
    ⟨_, _, Is.run s (first := w + 1 + W.past) (k := a) (by omega), (Is.ofNat (k := 1)).sub (.ofPlane s (k := 0) (by omega)),
        fun _ => by simp⟩
  have p2 := Enters.product (t := t) (z := fun c => c.number (w + 1) W.past * (1 - c.plane w)) fun y D c s =>
    ⟨_, _, Is.run s (first := w + 1) (k := W.past) (by omega), (Is.ofNat (k := 1)).sub (.ofPlane s (k := w) (by omega)), fun _ =>
        by simp⟩
  have ax {y : Atom.V} {A g} (h : y.axes = A ∧ Proper A) (p : A.Perm g.flatten) : Covers g y.axes := cover (h.1 ▸ h.2.1) (h.1 ▸ p)
  have pg : (Model.card :: slot :: (entry ++ row) ++ (Model.query :: ownHeads ++ [Model.pos])).Perm g.flatten := by
    simp [g, List.perm_iff_count, List.count_cons]; omega
  refine (Tells.table V sp K.good (cover K.good.axes.1 ?_) wt (.entry p1 V (fun y h => h.2.2) (.entry p2 V (fun y h => h.2.2)
    (.rule V (Device.oneOf c w - 1) (fun y h => ?_) (.kept V sp (ax hu.1 pg) (Device.toRows Z q (Ints.held i "row_top"
        (Device.words Z i).ixs) -
      .num E.soft.octave * (.upTo (w + 1) (fun e => .num e * c.plane e) + c.number (w + 1) W.past)) (fun y h => ?_)
    (R.append (fun y h => ⟨h.1.1.1, by rw [Device.level, join]; exact h.2.is sp⟩) (fun _ => id)
    (.rule V (Device.count Z q (Ints.pow2 a * E.marked Z i k q + E.close Z i k q) - (Ints.pow2 a * c.number (w + 1 + W.past) a +
        1 +
      c.number (w + 1 + W.past + a) (a - 1))) (fun y h => ?_)
    (.kept V sp (ax hv.1 pg) _ (fun y h => h.2.2.1.of_has hv.2) (.kept V' sp' (ax hm.1 ?_) _ (fun y h => h.1.2.2.2.of_has hm.2)
    (.nil fun y h => have s := h.1.1.1.1.2.2; ⟨by rw [Device.atTop, keys, F.past]; exact .run s (by omega),
      (shares y _ s).mul (h.1.2.is sp), (shares y _ (s.mono (by inside))).mul (h.2.is sp')⟩)))))))))
    (by simp [K.hashed])).mono (fun _ => id) ?_ (fun y _ => ?_) fun _ => id
  · simp [Grid.axes.V, Grid.place.V, t1, t2, t3, t4, t5, t6, g, List.perm_iff_count, List.count_cons]; omega
  · have s := h.2.2; have := Is.added fun j (m : j ∈ List.range w) => Is.ofPlane s (k := j) (by simp at m; omega)
    rw [hot]; exact Is.congr (by values) fun _ _ _ => by rw [Ex.val_sub, Device.val_oneOf]; simp [sum_range_succ, sum_map_range,
        Device.tops, Ints.cell]
  · have s := h.2.2; have := h.1.2; have := s.weighed (first := 0) (k := w) (cs := (List.range w).map (↑)) (by omega) (by simp)
    exact Is.of_has (Is.congr (by values) fun _ _ _ => by simp [weigh_range, sum_range_succ, Soft.octave, F.cells, c,
        Device.tops, Ints.cell]) hu.2
  · have s := h.1.1.2.2; have := h.2.1
    exact Is.congr (by values) fun _ _ _ => by simp [c, a, Device.tops, Ints.cell]
  · simp [g, List.perm_iff_count, List.count_cons]; omega
  · exact List.perm_append_comm_assoc [_, _] (tileNames i k) [_, _]
  · rw [Both.hold_iff y (E.joining ..)]
    simp only [Device.joining, Device.atTop, keys, F.past, List.forall_mem_cons, Device.onLine, Ints.held]
    same_parts
end Readable.Direct
